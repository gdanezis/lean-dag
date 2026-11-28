"""The cross-check with the Rust simulator (mysticeti, scripts/sparse/specs/make_p5_python.py):
sparse K-partial Mysticeti at n = 50 under the AWS latencies, pull by references, no coded
symbols, on the scenarios both simulators model. Each scenario gives each block's payload and the
rounds, as the Rust run measured them (mean sparse block less 240 B; rounds in 30 s), as JSON on
the command line. With --whole, a delivery with a fragment lost is lost whole, as in the Rust
simulator's datagrams.

    python3 crosscheck.py '{"reliable": [3667, 439], ...}' [--whole] [seeds]
"""

import json
import sys
from concurrent.futures import ProcessPoolExecutor

from sim import simulate

COMMON = dict(
    n=50, geo="aws6", jitter=0.0005, strategy="pull", pull_mode="refs", window_pull=False,
    behind_pull=False, pull_timer=0.1, retry_timer=0.2, K=6, D=6, warmup=5,
    payload_sigma=0.0,
)
SCENARIOS = {
    "reliable": dict(loss=0.0),
    "loss 0.1%": dict(loss=0.001),
    "loss 1%": dict(loss=0.01),
    "lossy receiver": dict(loss=0.001, lossy_in=(1 / 50, 0.1)),
    "outage 10 s": dict(loss=0.001, outage=(7, 5.0, 10.0)),
}


def one(job):
    name, (payload, rounds), whole, seed = job
    out = simulate(**COMMON, **SCENARIOS[name], payload=payload, rounds=rounds, whole_loss=whole, seed=seed)
    return name, seed, out


def pct(xs, p):
    xs = sorted(xs)
    return xs[min(len(xs) - 1, int(p * len(xs)))] if xs else float("nan")


def main():
    measured = json.loads(sys.argv[1])
    whole = "--whole" in sys.argv
    rest = [a for a in sys.argv[2:] if a != "--whole"]
    seeds = range(1, 1 + (int(rest[0]) if rest else 3))
    jobs = [(name, measured[name], whole, s) for name in SCENARIOS for s in seeds]
    runs = {}
    with ProcessPoolExecutor() as pool:
        for name, seed, out in pool.map(one, jobs):
            runs.setdefault(name, []).append(out)
    print("| scenario | round (ms) | admit p50 / p99 (ms) | decide p50 / p99 (ms) | decided | "
          "pulls per node-round | upload per node (MB/s) |")
    print("|---|---|---|---|---|---|---|")
    for name, outs in runs.items():
        deliver = [x for o in outs for x in o["_deliver"]]
        commit = [x for o in outs for x in o["_commit"]]
        mean = lambda k: sum(o[k] for o in outs) / len(outs)
        print(f"| {name} | {1e3 * mean('round_time'):.0f} | {1e3 * pct(deliver, .5):.0f} / "
              f"{1e3 * pct(deliver, .99):.0f} | {1e3 * pct(commit, .5):.0f} / {1e3 * pct(commit, .99):.0f} | "
              f"{mean('decided'):.2f} | {mean('pulls'):.2f} | {mean('out_mbps') / 8:.2f} |")


if __name__ == "__main__":
    main()
