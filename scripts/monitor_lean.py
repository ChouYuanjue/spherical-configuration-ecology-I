"""Sample runner memory during verification, forwarding the verification exit status."""
import os
from pathlib import Path
import subprocess
import sys
import time


def read(path):
    try:
        return path.read_text().strip()
    except OSError:
        return ""


def fields(path):
    return {k: int(v) for k, v, *_ in map(str.split, read(path).splitlines())
            if v.isdigit()}


def groups():
    root = Path("/sys/fs/cgroup")
    for line in read(Path("/proc/self/cgroup")).splitlines():
        if line.startswith("0::"):
            p = (root / line[3:].lstrip("/")).resolve()
            while p.is_relative_to(root) and p != root:
                if (p / "memory.current").exists():
                    yield p
                p = p.parent


def counters(paths):
    result = {"host.oom_kill": fields(Path("/proc/vmstat")).get("oom_kill")}
    for p in paths:
        for key, value in fields(p / "memory.events").items():
            if key in ("oom", "oom_kill", "oom_group_kill", "max"):
                result[f"{p.name}.{key}"] = value
    return result


def main():
    paths = list(groups())
    start = counters(paths)
    print("Memory scope:", paths or "host", "limits (bytes):",
          [read(p / "memory.max") for p in paths], "baseline:", start, flush=True)
    proc = subprocess.Popen([sys.executable, "-u", "scripts/ci_delivery.py", "run"])
    peak = last = 0
    previous = {}
    while True:
        mem = fields(Path("/proc/meminfo"))
        free = mem.get("MemAvailable:", 0) // 1024
        raw = read(paths[0] / "memory.current") if paths else ""
        used = int(raw) // 1048576 if raw.isdigit() else mem.get("MemTotal:", 0) // 1024 - free
        peak = max(peak, used)
        delta = {k: v - start[k] for k, v in counters(paths).items()
                 if v is not None and start.get(k) is not None}
        code = proc.poll()
        if code is not None or delta != previous or time.monotonic() - last >= 10:
            msg = f"MiB current={used} sampled_peak={peak} host_available={free} events_delta={delta}"
            print(msg, flush=True)
            previous, last = delta, time.monotonic()
        if code is not None:
            if os.getenv("GITHUB_STEP_SUMMARY"):
                with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as out:
                    print("Lean memory:", msg, file=out)
            return code if code >= 0 else 128 - code
        try:
            proc.wait(timeout=1)
        except subprocess.TimeoutExpired:
            pass


if __name__ == "__main__":
    sys.exit(main())
