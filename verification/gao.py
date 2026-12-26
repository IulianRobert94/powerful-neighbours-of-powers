#!/usr/bin/env python3
"""Build Gao's classification in small batches to limit peak memory."""
import os
import subprocess

def build(*targets):
    print("Checking", *targets, flush=True)
    env = dict(os.environ, LEAN_NUM_THREADS="2")
    subprocess.run(["lake", "--no-ansi", "--no-cache", "build", *targets], env=env, check=True)

if __name__ == "__main__":
    build("HigherPowerful", "Five.Implication")
    for start in range(0, 41, 2):
        build(*(f"Five.Parts.P{n:03}" for n in range(start, min(start + 2, 41))))
    build("HigherPowerfulFive")
