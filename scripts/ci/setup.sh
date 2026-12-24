#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Prepare a GitHub runner: disk space, swap, Lean toolchain, prebuilt Mathlib. Nothing of this project is fetched.
set -eo pipefail
sudo rm -rf /usr/share/dotnet /usr/local/lib/android /opt/ghc /opt/hostedtoolcache/CodeQL
sudo fallocate -l 8G /swap_ci && sudo chmod 600 /swap_ci && sudo mkswap /swap_ci >/dev/null && sudo swapon /swap_ci
[ -x /usr/bin/time ] || { sudo apt-get update -qq && sudo apt-get install -y -qq time; }
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
export PATH="$HOME/.elan/bin:$PATH"
cd lean
test ! -e .lake/build/lib/lean/LRSpectrumFull
lake exe cache get
test ! -e .lake/build/lib/lean/LRSpectrumFull   # none of our compiled files may exist before the build
lean --version; nproc; free -g; df -h .; lscpu | grep -i 'model name' || true
