# Source from the lean directory. No Lake fetch or modification of dependencies.
base=${YM_LEAN_BASE:-"$PWD/../../../yang-mills-exact-setup/openai-yang-mills-base"}
export LEAN_PATH="$PWD:$PWD/../../critical/lean:$PWD/../../upper/lean:$PWD/../../closure/lean"
for p in "$base"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$p"; done
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.32.0/bin:$PATH"
