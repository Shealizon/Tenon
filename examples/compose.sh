#!/usr/bin/env bash
# Exercise planning, verification and downstream use in a fresh Lean project.
set -euo pipefail

demo=$(mktemp -d)
plan="$demo/plan.json"
project="$demo/Demo"
printf '工作目录 %s\n' "$demo"
mkdir "$project"
printf '%s\n' 'leanprover/lean4:v4.35.0' > "$project/lean-toolchain"
printf '%s\n' 'name = "Demo"' '[[lean_lib]]' 'name = "Demo"' > "$project/lakefile.toml"

tenon plan init "$plan" result '对任意自然数 a,b，(a+b)+1=(b+a)+1。' --lean-only
tenon plan split "$plan" result <<'JSON'
{
  "via": "先交换两个加数，再对等式两边应用后继函数。",
  "children": [{"id": "swap", "kind": "leaf", "statement": "对任意自然数 a,b，a+b=b+a。"}]
}
JSON
tenon plan next "$plan"

tenon plan draft "$plan" swap 'Demo#swap' --init-workspace '加法' \
  --file Demo.lean --decl Demo.swap | tenon tree "$project" --add -
tenon plan bind "$plan" swap 'Demo#swap'
cat > "$project/Demo.lean" <<'LEAN'
theorem Demo.swap (a b : Nat) : a + b = b + a := Nat.add_comm a b
LEAN
tenon check "$project" Demo.lean --edit '证明加法交换律'
tenon verify "$project" --plan "$plan" --brief
tenon plan next "$plan"

tenon plan draft "$plan" result 'Demo#result' --kind theorem \
  --file Demo.lean --decl Demo.result | tenon tree "$project" --add -
tenon plan bind "$plan" result 'Demo#result'
cat >> "$project/Demo.lean" <<'LEAN'

theorem Demo.result (a b : Nat) : (a + b) + 1 = (b + a) + 1 :=
  congrArg Nat.succ (Demo.swap a b)
LEAN
tenon check "$project" Demo.lean --edit '应用后继函数'
tenon verify "$project" --plan "$plan" --brief
tenon plan check "$plan"
