#!/usr/bin/env bash
# Usage: bash verify.sh /path/to/open-math-agents
# Requires the project's pinned formal-conjectures checkout with dependencies.
set -eu -o pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "${1:-"$here/../open-math-agents"}" && pwd)
fc=${OMA_FC:-"$repo/.oma/formal-conjectures"}
module=R_Erdos657_erdos_657_variants_higher_dim_R1
file=reductions/Erdos657.erdos_657.variants.higher_dim.R1.lean
blob=b4c9f1c865a9bfc5222f84a976ae848b765f517c
if [ "$(git -C "$repo" rev-parse "HEAD:$file")" != "$blob" ]; then
  echo "The reduction has changed. See README.md for the reviewed revision." >&2
  exit 1
fi
cd "$fc"
if [ "$(git rev-parse HEAD)" != "9097e2f90e66d2f6244209cb1c07f7120d17ec53" ]; then
  echo "Use the pinned Formal Conjectures revision in README.md." >&2
  exit 1
fi
lake build FormalConjectures/ErdosProblems/657.lean
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/OMAReductions"
git -C "$repo" show "HEAD:$file" > "$work/OMAReductions/$module.lean"
cp "$here"/{CollisionBound,RowIndex,Edges,Euclidean,Sharp}.lean "$work/"
lake env bash -eu -o pipefail -c '
  cd "$1"
  export LEAN_PATH="$1:$LEAN_PATH"
  for f in CollisionBound RowIndex Edges Euclidean "OMAReductions/$2" Sharp; do
    echo "Checking $f"
    lean -o "$f.olean" "$f.lean"
  done
' verify "$work" "$module"
