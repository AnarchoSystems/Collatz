#!/usr/bin/env bash
# UNTRUSTED JOB. Builds a candidate tree and exports its kernel terms for the
# trusted comparator. Runs in a disposable job without credentials or caches;
# everything it writes is treated as adversarial data downstream.
# Usage: build_export.sh TRUSTED_DIR WORK_DIR OUT_DIR
# Writes OUT_DIR/{status.json,decls.txt,export.ndjson.gz,*.log}.
set -uo pipefail
T=$(realpath "$1"); W=$(realpath "$2"); O=$(realpath "$3")
mkdir -p "$O"
build=ok; target=absent
cd "$W" || exit 1
lake build > "$O/build-std.log" 2>&1 || build=fail
cd "$W/optional/sieve" || exit 1
lake exe cache get > "$O/cache.log" 2>&1 || true
lake build > "$O/build-sieve.log" 2>&1 || build=fail
# ProofTarget only builds once a proof exists; failure here is the normal state.
if lake build ProofTarget > "$O/build-target.log" 2>&1; then target=built; fi
roots=(Sieve)
[ "$target" = built ] && roots+=(ProofTarget)
while IFS= read -r f; do
  m=${f%.lean}; roots+=("${m//\//.}")
done < <(cd "$W" && git ls-files -- 'Collatz/*.lean' 'obstructions/*.lean')
if [ "$build" = ok ]; then
  if lake env lean --run "$T/scripts/gate/ListDecls.lean" "${roots[@]}" > "$O/decls.txt" 2> "$O/list.log"; then
    extra=(ReferenceCollatz.Statement ReferenceCollatz.equivalent Collatz.Conjecture Iff propext Classical.choice Quot.sound)
    mapfile -t names < "$O/decls.txt"
    if lake env leanexport "${roots[@]}" -- "${names[@]}" "${extra[@]}" 2> "$O/export.log" \
         | gzip -6 > "$O/export.ndjson.gz" && [ "${PIPESTATUS[0]}" -eq 0 ]; then :; else build=fail; fi
  else
    build=fail
  fi
fi
printf '{"build": "%s", "proof_target": "%s"}\n' "$build" "$target" > "$O/status.json"
cat "$O/status.json"
