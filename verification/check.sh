#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
case "${1:-}" in
  ""|--full) ;;
  *) echo "Usage: $0 [--full]" >&2; exit 2 ;;
esac

# grep returns 1 for a clean scan. A missing or unreadable file is an error.
reject_matches() {
  if grep -nwE "$@"; then
    exit 1
  else
    status=$?
    [ "$status" -eq 1 ] || exit "$status"
  fi
}
reject_matches 'sorry|oops|axiomatization|admit|quick_and_dirty|skip_proof|cheat' \
  Core/*.thy Typing/*.thy Backend/*.thy Logic/*.thy Proof/*.thy
reject_matches 'fallback|unifyM|unifyC' Logic/generated/code/LP.scala src/*.scala

if [ "${1:-}" = --full ]; then
  "${ISABELLE:-isabelle}" build -D .
fi

./lp --test
./lp both examples/family.lp 'ancestor alice X.'
./lp both examples/hoas.lp 'of (lam (x\ x)) T.'
./lp both examples/hoas.lp 'cbn (app (lam (x\ x)) (lam (x\ x))) M.'
./lp both examples/typed.lp 'apply child bob X.'
./lp --mgu 'pi x\ F x = f x x.'
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
check_status() {
  expected=$1
  shift
  actual=0
  ./lp "$@" >"$tmp/out" 2>"$tmp/err" || actual=$?
  if [ "$actual" != "$expected" ]; then
    cat "$tmp/out" "$tmp/err" >&2
    echo "Expected exit $expected, got $actual for $*" >&2
    exit 1
  fi
}
for mode in naive wam both; do
  check_status 3 "$mode" /dev/null 'F a = b.'
  test ! -s "$tmp/out"
  grep -F 'Miller pattern violation: F a = b' "$tmp/err"
  check_status 3 "$mode" /dev/null 'F a = b ; F = (x\ b).'
  grep -Fx 'F = (x0\ b)' "$tmp/out"
  grep -Fq 'Miller pattern violation' "$tmp/err"
done
check_status 3 --mgu 'F a = b, a = a.'
grep -F 'Miller pattern violation: F a = b' "$tmp/err"
check_status 0 both /dev/null 'a = b.'
grep -Fx 'no answer' "$tmp/out"
test ! -s "$tmp/err"
check_status 4 both /dev/null 'true.' 1
grep -F 'Search depth exceeded' "$tmp/err"
check_status 2 both examples/family.lp 'parent alice.'
grep -Fq 'type error' "$tmp/err"
printf 'F a = b.\nparent bob X.\n' > "$tmp/queries"
check_status 3 both examples/family.lp --batch < "$tmp/queries"
grep -Fx 'X = dana' "$tmp/out"
grep -Fq 'Miller pattern violation' "$tmp/err"

# QuantifiedExamples.shared_execution, for both orders of quantification.
check_status 0 both /dev/null --batch < verification/quantified.queries
test ! -s "$tmp/err"
grep -v '^?- ' "$tmp/out" > "$tmp/answers"
printf '%s\n' yes 'no answer' yes 'no answer' > "$tmp/expected"
diff -u "$tmp/expected" "$tmp/answers"

# Operational regression only. In the second query f cannot depend on z.
check_status 0 both verification/miller.lp --batch < verification/miller.queries
test ! -s "$tmp/err"
grep -v '^?- ' "$tmp/out" > "$tmp/answers"
printf '%s\n' yes 'no answer' yes > "$tmp/expected"
diff -u "$tmp/expected" "$tmp/answers"
