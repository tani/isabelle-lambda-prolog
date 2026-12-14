#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
if grep -nwE 'sorry|oops|axiomatization|admit|quick_and_dirty|skip_proof|cheat' Core/*.thy Typing/*.thy Backend/*.thy Logic/*.thy; then exit 1; fi
if grep -nwE 'fallback|unifyM|unifyC' Logic/generated/code/LP.scala src/*.scala; then exit 1; fi
./lp --test
./lp both examples/family.lp 'ancestor alice X.'
./lp both examples/hoas.lp 'of (lam (x\ x)) T.'
./lp both examples/hoas.lp 'cbn (app (lam (x\ x)) (lam (x\ x))) M.'
./lp both examples/typed.lp 'apply child bob X.'
./lp --mgu 'pi x\ F x = f x x.'
./lp --mgu 'F a = b.'
if ./lp both examples/family.lp 'parent alice.'; then exit 1; else test "$?" = 2; fi
printf 'parent X dana.\nP = parent, P bob X.\n' | ./lp both examples/family.lp --batch
