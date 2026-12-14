#!/bin/sh
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
main=Main
case "${1:-}" in
  --test) main=Tests; shift; cd "$root";;
esac
exec java -Xss16m -Xmx1g -cp "$root/lib/*" "$main" "$@"
