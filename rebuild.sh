#!/bin/sh
set -eu
cd "$(dirname "$0")"
isa=${ISABELLE:-isabelle}
if [ "${1:-}" != --scala-only ]; then
  "$isa" build -e -d . LP_Search LP_HOHH
fi
sc=$("$isa" getenv -b SCALA_HOME)
export JAVA_HOME=$("$isa" getenv -b ISABELLE_JDK_HOME)
mkdir -p lib
cp "$sc"/lib/scala-library-2.13*.jar lib/scala-library.jar
cp "$sc"/lib/scala3-library_3-*.jar lib/scala3-library.jar
cp "$sc"/LICENSE lib/LICENSE-Scala
"$sc/bin/scalac" -no-indent -release:17 -color:never -d lib/lp.jar Logic/generated/code/LP.scala src/*.scala
./lp --test
