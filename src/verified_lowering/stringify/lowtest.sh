#!/bin/sh
# Generates C code from GenLib.v and GenTest.v, compiles it, and runs the
# equivalence tests. The generated code, libscheds.a, and the test and
# benchmark executables end up in lib/ and test/ next to this script.
# The C code is compiled with clang; set CC to use another compiler.
set -e
cd "$(dirname "$0")"
here=$PWD
build=$here/../../../_build/default/src

(cd ../../.. && dune build)

rm -rf lib test
mkdir lib test

# GenLib.v and GenTest.v are passed by absolute path because Rocq looks for a
# relative one in the load path first, where it could find a stale copy in
# _build.
rocq repl -batch \
  -Q "$build/verified_scheduling/atl" ATL \
  -Q "$build/verified_scheduling/codegen" Codegen \
  -Q "$build/examples" Examples \
  -Q "$build/verified_lowering/proof" Lower \
  -Q "$build/verified_lowering/inferpad" Inferpad \
  -Q "$build/verified_lowering/stringify" Stringify \
  -l "$here/GenLib.v" > lib/gen.out
rocq repl -batch \
  -Q "$build/verified_scheduling/atl" ATL \
  -Q "$build/verified_scheduling/codegen" Codegen \
  -Q "$build/examples" Examples \
  -l "$here/GenTest.v" > test/gen.out

CC=${CC:-clang}

cd lib
sh ../cleanoutput.sh gen.out
for f in *.c; do
  $CC -g -Wall -ffast-math -O3 -fopenmp -c "$f" -o "${f%.c}.o"
done
ar rc libscheds.a *.o
ranlib libscheds.a

cd ../test
sh ../cleanoutput.sh gen.out
for f in *.c; do
  $CC -Wall -g -I../lib -fopenmp -L../lib "$f" -lscheds -o "${f%.c}"
done
bash ../run_tests.sh
