#!/bin/sh
# Generates C code from GenLib.v and GenTest.v, compiles it, and runs the
# equivalence tests. The generated code, libscheds.a, and the test and
# benchmark executables end up in lib/ and test/ next to this script.
set -e
cd "$(dirname "$0")"

(cd ../../.. && dune build)

# dune build saves what GenLib.v and GenTest.v print in GenLib.output and
# GenTest.output, because GenLib.expected and GenTest.expected exist.
build=../../../_build/default/src/verified_lowering/stringify

rm -rf lib test
mkdir lib test
cp "$build/GenLib.output" lib/gen.out
cp "$build/GenTest.output" test/gen.out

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
