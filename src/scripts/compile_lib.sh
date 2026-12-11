# Compiles every .c file in the current directory into libscheds.a.
set -e
CC=${CC:-clang}
for f in *.c; do
  $CC -g -Wall -ffast-math -O3 -fopenmp -c "$f" -o "${f%.c}.o"
done
ar rc libscheds.a *.o
ranlib libscheds.a
