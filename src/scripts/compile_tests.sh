# Compiles every .c file in the current directory into an executable linked
# against the libscheds.a in directory $1.
set -e
CC=${CC:-clang}
for f in *.c; do
  $CC -Wall -g -I"$1" -fopenmp -L"$1" "$f" -lscheds -o "${f%.c}"
done
