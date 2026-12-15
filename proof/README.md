# Finite planar covers and the projective plane

See the [table specification and verification guide](../VERIFICATION.md). The compressed [integer table](charges.xz) is an essential part of Lemma 8. The argument applies to arbitrary finite fold.

## Verify

Use a little-endian machine with Python 3.9 or later, the standard library including `lzma`, and a C++20 compiler with 32-bit `int`. In the directory containing this file run

```sh
python3 -B verify.py --brute
```

This regenerates the disk catalog, checks the three SHA-256 digests, decompresses the certificate, builds the program and checks all the inequalities. The driver uses a temporary directory and does not need a network connection. The brute option sums every node assignment explicitly. Allow a few gigabytes of memory. The [full reference run](runs/first-standalone.log) took 376 seconds with about 2.4 GB peak resident memory. The last result line must begin `All inequalities verified.` with process exit status zero.

Without `--brute` the four-port check can use upper bounds on two end charges to skip sums that cannot violate the inequality. All face searches are the same. The [undefined-behavior sanitizer run](runs/ubsan.log) used this option with Clang, `-O2 -fsanitize=undefined -fno-sanitize-recover=all`. No optimizer or graph library is used during verification.

Set the environment variable `CXX` to a compiler executable or use `--cxx`. To run the main program manually, the following commands write the intermediate files to a fresh directory.

```sh
work=$(mktemp -d)
python3 -B catalog.py > "$work/catalog.txt"
python3 -c 'import lzma,sys; sys.stdout.buffer.write(lzma.decompress(open("charges.xz","rb").read()))' > "$work/charges.bin"
c++ -std=c++20 -O3 main.cpp -o "$work/verify"
"$work/verify" "$work/catalog.txt" "$work/charges.bin" --brute
```

## Guide to the checks

| Source | Mathematical role |
| --- | --- |
| [catalog.py](catalog.py) | Enumerates the decorated disks and their words, including both readings and the six long-strip choices. |
| [model.hpp](model.hpp) | Constructs the 48 label permutations and every compatible link. Checks the input dimensions, reverse fees and token ranges. |
| [local.hpp](local.hpp) | Checks the link rectangles and the full node products of Section 5. |
| [walks.hpp](walks.hpp) | Constructs the directed graph and verifies the integer potential on every arc. |
| [masks.hpp](masks.hpp) | Constructs the six mask tests and the segment bounds. |
| [search.hpp](search.hpp) | Checks matching endpoints, frame closure and the two necessary conditions for unrestricted additional periods. |
| [main.cpp](main.cpp) | Runs all checks, failing on any rejected inequality. |
| [verify.py](verify.py) | Rebuilds the inputs, compiles and runs the verifier. |

Modes $-1$ and $0$ check empty faces without and with a bare edge. Modes $1,2,3$ check faces with one apex according to the maximum number of marks in one corner. Mode $4$ checks every face containing at least two apexes. The potential also covers the exterior. The search never enumerates sheets or draws a candidate cover of bounded size.

## Other checks

The [second implementation](../referee/independent/README.md) was written separately from the mathematical description and the compressed data. It constructs its own catalog and link lists. The two implementations use different numbering for the six face modes. The [disk reconstruction](../referee/check_disks.py) and [frame example](../referee/check_frame.py) provide additional checks. The independent implementation and diagnostics are for cross-checking. The first command above suffices to reproduce the verification used in the manuscript.
