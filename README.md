# Negami's planar cover conjecture

This repository contains the integer certificate and verification programs for the computer-assisted proof by Rishikesh Gajjala. The mathematical argument reduces the question for all finite covers to inequalities on a finite list of disks and a weighted graph of possible face boundaries. The programs check these inequalities. They use no bound on the number of sheets.

## Reproduce the computation

Use Python 3.9 or later with the standard `lzma` module and a C++20 compiler, on a little-endian machine with a 32-bit C++ `int`. Allow several gigabytes of free memory. From the repository root run either command.

```sh
python3 -B referee/independent/reproduce.py
```

This [implementation](referee/independent/README.md) reconstructs the geometry directly, maximizes the node sums over pairs of paths and checks all six face cases. Expect exit status zero and a final line ending in `All local bounds and all six face modes verified.` The [recorded run](referee/independent/paper-order.log) took about two minutes.

```sh
python3 -B proof/verify.py --brute
```

This [implementation](proof/README.md) constructs the geometry with Python, evaluates every node assignment separately and checks all six face cases. Expect exit status zero and a final line beginning `All inequalities verified.` The [recorded run](proof/runs/first-standalone.log) took about six minutes.

Each command checks the same [integer table](proof/charges.xz) in full, compiles in a temporary directory and requires no network access. Run the programs in succession for a cross-check. Set `CXX` to a compiler executable if necessary. Both implementations were developed during the same AI-assisted research project. Their agreement is a check on the calculation. The mathematical reduction from covers to these tests also needs review.

## What to compare

| Quantity | Result |
| --- | ---: |
| Rooted disk types | 1,245 |
| Compatible directed link records | 841,392 |
| Local assignments at nodes | 40,382,557,016 |
| Distinct four-index tests at links | 23,747,955 |
| Returns below the bound with identity permutation, no apex or one apex | 0 |
| Such returns with two chosen intervals | 34,566,456 |
| Of these, returns with equal axis sums | 3,024,502 |
| Of these, returns passing the ordered pair test | **0** |

The [verification guide](VERIFICATION.md) specifies the data format, traversal order, arithmetic bounds and small examples. The two implementations use different numbering for the same six cases. The optional order in the independent program can change the number of intermediate states visited.

## Additional tests

The following commands check the equality and permutation examples, the geometric catalog, and the word tests. The [last program](shortproof/EXTRA.md) also repeats the search in reverse.

```sh
python3 -B referee/check_equalities.py
python3 -B referee/check_frame.py
python3 -B referee/check_disks.py
python3 -B redteam/geometry_checks/check.py
python3 -B referee/independent/reproduce.py --independent-order
python3 -B shortproof/replay.py
```

The two main commands verify the complete list of numerical assertions without these additional tests. The numerical optimization used to find the certificate is unnecessary for verification.

