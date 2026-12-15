# Supplementary checks

Run `python3 -B tests/check.py` from the repository root. The [driver](check.py) generates and validates the inputs in a temporary directory. It uses the same Python and compiler requirements as the primary verifier, with the undefined behavior sanitizer enabled. The [reference log](check.log) is provided for comparison.

* [incidence.py](incidence.py) starts from oriented polygon incidences and minimizes the label records over all 48 permutations. All 1,245 catalog rows agree, including successor indices, words and changes of coordinates. It checks additional periods up to strip length 69.
* [maps.py](maps.py) follows the original face walks and their images under splitting and contraction in synthetic rotation systems. It checks 703,104 darts, including loops and repeated nodes. These maps need not be planar. This test exercises the local recording rules.
* [phases.cpp](phases.cpp) compares the transition relation with a direct test of the available prefixes and suffixes. It also checks permutation updates, the counts, the set of missed pairs and the empty cache sentinel.
* [attack.cpp](attack.cpp) tests all 74,401,200 triples of roots and permutation against set-based compatibility. It extracts the walks in [the examples](../colors/examples.py) from the verification graph. In turn it subtracts one unit at each corner of the five tight examples. The search detects all 24 resulting violations. It also checks synthetic graphs against direct enumeration, including parallel edges, cuts inside an interval, noncommuting label changes, extendible banks and visits to a common node on several branches. Finally it tests the array partition on all Boolean predicates through length sixteen.

These tests are optional. The two main programs independently check all of the required inequalities.
