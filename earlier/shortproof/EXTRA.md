# Additional checks

These optional tests share components of the main checker. The [separately implemented verifier](../referee/independent/README.md) has its own decoder and geometric construction.

To run all five tests here, use `python3 -B replay.py`. The prerequisites are the same as for the [main checker](../proof/README.md).

* [Mask tests](final_rules.cpp) read the letters of the disk words in each of the 48 coordinate systems. They check the transitions in both directions, including prefixes and suffixes of periodic words. They also compare the path search with an explicit product graph on synthetic inputs.
* [Ring tests](many_rings.cpp) generate small weighted cycles of real disk types. For these cases a second calculation reads the words directly and checks both extension choices. The tests include inputs designed to fail.
* [Short physical words](physical.hpp), run by [main.cpp](main.cpp), checks all eligible words of original perimeter four through ten with zero or one interior apex. It uses cyclic positions in the physical word. The reference run checked 1,733 oriented word classes.
* [Long physical words](long.cpp) handles all larger original perimeters with zero or one interior apex. It uses lower bounds on the cost of the remaining marks and the required number of unmarked letters.
* [Reverse traversal](many_exact.cpp) uses the main masked graph for faces with at least two apexes. It starts at each target, searches backward and reconstructs the original prices without the graph potential. It checks the two selected intervals on the literal marked words. It reproduced the 34,566,456 identity-frame returns, of which 3,024,502 have equal axis counts and none passes both tests.

The randomized comparisons exercise the code. The proof uses the exhaustive checks in the manuscript.

