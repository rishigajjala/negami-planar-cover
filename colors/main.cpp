#include "faces.hpp"

int main(int argc, char** argv) {
    using namespace cover;
    try {
        elapsed();
        check(argc == 3, "usage: verify CATALOG CERTIFICATE");
        static_assert(std::endian::native == std::endian::little && sizeof(int) == 4);
        std::ifstream data(argv[2], std::ios::binary);
        auto header = read<Price>(data, 2);
        check(header[0] == 0x434f4c31 && header[1] == 1610612736, "header");
        Model model(argv[1], header[1]);
        Walks graph(model, data);
        graph.nodes();
        for (int mode = 0; mode < 3; ++mode)
            simpleFaces(graph, mode);
        cout << "All inequalities verified. Seconds " << elapsed() << endl;
    } catch (const std::exception& e) {
        std::cerr << "Verification failed: " << e.what() << endl;
        return 1;
    }
}
