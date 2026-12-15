// Verify the integer certificate. A successful run checks every class.
#include "local.hpp"
#include "search.hpp"

int main(int argc, char** argv) {
    using namespace cover;
    try {
        elapsed();
        check(argc==3 || (argc==4 && std::string(argv[3])=="--brute"),
              "usage: verify CATALOG TABLE [--brute]");
        check(std::endian::native==std::endian::little,"little-endian reader required");
        Model m(argv[1],argv[2]);
        rectangles(m);
        stars(m,argc==4);
        Walks graph(m);
        for (Mode k:{Rim,Bare,One,Two,Three,Many}) faces(graph,k);
        cout<<"All inequalities verified. Seconds "<<elapsed()<<endl;
    } catch (const std::exception& e) {
        std::cerr<<"Verification failed: "<<e.what()<<endl;
        return 1;
    }
}
