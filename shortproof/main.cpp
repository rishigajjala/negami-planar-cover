#include "physical.hpp"

int main(int argc,char** argv) {
    try {
        cover::elapsed();
        cover::check(argc==3,"usage: physical catalog charges");
        cover::Model data(argv[1],argv[2]);
        cover::physical::Checker(data).verify();
        return 0;
    } catch (const std::exception& err) {
        std::cerr<<"verification failed: "<<err.what()<<std::endl;
        return 1;
    }
}
