// Expose model.hpp's complete ordered relation on the printed catalog.
// Python independently derives the expected relation from site rotations.
#include "model.hpp"

int main() {
  int n;
  std::cin >> n;
  cover::check(n == 1245, "unexpected disk count");
  cover::Group group;
  std::vector<cover::Disk> disks(n);
  for (auto &disk : disks)
    disk.parse(std::cin);
  for (int i = 0; i < n; ++i)
    for (int j = 0; j < n; ++j)
      for (int k = 0; k < 48; ++k)
        if (cover::compatible(disks[i].first,
                              disks[j].first.relabel(group.p[k]))) {
          std::uint32_t code = (i * n + j) * 48 + k;
          std::cout.write(reinterpret_cast<const char *>(&code), sizeof(code));
        }
  return !std::cout.good();
}
