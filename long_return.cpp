// Independent first return of one 100-pair word. No partition or spacing formula.
// Build with c++ -O3 -std=c++17 long_return.cpp -o /tmp/long_return
#include <array>
#include <cstdint>
#include <iostream>

constexpr int budget = 18;
constexpr int width = 10;
constexpr int patterns = 1 << width;
constexpr int chunks = 100 / width;
constexpr std::uint64_t prediction = 1190030047;
using Word = std::array<unsigned, chunks>;

struct Result {
    std::uint16_t bits;
    std::uint16_t free;
};

static Result table[budget + 1][patterns];

// Visit a ten-pair segment in order, carrying the supply across every bit.
// An unreachable input could return more than 18 twos. We never look up
// such a supply because free twos plus the total number of ones stays 18.
void build_table() {
    for (unsigned f = 0; f <= budget; ++f) {
        for (unsigned x = 0; x < patterns; ++x) {
            Result r{static_cast<std::uint16_t>(x), static_cast<std::uint16_t>(f)};
            for (int j = 0; j < width; ++j) {
                unsigned bit = 1u << j;
                if (r.bits & bit) {
                    r.bits ^= bit;
                    ++r.free;
                } else if (r.free > 0) {
                    r.bits ^= bit;
                    --r.free;
                }
            }
            table[f][x] = r;
        }
    }
}

int main() {
    build_table();
    constexpr std::array<int, budget> high{
        2, 4, 5, 8, 9, 10, 14, 15, 16, 17, 18, 24, 25, 26, 27, 28, 29, 30
    };
    Word state{};
    for (int j : high)
        state[(j - 1) / width] |= 1u << ((j - 1) % width);
    const Word start = state;
    unsigned free = 0;
    for (std::uint64_t t = 1; t <= prediction; ++t) {
        for (auto &segment : state) {
            const Result r = table[free][segment];
            segment = r.bits;
            free = r.free;
        }
        if (state == start) {
            std::cout << "First return at turn " << t << " with " << free << " free twos.\n";
            return t == prediction && free == 0 ? 0 : 1;
        }
    }
    std::cerr << "No return by the predicted turn.\n";
    return 1;
}
