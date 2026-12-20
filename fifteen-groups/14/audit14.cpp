// Independent exact verifier for an index-one 5-GDD of type g^15 (default g=14).
// Written from scratch from the mathematical definition without reading any finder code.
//
// Usage:
//   audit14 <blocks_file> [g=14] [--self-test]
//
// Definition checked directly with zero symmetry assumptions:
//   - Points: V = {0, 1, ..., 15g - 1}
//   - Groups (teams): G_t = {x in V : x % 15 == t} for t in {0, ..., 14}
//   - Strict canonical ASCII LF format: single-space-separated canonical base-10 integers,
//     5 strictly increasing integers per line, strictly increasing lines as integer 5-tuples,
//     no CR bytes, no blank lines, single trailing LF.
//   - Exactly 21*g^2/2 distinct 5-blocks, each hitting 5 distinct teams.
//   - Every point appears in exactly 7*g/2 blocks.
//   - All binom(15g, 2) unordered pairs inspected in an explicit flat V x V table:
//       * all 15*g*(g-1)/2 within-team pairs occur 0 times;
//       * all 105*g^2 cross-team pairs occur exactly 1 time.

#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <vector>

namespace {

constexpr int U = 15;
constexpr int K = 5;

using Block = std::array<int, K>;

// Minimal standalone SHA-256 implementation (FIPS 180-4) for raw byte hashing.
std::string sha256_hex(const std::string& data) {
    static const uint32_t k[64] = {
        0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
        0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
        0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
        0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
        0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
        0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
        0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
        0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
    };
    auto rotr = [](uint32_t x, unsigned n) -> uint32_t { return (x >> n) | (x << (32u - n)); };
    uint32_t h[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };
    std::vector<uint8_t> msg(data.begin(), data.end());
    uint64_t bit_len = static_cast<uint64_t>(msg.size()) * 8u;
    msg.push_back(0x80u);
    while ((msg.size() % 64u) != 56u) msg.push_back(0u);
    for (int i = 7; i >= 0; --i) msg.push_back(static_cast<uint8_t>((bit_len >> (i * 8)) & 0xffu));

    for (size_t off = 0; off < msg.size(); off += 64u) {
        uint32_t w[64];
        for (int i = 0; i < 16; ++i) {
            w[i] = (static_cast<uint32_t>(msg[off + 4 * i]) << 24) |
                   (static_cast<uint32_t>(msg[off + 4 * i + 1]) << 16) |
                   (static_cast<uint32_t>(msg[off + 4 * i + 2]) << 8) |
                   (static_cast<uint32_t>(msg[off + 4 * i + 3]));
        }
        for (int i = 16; i < 64; ++i) {
            uint32_t s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >> 3);
            uint32_t s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16] + s0 + w[i - 7] + s1;
        }
        uint32_t a = h[0], b = h[1], c = h[2], d = h[3];
        uint32_t e = h[4], f = h[5], g = h[6], hh = h[7];
        for (int i = 0; i < 64; ++i) {
            uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = hh + S1 + ch + k[i] + w[i];
            uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = S0 + maj;
            hh = g; g = f; f = e; e = d + t1;
            d = c; c = b; b = a; a = t1 + t2;
        }
        h[0] += a; h[1] += b; h[2] += c; h[3] += d;
        h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
    }
    std::ostringstream oss;
    oss << std::hex << std::setfill('0');
    for (int i = 0; i < 8; ++i) oss << std::setw(8) << h[i];
    return oss.str();
}

struct CheckResult {
    bool ok = false;
    std::string error;
    int v = 0;
    int blocks = 0;
    int expected_blocks = 0;
    int expected_degree = 0;
    int64_t total_pairs = 0;
    int64_t cross_pairs_once = 0;
    int64_t same_pairs_zero = 0;
};

bool parse_strict_bytes(const std::string& raw, int v, std::vector<Block>& out, std::string& err) {
    out.clear();
    if (raw.empty()) {
        err = "empty file";
        return false;
    }
    if (raw.back() != '\n') {
        err = "missing trailing LF";
        return false;
    }
    for (size_t i = 0; i < raw.size(); ++i) {
        unsigned char ch = static_cast<unsigned char>(raw[i]);
        if (ch == '\r') {
            err = "CR byte forbidden";
            return false;
        }
        if (!(ch == '\n' || ch == ' ' || (ch >= '0' && ch <= '9'))) {
            err = "illegal byte at offset " + std::to_string(i);
            return false;
        }
    }

    size_t pos = 0;
    size_t line_no = 0;
    Block prev{};
    bool has_prev = false;

    while (pos < raw.size()) {
        size_t nl = raw.find('\n', pos);
        if (nl == std::string::npos) {
            err = "internal parse error: missing newline";
            return false;
        }
        ++line_no;
        if (nl == pos) {
            err = "blank line at line " + std::to_string(line_no);
            return false;
        }
        std::string line = raw.substr(pos, nl - pos);
        pos = nl + 1;

        if (line.front() == ' ' || line.back() == ' ') {
            err = "leading or trailing space at line " + std::to_string(line_no);
            return false;
        }

        Block blk{};
        int count = 0;
        size_t i = 0;
        while (i < line.size()) {
            if (count >= K) {
                err = "too many tokens at line " + std::to_string(line_no);
                return false;
            }
            size_t j = i;
            while (j < line.size() && line[j] != ' ') ++j;
            if (j == i) {
                err = "consecutive spaces at line " + std::to_string(line_no);
                return false;
            }
            if (j - i > 1 && line[i] == '0') {
                err = "leading zero at line " + std::to_string(line_no);
                return false;
            }
            if (j - i > 9) {
                err = "integer overflow at line " + std::to_string(line_no);
                return false;
            }
            int val = 0;
            for (size_t t = i; t < j; ++t) val = val * 10 + (line[t] - '0');
            if (val < 0 || val >= v) {
                err = "point out of range at line " + std::to_string(line_no);
                return false;
            }
            blk[count++] = val;
            i = (j == line.size()) ? j : j + 1;
            if (j < line.size() && i == line.size()) {
                err = "trailing space at line " + std::to_string(line_no);
                return false;
            }
        }
        if (count != K) {
            err = "wrong token count (" + std::to_string(count) + ") at line " + std::to_string(line_no);
            return false;
        }
        for (int t = 1; t < K; ++t) {
            if (blk[t - 1] >= blk[t]) {
                err = "block not strictly increasing at line " + std::to_string(line_no);
                return false;
            }
        }
        if (has_prev && !(prev < blk)) {
            err = (prev == blk ? "duplicate block at line " : "blocks not strictly sorted at line ") + std::to_string(line_no);
            return false;
        }
        prev = blk;
        has_prev = true;
        out.push_back(blk);
    }
    return true;
}

CheckResult verify_blocks_direct(const std::vector<Block>& blocks, int g) {
    CheckResult res;
    if (g <= 0 || (g % 2) != 0) {
        res.error = "g must be a positive even integer";
        return res;
    }
    const int v = U * g;
    const int expected_blocks = (21 * g * g) / 2;
    const int expected_deg = (7 * g) / 2;
    const int64_t expected_cross = static_cast<int64_t>(105) * g * g;
    const int64_t expected_same = static_cast<int64_t>(U) * g * (g - 1) / 2;
    const int64_t expected_total = static_cast<int64_t>(v) * (v - 1) / 2;

    res.v = v;
    res.blocks = static_cast<int>(blocks.size());
    res.expected_blocks = expected_blocks;
    res.expected_degree = expected_deg;
    res.total_pairs = expected_total;

    if (static_cast<int>(blocks.size()) != expected_blocks) {
        res.error = "wrong block count: got " + std::to_string(blocks.size()) + ", expected " + std::to_string(expected_blocks);
        return res;
    }

    // Check uniqueness directly even when called on non-file block lists.
    {
        std::vector<Block> sorted = blocks;
        for (size_t idx = 0; idx < sorted.size(); ++idx) {
            for (int t = 0; t < K; ++t) {
                if (sorted[idx][t] < 0 || sorted[idx][t] >= v) {
                    res.error = "point out of range in block " + std::to_string(idx);
                    return res;
                }
            }
            for (int t = 1; t < K; ++t) {
                if (sorted[idx][t - 1] >= sorted[idx][t]) {
                    res.error = "block not strictly sorted at index " + std::to_string(idx);
                    return res;
                }
            }
        }
        std::sort(sorted.begin(), sorted.end());
        for (size_t idx = 1; idx < sorted.size(); ++idx) {
            if (sorted[idx - 1] == sorted[idx]) {
                res.error = "duplicate block detected";
                return res;
            }
        }
    }

    std::vector<int> deg(v, 0);
    std::vector<uint32_t> pair_count(static_cast<size_t>(v) * v, 0u);

    for (size_t b = 0; b < blocks.size(); ++b) {
        const Block& blk = blocks[b];
        int team_mask = 0;
        for (int i = 0; i < K; ++i) {
            int p = blk[i];
            int team = p % U;
            if (team_mask & (1 << team)) {
                res.error = "block " + std::to_string(b) + " hits team " + std::to_string(team) + " more than once";
                return res;
            }
            team_mask |= (1 << team);
            deg[p]++;
        }
        for (int i = 0; i < K; ++i) {
            for (int j = i + 1; j < K; ++j) {
                int a = blk[i];
                int c = blk[j];
                pair_count[static_cast<size_t>(a) * v + c]++;
            }
        }
    }

    for (int p = 0; p < v; ++p) {
        if (deg[p] != expected_deg) {
            res.error = "point " + std::to_string(p) + " has degree " + std::to_string(deg[p]) +
                        ", expected " + std::to_string(expected_deg);
            return res;
        }
    }

    int64_t cross_once = 0;
    int64_t same_zero = 0;
    for (int a = 0; a < v; ++a) {
        for (int c = a + 1; c < v; ++c) {
            uint32_t cnt = pair_count[static_cast<size_t>(a) * v + c];
            bool same_team = ((a % U) == (c % U));
            if (same_team) {
                if (cnt != 0u) {
                    res.error = "teammate pair (" + std::to_string(a) + "," + std::to_string(c) +
                                ") covered " + std::to_string(cnt) + " times";
                    return res;
                }
                ++same_zero;
            } else {
                if (cnt != 1u) {
                    res.error = "cross-team pair (" + std::to_string(a) + "," + std::to_string(c) +
                                ") covered " + std::to_string(cnt) + " times";
                    return res;
                }
                ++cross_once;
            }
        }
    }

    if (cross_once != expected_cross || same_zero != expected_same || (cross_once + same_zero) != expected_total) {
        res.error = "pair count total mismatch";
        return res;
    }

    res.cross_pairs_once = cross_once;
    res.same_pairs_zero = same_zero;
    res.ok = true;
    return res;
}

CheckResult verify_raw_bytes(const std::string& raw, int g) {
    CheckResult res;
    if (g <= 0 || (g % 2) != 0) {
        res.error = "g must be a positive even integer";
        return res;
    }
    std::vector<Block> blocks;
    std::string perr;
    if (!parse_strict_bytes(raw, U * g, blocks, perr)) {
        res.error = "format error: " + perr;
        return res;
    }
    return verify_blocks_direct(blocks, g);
}

std::string serialize_canonical(std::vector<Block> blocks) {
    for (auto& b : blocks) std::sort(b.begin(), b.end());
    std::sort(blocks.begin(), blocks.end());
    std::ostringstream oss;
    for (const auto& b : blocks) {
        oss << b[0] << ' ' << b[1] << ' ' << b[2] << ' ' << b[3] << ' ' << b[4] << '\n';
    }
    return oss.str();
}

bool run_self_tests(const std::string& raw, const std::vector<Block>& good_blocks, int g) {
    const int v = U * g;
    int neg_rejected = 0;
    int pos_accepted = 0;

    auto expect_reject_raw = [&](const std::string& name, const std::string& mutated) -> bool {
        auto r = verify_raw_bytes(mutated, g);
        if (r.ok) {
            std::cerr << "SELF-TEST FAILURE: accepted invalid raw case: " << name << "\n";
            return false;
        }
        ++neg_rejected;
        return true;
    };

    auto expect_reject_blocks = [&](const std::string& name, const std::vector<Block>& mutated) -> bool {
        auto r = verify_blocks_direct(mutated, g);
        if (r.ok) {
            std::cerr << "SELF-TEST FAILURE: accepted invalid block case: " << name << "\n";
            return false;
        }
        ++neg_rejected;
        return true;
    };

    // 1. Format & parsing corruptions (15 cases)
    if (!expect_reject_raw("empty", "")) return false;
    {
        std::string s = raw;
        s.pop_back();
        if (!expect_reject_raw("missing_trailing_lf", s)) return false;
    }
    {
        std::string s = raw;
        size_t p = s.find('\n');
        s.insert(p, "\r");
        if (!expect_reject_raw("crlf_line", s)) return false;
    }
    if (!expect_reject_raw("trailing_blank_line", raw + "\n")) return false;
    if (!expect_reject_raw("leading_space", " " + raw)) return false;
    {
        std::string s = raw;
        size_t p = s.find('\n');
        s.insert(p, " ");
        if (!expect_reject_raw("trailing_space", s)) return false;
    }
    {
        std::string s = raw;
        size_t p = s.find(' ');
        s.insert(p, " ");
        if (!expect_reject_raw("double_space", s)) return false;
    }
    {
        std::string s = raw;
        size_t p = s.find(' ');
        s.replace(p, 1, "\t");
        if (!expect_reject_raw("tab_separator", s)) return false;
    }
    {
        std::string s = raw;
        s.insert(0, "0"); // leading zero on first token (0 -> 00)
        if (!expect_reject_raw("leading_zero", s)) return false;
    }
    {
        std::string s = raw;
        s[0] = 'x';
        if (!expect_reject_raw("non_digit", s)) return false;
    }
    {
        // Truncate one number from first line (arity 4)
        size_t nl = raw.find('\n');
        size_t last_sp = raw.rfind(' ', nl);
        std::string s = raw.substr(0, last_sp) + raw.substr(nl);
        if (!expect_reject_raw("arity_4", s)) return false;
    }
    {
        // Add a 6th token to first line (arity 6)
        size_t nl = raw.find('\n');
        std::string s = raw.substr(0, nl) + " 209" + raw.substr(nl);
        if (!expect_reject_raw("arity_6", s)) return false;
    }
    {
        // Out of range point v on first line
        size_t nl = raw.find('\n');
        size_t last_sp = raw.rfind(' ', nl);
        std::string s = raw.substr(0, last_sp + 1) + std::to_string(v) + raw.substr(nl);
        if (!expect_reject_raw("point_out_of_range", s)) return false;
    }
    {
        // Unsorted block (swap first two numbers of first line)
        Block b = good_blocks[0];
        std::ostringstream oss;
        oss << b[1] << ' ' << b[0] << ' ' << b[2] << ' ' << b[3] << ' ' << b[4];
        size_t nl = raw.find('\n');
        std::string s = oss.str() + raw.substr(nl);
        if (!expect_reject_raw("unsorted_within_block", s)) return false;
    }
    {
        // Unsorted lines (swap line 0 and line 1)
        size_t nl1 = raw.find('\n');
        size_t nl2 = raw.find('\n', nl1 + 1);
        std::string s = raw.substr(nl1 + 1, nl2 - nl1) + raw.substr(0, nl1 + 1) + raw.substr(nl2 + 1);
        if (!expect_reject_raw("unsorted_lines", s)) return false;
    }

    // 2. Count / completeness / duplicate corruptions (5 cases)
    {
        auto b = good_blocks;
        b.pop_back();
        if (!expect_reject_blocks("missing_last_block", b)) return false;
    }
    {
        auto b = good_blocks;
        b.erase(b.begin());
        if (!expect_reject_blocks("missing_first_block", b)) return false;
    }
    {
        auto b = good_blocks;
        b.push_back(good_blocks[0]);
        if (!expect_reject_blocks("extra_duplicate_block", b)) return false;
    }
    {
        auto b = good_blocks;
        b[100] = b[0];
        if (!expect_reject_blocks("count_preserving_duplicate_replace", b)) return false;
    }
    {
        // Replace one point by a teammate already in another block (same block count)
        auto b = good_blocks;
        int p = b[0][0];
        b[0][0] = (p + U) % v;
        std::sort(b[0].begin(), b[0].end());
        if (!expect_reject_blocks("single_point_shift_same_team", b)) return false;
    }

    // 3. Degree-preserving & block-count-preserving trades!
    // (a) 15 team-preserving & degree-preserving trades: swap x in B_i and y in B_j with x%15 == y%15, x != y.
    //     Every block still has 5 distinct teams, every point STILL has degree 49, block count is STILL 2058,
    //     zero teammate pairs occur, yet cross-pair multiplicity breaks.
    int team_pres_trades = 0;
    for (size_t i = 0; i < good_blocks.size() && team_pres_trades < 15; ++i) {
        int x = good_blocks[i][0];
        int tx = x % U;
        for (size_t j = i + 1; j < good_blocks.size(); ++j) {
            int pos_y = -1;
            for (int t = 0; t < K; ++t) {
                if ((good_blocks[j][t] % U) == tx && good_blocks[j][t] != x) {
                    pos_y = t;
                    break;
                }
            }
            if (pos_y < 0) continue;
            auto b = good_blocks;
            std::swap(b[i][0], b[j][pos_y]);
            std::sort(b[i].begin(), b[i].end());
            std::sort(b[j].begin(), b[j].end());
            if (b[i] == good_blocks[i] || b[i] == b[j]) continue;
            if (!expect_reject_blocks("team_and_degree_preserving_trade_" + std::to_string(team_pres_trades), b)) return false;
            ++team_pres_trades;
            break;
        }
    }
    if (team_pres_trades < 15) {
        std::cerr << "SELF-TEST FAILURE: could not construct 15 team-preserving trades\n";
        return false;
    }

    // (b) 15 teammate-creating & degree-preserving trades: swap x in B_i and y in B_j where x%15 != y%15
    //     and y's team already appears in B_i (or x's team appears in B_j), keeping all degrees == 49 and count == 2058.
    int teammate_trades = 0;
    for (size_t i = 0; i < good_blocks.size() && teammate_trades < 15; ++i) {
        int ti0 = good_blocks[i][0] % U;
        int ti1 = good_blocks[i][1] % U;
        for (size_t j = i + 1; j < good_blocks.size(); ++j) {
            int pos_y = -1;
            for (int t = 0; t < K; ++t) {
                int p = good_blocks[j][t];
                if ((p % U) == ti1 && p != good_blocks[i][1]) {
                    // Check p is not already in B_i and B_i[0] is not already in B_j
                    bool dup = false;
                    for (int s = 0; s < K; ++s) {
                        if (good_blocks[i][s] == p || good_blocks[j][s] == good_blocks[i][0]) dup = true;
                    }
                    if (!dup) {
                        pos_y = t;
                        break;
                    }
                }
            }
            if (pos_y < 0) continue;
            auto b = good_blocks;
            std::swap(b[i][0], b[j][pos_y]); // puts two members of team ti1 in B_i
            std::sort(b[i].begin(), b[i].end());
            std::sort(b[j].begin(), b[j].end());
            (void)ti0;
            if (!expect_reject_blocks("teammate_degree_preserving_trade_" + std::to_string(teammate_trades), b)) return false;
            ++teammate_trades;
            break;
        }
    }
    if (teammate_trades < 15) {
        std::cerr << "SELF-TEST FAILURE: could not construct 15 teammate trades\n";
        return false;
    }

    // 4. Positive invariance tests: 5 random group-preserving relabellings MUST PASS strict raw check
    std::mt19937 rng(20261219u);
    for (int trial = 0; trial < 5; ++trial) {
        std::array<int, U> team_perm{};
        std::iota(team_perm.begin(), team_perm.end(), 0);
        std::shuffle(team_perm.begin(), team_perm.end(), rng);
        std::vector<int> point_map(v, 0);
        for (int t = 0; t < U; ++t) {
            std::vector<int> members(g);
            std::iota(members.begin(), members.end(), 0);
            std::shuffle(members.begin(), members.end(), rng);
            for (int r = 0; r < g; ++r) {
                point_map[t + U * r] = team_perm[t] + U * members[r];
            }
        }
        std::vector<Block> relabeled = good_blocks;
        for (auto& blk : relabeled) {
            for (int& p : blk) p = point_map[p];
        }
        std::string canonical = serialize_canonical(relabeled);
        auto r = verify_raw_bytes(canonical, g);
        if (!r.ok) {
            std::cerr << "SELF-TEST FAILURE: rejected valid relabelling #" << trial << ": " << r.error << "\n";
            return false;
        }
        ++pos_accepted;
    }

    std::cout << "SELF-TESTS PASSED: rejected=" << neg_rejected
              << " (15 format, 5 count/dup, " << team_pres_trades
              << " team+deg-preserving trades, " << teammate_trades
              << " teammate+deg-preserving trades), accepted_relabellings=" << pos_accepted << "\n";
    return true;
}

} // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: " << argv[0] << " <blocks_file> [g=14] [--self-test]\n";
        return 2;
    }
    std::string path = argv[1];
    int g = 14;
    bool self_test = false;
    for (int i = 2; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--self-test") {
            self_test = true;
        } else {
            g = std::stoi(arg);
        }
    }

    std::ifstream ifs(path, std::ios::binary);
    if (!ifs) {
        std::cerr << "ERROR: cannot open " << path << "\n";
        return 2;
    }
    std::string raw((std::istreambuf_iterator<char>(ifs)), std::istreambuf_iterator<char>());
    std::string digest = sha256_hex(raw);

    std::vector<Block> blocks;
    std::string perr;
    if (!parse_strict_bytes(raw, U * g, blocks, perr)) {
        std::cerr << "FAIL (format): " << perr << "\n";
        return 1;
    }
    CheckResult res = verify_blocks_direct(blocks, g);
    if (!res.ok) {
        std::cerr << "FAIL (design): " << res.error << "\n";
        return 1;
    }

    std::cout << "PASS: 5-GDD of type " << g << "^15\n";
    std::cout << "  file: " << path << "\n";
    std::cout << "  bytes: " << raw.size() << "\n";
    std::cout << "  sha256: " << digest << "\n";
    std::cout << "  points: " << res.v << " (15 teams of " << g << " by mod 15)\n";
    std::cout << "  blocks: " << res.blocks << " (expected " << res.expected_blocks << ")\n";
    std::cout << "  degree: " << res.expected_degree << " at every point\n";
    std::cout << "  pairs: " << res.total_pairs << " total = " << res.cross_pairs_once
              << " cross-team (each 1x) + " << res.same_pairs_zero << " within-team (each 0x)\n";

    if (self_test) {
        if (!run_self_tests(raw, blocks, g)) return 1;
    }
    return 0;
}
