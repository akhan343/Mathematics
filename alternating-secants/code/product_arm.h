// Optional integer tile product for the independent F_251 verifier.
// Include inside the anonymous namespace in verify.cpp, after arm_neon.h.
// A tile of eight rows (or columns) stores, consecutively for each h,
// four bytes from positions 4h..4h+3 for each of the eight vectors.
// The 32-bit output lanes are exact by the bound in verify.cpp.
void dot_product(int r, int c, int k, const Cell* a, const Cell* b, int ldb,
                 Cell* result, int stride, bool add) {
    check(k == width && k % 4 == 0, "only full panels have trailing products");
    using byte = std::uint8_t;
    constexpr int tile = 8, block = tile * width;
    const int nr = (r + tile - 1) / tile, nc = (c + tile - 1) / tile;
    vector<byte> rows(size_t(nr)*block), cols(size_t(nc)*block);
    for (int i = 0; i < r; ++i) {
        const auto* row = a + size_t(i)*k;
        byte* dst = rows.data() + size_t(i / tile)*block + (i % tile)*4;
        for (int h = 0; h < k; h += 4)
            for (int u = 0; u < 4; ++u)
                dst[h*tile+u] = byte(row[h+u]);
    }
    for (int j = 0; j < nc; ++j) {
        byte* dst = cols.data() + size_t(j)*block;
        const int m = std::min(tile, c - tile*j);
        for (int h = 0; h < k; h += 4)
            for (int u = 0; u < 4; ++u) {
                const auto* row = b + size_t(h+u)*ldb + j*tile;
                for (int v = 0; v < m; ++v) dst[h*tile+4*v+u] = byte(row[v]);
            }
    }

    for (int group = 0; group < nc; group += 32)
        for (int i = 0; i < nr; ++i)
            for (int j = group; j < std::min(nc, group+32); ++j) {
                uint32x4_t sums[8][2] = {};
                const byte* x = rows.data() + size_t(i)*block;
                const byte* y = cols.data() + size_t(j)*block;
                for (int off = 0; off < block; off += 32) {
                    auto x0 = vld1q_u8(x+off), x1 = vld1q_u8(x+off+16);
                    auto y0 = vld1q_u8(y+off), y1 = vld1q_u8(y+off+16);
                    // vdotq_laneq_u32 adds four unsigned inner products
                    // with a common length-four row fragment.
#define TR31_DOT_ROW(i, v, lane) \
    sums[i][0] = vdotq_laneq_u32(sums[i][0], y0, v, lane); \
    sums[i][1] = vdotq_laneq_u32(sums[i][1], y1, v, lane)
                    TR31_DOT_ROW(0, x0, 0);
                    TR31_DOT_ROW(1, x0, 1);
                    TR31_DOT_ROW(2, x0, 2);
                    TR31_DOT_ROW(3, x0, 3);
                    TR31_DOT_ROW(4, x1, 0);
                    TR31_DOT_ROW(5, x1, 1);
                    TR31_DOT_ROW(6, x1, 2);
                    TR31_DOT_ROW(7, x1, 3);
#undef TR31_DOT_ROW
                }
                for (int v = 0; v < std::min(tile, r-i*tile); ++v) {
                    Cell* z = result + size_t(i*tile+v)*stride + j*tile;
                    if (j*tile + tile <= c) {
                        for (int w = 0; w < 2; ++w) {
                            auto accum = sums[v][w];
                            if (add) accum = vaddq_u32(accum,vld1q_u32(z+4*w));
                            vst1q_u32(z+4*w,accum);
                        }
                    } else {
                        u32 buf[8];
                        vst1q_u32(buf,sums[v][0]);
                        vst1q_u32(buf+4,sums[v][1]);
                        for (int w = 0; w < c - j*tile; ++w)
                            z[w] = (add ? z[w] : 0u) + buf[w];
                    }
                }
            }
}
