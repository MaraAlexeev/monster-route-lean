/* Optional companion to check_asymmetric19.py. Read its verified edge list
   on stdin, with one flag for each of the 47 sign choices (0 or 1..46).
   Test scalar moment sequences over F_19 by Berlekamp--Massey. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>

enum { N = 4189, M = 2*N, P = 19, COPIES = 47 };
static int a[M], b[M], c[M], flip[M], weight[M];
static int x[N], v[N], out[N], seq[M], lags[M+1], prev[M+1], tmp[M+1];
static uint32_t seed = 20261213;
static int draw(void) {
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed % P;
}

static int inverse(int a0) {
    for (int j = 1; j < P; ++j) if (j*a0 % P == 1) return j;
    abort();
}

static int cyclic(int copy) {
    for (int j = 0; j < N; ++j) {
        x[j] = draw();
        v[j] = draw();
    }
    for (int i = 0; i < M; ++i)
        weight[i] = (copy && flip[i] == copy) ? P-5 : 5;
    for (int k = 0; k < M; ++k) {
        seq[k] = v[0];
        memset(out, 0, sizeof out);
        for (int i = 0; i < M; ++i) {
            int r = a[i], s = b[i], t = c[i], w = weight[i];
            out[r] += w*(x[s]*v[t] + x[t]*v[s]);
            out[s] += w*(x[t]*v[r] + x[r]*v[t]);
            out[t] += w*(x[r]*v[s] + x[s]*v[r]);
        }
        for (int j = 0; j < N; ++j) v[j] = out[j] % P;
    }
    memset(lags, 0, sizeof lags);
    memset(prev, 0, sizeof prev);
    lags[0] = prev[0] = 1;
    int L = 0, offset = 1, last = 1;
    for (int i = 0; i < M; ++i) {
        int d = seq[i];
        for (int j = 1; j <= L; ++j) d += lags[j]*seq[i-j];
        d %= P;
        if (!d) {
            ++offset;
            continue;
        }
        int scale = (P-d)*inverse(last) % P;
        if (2*L <= i) memcpy(tmp, lags, sizeof lags);
        for (int j = offset; j <= M; ++j)
            lags[j] = (lags[j] + scale*prev[j-offset]) % P;
        if (2*L <= i) {
            L = i+1-L;
            memcpy(prev, tmp, sizeof tmp);
            offset = 1;
            last = d;
        } else ++offset;
    }
    if (L != N || lags[N] == 0) return 0;
    /* Additional independent certificate: the recurrence and its numerator
       are coprime. Check the recurrence on the entire second half. */
    for (int i = N; i < M; ++i) {
        int d = 0;
        for (int j = 0; j <= N; ++j) d += lags[j]*seq[i-j];
        if (d % P) abort();
    }
    for (int i = 0; i < N; ++i) {
        int d = 0;
        for (int j = 0; j <= i; ++j) d += lags[j]*seq[i-j];
        prev[i] = d % P;
    }
    int r = N, s = N-1;
    int *u = lags, *w = prev;
    while (1) {
        while (s >= 0 && !w[s]) --s;
        if (s < 0) break;
        int inv = inverse(w[s]);
        for (int j = r; j >= s; --j) {
            int z = (P-u[j])*inv % P;
            if (z) for (int k = 0; k <= s; ++k)
                u[j-s+k] = (u[j-s+k] + z*w[k]) % P;
        }
        int *swap = u; u = w; w = swap;
        r = s; --s;
    }
    return r == 0;
}

int main(void) {
    for (int i = 0; i < M; ++i) {
        if (scanf("%d%d%d%d", a+i, b+i, c+i, flip+i) != 4 ||
            a[i]<0 || a[i]>=N || b[i]<0 || b[i]>=N || c[i]<0 || c[i]>=N ||
            flip[i]<0 || flip[i]>=COPIES) return 2;
    }
    int tries = 0;
    for (int k = 0; k < COPIES; ++k) {
        int j = 0;
        do {
            if (++j > 64) return 1;
            ++tries;
        } while (!cyclic(k));
        printf("Copy %d verified after %d trial(s).\n", k, j);
        fflush(stdout);
    }
    printf("Verified %d invertible cyclic slices in %d trials.\n", COPIES, tries);
    return 0;
}
