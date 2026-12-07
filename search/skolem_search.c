/* Exact-cover search (dancing links) for sequences where each number k = 1..n appears S times
   with gap g = k + OFF between copies (OFF=0: Skolem type, OFF=1: Langford type).
   usage: sq S OFF n mode prune [plo phi]
     mode 0 = count all solutions (largest number limited to the first half: mirror images cut)
     mode 1 = stop at first solution
     prune 1 = use the residue-class counting rule mod 4 (only for S=4)
     plo..phi = start positions tried for the largest number (to split work over processes) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define MAXN 4000000
static int S, OFF, n, L, mode, prune;
static int *Lf, *Rt, *Up, *Dn, *Col, *Len, *OptK, *OptP, *RowStart;
static int nitems;
static long long nsol = 0, nodes = 0;
static int placedAt[64];
static int F[4], Uodd, U2, U0;   /* free places per class mod 4; unplaced numbers by gap type */
static int found = 0;

#define W (S + 1)                      /* nodes per option; node x belongs to option starting at RowStart[x] */
static void cover(int c){ Lf[Rt[c]] = Lf[c]; Rt[Lf[c]] = Rt[c];
  for (int i = Dn[c]; i != c; i = Dn[i]) { int rs = RowStart[i];
    for (int j = rs; j < rs + W; j++) if (j != i) { Dn[Up[j]] = Dn[j]; Up[Dn[j]] = Up[j]; Len[Col[j]]--; } } }
static void uncover(int c){
  for (int i = Up[c]; i != c; i = Up[i]) { int rs = RowStart[i];
    for (int j = rs + W - 1; j >= rs; j--) if (j != i) { Len[Col[j]]++; Dn[Up[j]] = j; Up[Dn[j]] = j; } }
  Lf[Rt[c]] = c; Rt[Lf[c]] = c; }

static int feasible(void){
  int G[4]; for (int r = 0; r < 4; r++) { G[r] = F[r] - Uodd; if (G[r] < 0) return 0; }
  for (int a = 0; a <= U2; a++) { int b = U2 - a;
    int x0 = G[0] - 2*a, x2 = G[2] - 2*a, x1 = G[1] - 2*b, x3 = G[3] - 2*b;
    if (x0 < 0 || x2 < 0 || x1 < 0 || x3 < 0) continue;
    if ((x0 & 3) || (x1 & 3) || (x2 & 3) || (x3 & 3)) continue;
    if (x0 + x1 + x2 + x3 == 4 * U0) return 1; }
  return 0; }

static void apply(int k, int p, int sign){
  int g = k + OFF;
  for (int j = 0; j < S; j++) F[(p + j*g) & 3] -= sign;
  if (g & 1) Uodd -= sign; else if (g & 2) U2 -= sign; else U0 -= sign; }

static void printsol(void){
  int *seq = calloc(L, sizeof(int));
  for (int k = 1; k <= n; k++) for (int j = 0; j < S; j++) seq[placedAt[k] + j*(k+OFF)] = k;
  printf("SOLUTION n=%d:", n); for (int i = 0; i < L; i++) printf(" %d", seq[i]); printf("\n"); fflush(stdout); free(seq); }

static void search(void){
  if (found) return;
  if (Rt[0] == 0) { nsol++; if (nsol <= 3 || mode == 1) printsol(); if (mode == 1) found = 1; return; }
  int c = Rt[0], best = Len[c];
  for (int j = Rt[c]; j != 0; j = Rt[j]) if (Len[j] < best) { best = Len[j]; c = j; if (best <= 1) break; }
  if (best == 0) return;
  nodes++;
  cover(c);
  for (int r = Dn[c]; r != c; r = Dn[r]) {
    int row = RowStart[r];
    int k = OptK[row], p = OptP[row];
    if (prune) { apply(k, p, 1); if (!feasible()) { apply(k, p, -1); continue; } }
    placedAt[k] = p;
    for (int j = row; j < row + W; j++) if (j != r) cover(Col[j]);
    search();
    for (int j = row + W - 1; j >= row; j--) if (j != r) uncover(Col[j]);
    if (prune) apply(k, p, -1);
    if (found) break;
  }
  uncover(c);
}

int main(int argc, char **argv){
  S = atoi(argv[1]); OFF = atoi(argv[2]); n = atoi(argv[3]); mode = atoi(argv[4]); prune = atoi(argv[5]);
  L = S * n; nitems = n + L;
  int maxp = L - 1 - (S-1)*(n+OFF);            /* last start for the largest number */
  int plo = 0, phi = maxp / 2;                  /* first half only: mirror symmetry */
  if (argc > 7) { plo = atoi(argv[6]); phi = atoi(argv[7]); }
  Lf = malloc(sizeof(int)*MAXN); Rt = malloc(sizeof(int)*MAXN); Up = malloc(sizeof(int)*MAXN); Dn = malloc(sizeof(int)*MAXN);
  Col = malloc(sizeof(int)*MAXN); Len = calloc(nitems + 2, sizeof(int)); OptK = calloc(MAXN, sizeof(int)); OptP = calloc(MAXN, sizeof(int)); RowStart = calloc(MAXN, sizeof(int));
  clock_t t0 = clock();
  for (int p0 = plo; p0 <= phi; p0++) {
    /* build the matrix: items 1..n numbers, n+1..n+L positions */
    for (int i = 0; i <= nitems; i++) { Lf[i] = i - 1; Rt[i] = i + 1; Up[i] = Dn[i] = i; Len[i] = 0; Col[i] = 0; }
    Lf[0] = nitems; Rt[nitems] = 0;
    int nd = nitems + 1;
    for (int k = 1; k <= n; k++) { int g = k + OFF;
      for (int p = 0; p + (S-1)*g < L; p++) {
        if (k == n && p != p0) continue;
        int first = nd;
        int its[16]; its[0] = k; for (int j = 0; j < S; j++) its[j+1] = n + 1 + p + j*g;
        for (int j = 0; j <= S; j++) { int c = its[j]; Col[nd] = c; RowStart[nd] = first; Up[nd] = Up[c]; Dn[nd] = c; Dn[Up[c]] = nd; Up[c] = nd; Len[c]++; nd++; }
        OptK[first] = k; OptP[first] = p;
        if (nd > MAXN - 20) { fprintf(stderr, "too big\n"); return 1; }
      } }
    for (int r = 0; r < 4; r++) F[r] = 0;
    for (int i = 0; i < L; i++) F[i & 3]++;
    Uodd = U2 = U0 = 0;
    for (int k = 1; k <= n; k++) { int g = k + OFF; if (g & 1) Uodd++; else if (g & 2) U2++; else U0++; }
    long long before = nsol, nb = nodes;
    search();
    printf("  largest at %d: %lld solutions, %lld nodes, %.1fs total\n", p0, nsol - before, nodes - nb, (double)(clock()-t0)/CLOCKS_PER_SEC); fflush(stdout);
    if (found) break;
  }
  printf("RESULT S=%d OFF=%d n=%d starts %d..%d: %lld solutions, %lld nodes, %.1fs\n", S, OFF, n, plo, phi, nsol, nodes, (double)(clock()-t0)/CLOCKS_PER_SEC);
  return 0; }
