/* node counts for two simple search orders that are easy to prove correct in Lean */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
static int n, L; static long long nodes; static int found;
static u128 mask(int k, int p){ return ((u128)1<<p)|((u128)1<<(p+k))|((u128)1<<(p+2*k))|((u128)1<<(p+3*k)); }
/* A: numbers n, n-1, ..., 1 in turn; any free start */
static void goA(int k, u128 occ){ nodes++; if (k == 0) { found = 1; return; }
  for (int p = 0; p + 3*k < L; p++) { u128 m = mask(k,p); if (!(m & occ)) goA(k-1, occ|m); } }
/* B: fill the lowest free position with the first copy of some unused number */
static void goB(u128 occ, unsigned used, int left){ nodes++; if (left == 0) { found = 1; return; }
  int f = 0; while ((occ >> f) & 1) f++;
  for (int k = n; k >= 1; k--) if (!((used>>k)&1) && f + 3*k < L) { u128 m = mask(k,f); if (!(m & occ)) goB(occ|m, used|(1u<<k), left-1); } }
/* C: like B, plus: stop if some unused number can no longer start at or after f */
static void goC(u128 occ, unsigned used, int left){ nodes++; if (left == 0) { found = 1; return; }
  int f = 0; while ((occ >> f) & 1) f++;
  for (int k = n; k >= 1; k--) if (!((used>>k)&1)) { if (f + 3*k >= L) return; break; }
  for (int k = n; k >= 1; k--) if (!((used>>k)&1) && f + 3*k < L) { u128 m = mask(k,f); if (!(m & occ)) goC(occ|m, used|(1u<<k), left-1); } }
int main(int argc, char **argv){ char w = argv[1][0]; n = atoi(argv[2]); L = 4*n; nodes = 0; found = 0;
  if (w=='A') goA(n, 0); else if (w=='B') goB(0,0,n); else goC(0,0,n);
  printf("%c n=%d nodes=%lld found=%d\n", w, n, nodes, found); return 0; }
