/* Discovery search. Input A contains the jet generators as ROWS, with all
   entries already in 0..250. Each pivot row is reduced before adding it to
   the others. An unreduced entry never exceeds 250 + rows*250^2. */
#include <stdint.h>
#include <stdlib.h>
#define P 251u

static uint32_t inv(uint32_t x) {
  uint32_t r=1;
  for (uint32_t k=P-2;k;k>>=1,x=x*x%P) if(k&1u) r=r*x%P;
  return r;
}

int find_minor(uint32_t *a, int rows, int cols, int32_t *pivots) {
  if(rows>60000 || cols<rows || cols>60000 || rows<=0) return -1;
  for(int i=0;i<rows;++i) {
    uint32_t *pivot=a+((size_t)i)*cols;
    int p=i;
    while(p<cols && pivot[p]%P==0) ++p;
    if(p==cols) return i;
    pivots[i]=p;
    uint32_t c=inv(pivot[p]%P);
    const int begin=i+1;
    pivot[p]=pivot[i];
    for(int k=begin;k<cols;++k) pivot[k]=(pivot[k]%P)*c%P;
    for(int j=i+1;j<rows;++j) {
      uint32_t *restrict v=a+((size_t)j)*cols;
      uint32_t f=v[p]%P;
      v[p]=v[i];
      if(f==0) continue;
      f=P-f;
      for(int k=begin;k<cols;++k) v[k]+=f*pivot[k];
    }
  }
  return rows;
}
