/*
 * Standalone integer checker library for W+ minors, independent of discovery.
 * Rows: lexicographic tensor coordinates, skipping omitted entries.
 * Columns: value, first derivatives, second contractions, cubic, ordinary jets.
 * All asserted bounds hold before every machine operation.
 */
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

enum { MOD = 251, MAX_DIM = 16, MAX_ORDER = 10000 };

/* Use an inverse table by brute force, then factor B using columns as
 * pivots within each tensor-coordinate row. Only the active suffix of
 * a row is used. A row can accumulate at most D terms of size 250^2
 * besides the original 0..250, hence stays below 625000251 < 2^32.
 */
static int det(uint32_t *B, int D) {
  uint32_t inv[MOD] = {0};
  for(int x=1;x<MOD;x++)
    for(int y=1;y<MOD;y++)
      if((x*y)%MOD == 1) inv[x]=y;
  uint32_t det=1;
  for(int i=0;i<D;i++) {
    uint32_t *row=B+(size_t)i*D;
    for(int j=0;j<i;j++) {
      uint32_t *v=B+(size_t)j*D;
      uint32_t c=row[j]%MOD;
      if(!c) continue;
      c=MOD-c;
      for(int k=j+1;k<D;k++) row[k]+=c*v[k];
    }
    int p=i;
    while(p<D && row[p]%MOD==0) p++;
    if (p==D) return 0;
    if (p!=i) {
      det=MOD-det;
      for(int h=0;h<D;h++) {
        uint32_t *z=B+(size_t)h*D;
        uint32_t tmp=z[p]; z[p]=z[i]; z[i]=tmp;
      }
    }
    uint32_t u=row[i]%MOD;
    det=det*u%MOD;
    uint32_t multiplier=inv[u];
    for(int k=i+1;k<D;k++) row[k]=(row[k]%MOD)*multiplier%MOD;
  }
  return (int)det;
}

/* x flattens the ordinary factor vectors, each beginning with 1.  omit
 * is a bit mask with one byte per ambient coordinate. Lengths are passed
 * by the independently validating driver. */
int check_jet(int d, int r, const int32_t *n, int nx, const uint8_t *x,
              int nm, const uint8_t *omit) {
  if(d<3 || d>MAX_DIM || r<2 || r>MAX_ORDER) return -1;
  int N=1, total=0, off[MAX_DIM];
  for(int j=0;j<d;j++) {
    if(n[j]<2 || n[j]>MAX_ORDER/N) return -2;
    off[j]=total; total+=n[j]; N*=n[j];
  }
  int D=r*(1+total-d);
  if(D>N || nm!=N || nx!=(r-2)*total) return -3;
  for(int j=0;j<nx;j++) if(x[j]>=MOD) return -4;
  for(int z=0;z<r-2;z++)
    for(int j=0;j<d;j++)
      if(x[z*total+off[j]]!=1) return -5;
  uint32_t *B=calloc((size_t)D*D,sizeof *B);
  if(!B) return -6;
  int selected=0;
  for(int addr=0;addr<N;addr++) {
    if(omit[addr]) continue;
    if(selected>=D) { free(B); return -7; }
    uint32_t *a=B+(size_t)(selected++)*D;
    int idx[MAX_DIM],weight=0,ones=0,h=addr;
    for(int j=d-1;j>=0;j--) {
      idx[j]=h%n[j]; h/=n[j];
      weight+=idx[j]!=0; ones+=idx[j]==1;
    }
    int col=0;
    a[col++]=(weight==0);
    for(int j=0;j<d;j++) for(int k=1;k<n[j];k++)
      a[col++]=(weight==1 && idx[j]==k);
    for(int j=0;j<d;j++) for(int k=1;k<n[j];k++)
      a[col++]=(weight==2 && idx[j]==k && ones-(idx[j]==1)==1);
    a[col++]=(ones==3 && weight==3);
    for(int z=0;z<r-2;z++) {
      const uint8_t *v=x+z*total;
      uint32_t value=1;
      for(int j=0;j<d;j++) value=value*v[off[j]+idx[j]]%MOD;
      a[col++]=value;
      for(int j=0;j<d;j++) {
        if(idx[j]!=0) {
          uint32_t deriv=1;
          for(int l=0;l<d;l++) if(l!=j) deriv=deriv*v[off[l]+idx[l]]%MOD;
          a[col+idx[j]-1]=deriv;
        }
        col+=n[j]-1;
      }
    }
    if(col!=D) { free(B); return -8; }
  }
  int result=selected==D ? det(B,D) : -9;
  free(B);
  return result;
}
