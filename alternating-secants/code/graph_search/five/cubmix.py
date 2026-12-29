from math import comb
from fractions import Fraction as F
from collections import Counter
def A(t):return 1+9*t*(t+1)//2
def C(t):return t+1
def m(t):return 9*t+5
def D(n):return 3*n-8
def E(n):return 2*n-6
def P(n):return F(9*n*n-3*n+10,162)
def X0(k,t):return P(m(t)+k)-A(t)-C(t)
def X(k,t,e):return int(X0(k,t))+e
def R(k,t):return comb(m(t)+k,3)-comb(m(t),3)
def B(k,t,dx,dy):
 x=X(k,t,0)+dx;y=C(t)+dy
 n=m(t)+k
 T=F(R(k,t)-D(n)*x-E(n)*y,3*k)
 return x,y,T
def onetrace(k,t):
 opts=[]
 for dy in range(-k-1,2):
  for dx in range(-k,k+1):
   if dx>int(X0(k,t+1))-int(X0(k,t)):continue
   x,y,T=B(k,t,dx,dy)
   if T.denominator!=1 or T>A(t+1):continue
   h=3*(x-X0(k,t))+2*dy
   opts.append((dx,dy,int(T),round(float(h),2)))
 return opts
if __name__=='__main__':
 for k in range(2,11):
  print('k',k)
  for t in range(9):
   print(t,onetrace(k,t+27)[:3])
