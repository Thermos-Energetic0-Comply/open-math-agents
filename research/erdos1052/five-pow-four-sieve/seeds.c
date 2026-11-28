#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powmod(u64 b,u64 e,u64 m){u64 r=1;b%=m;while(e){if(e&1)r=mulmod(r,b,m);b=mulmod(b,b,m);e>>=1;}return r;}
/* print p = 4qk+1, k1<=k<=k2, with 2^(2q) = -1 mod p (primality checked later in Python) */
int main(int c,char**v){u64 q=atoll(v[1]),k1=atoll(v[2]),k2=atoll(v[3]);
 for(u64 k=k1;k<=k2;k++){u64 p=4*q*k+1; if(p%3==0||p%5==0||p%7==0) continue; if(powmod(2,2*q,p)==p-1) printf("%llu %llu\n",q,p);} return 0;}
