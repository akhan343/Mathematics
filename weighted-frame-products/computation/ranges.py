"""Fixed choice of archive ranges. Sparse ranges omit selected classical cases."""
from math import isqrt


def prime_power(n):
    if n < 2:
        return False
    for p in range(2, isqrt(n)+1):
        if n % p == 0:
            while n % p == 0:
                n //= p
            return n == 1
    return True


def dimensions(first, last, sparse=False):
    for d in range(first, last+1):
        if not sparse or (d % 2 and d != 4077 and
                          not prime_power(d) and not prime_power(2*d-1)):
            yield d
