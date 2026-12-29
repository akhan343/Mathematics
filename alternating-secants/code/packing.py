"""Shared encodings for Lean kernel certificates."""
def encode_table(A):
    def tree(l,r):
        if r==l+1:return hex(A[l])
        m=(l+r)//2
        return f'(if i < {m} then\n    {tree(l,m)} else\n    {tree(m,r)})'
    return 'fun i =>\n    '+tree(0,len(A))

def pack(A,width):
    return [sum(x<<(k*width) for k,x in enumerate(row)) for row in A]

def split(size,block,offset=0):
    if size<=block: return "  decide +kernel\n"
    a=size//2
    return f"  apply split_test _ {a} {size-a}\n"+split(a,block)+split(size-a,block)

