"""Exact certificates for the exceptional-set exponent and maximal certified gap."""
word='1111000'
assert all(word[:i]!=word[-i:] for i in range(1,len(word)))
d=[2**i for i in range(7)]
for i in range(7,513):
    d.append(2*d[-1]-d[i-7])
assert d[512]**256 < 2**(253*512)
rows=[]
for t in range(8):
    products=[1]
    for i in range(1,64):
        products.append(products[-1]*((64*t+i)//(i&-i))%16)
    rows.append([[j for j,y in enumerate(products) if y*x%16==15] for x in range(1,16,2)])
assert all(good for row in rows for good in row)
assert max(b-a for row in rows for good in row for a,b in zip(good,good[1:]))==56
assert max(64-a[-1]+b[0] for i,row in enumerate(rows) for a in row for b in rows[(i+1)%8])==67
assert max(good[0] for row in rows for good in row)==43
print("Exponent 255/256, 64 aligned cases, and 67 consecutive indices verified.")
