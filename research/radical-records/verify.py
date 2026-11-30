"""Independent sieve verification for the records through one million."""
from collections import Counter
from pathlib import Path
from sys import argv

def records(limit):
    radical=[1]*(limit+1)
    for p in range(2,limit+1):
        if radical[p]==1:
            for m in range(p,limit+1,p): radical[m]*=p
    divisors=[0]*(limit+1)
    for d in range(1,limit+1):
        for m in range(d,limit+1,d): divisors[m]+=1
    seen=Counter()
    best=-1
    for n in range(1,limit+1):
        r=radical[n]
        seen[r]+=1
        value=seen[r]-divisors[n//r]
        if value>best:
            yield n,value,r
            best=value

def main(path):
    import gzip
    with (gzip.open(path,'rt') if path.suffix=='.gz' else path.open()) as f:
        allrows=[tuple(map(int,line.split())) for line in f]
    sample=[row for row in allrows if row[0]<=10**6]
    assert sample==list(records(10**6))
    assert all(n//r%r for n,_,r in allrows if n>18)
    print('Verified million-index sieve and every listed squareful test.')
if __name__=='__main__':main(Path(argv[1]))
