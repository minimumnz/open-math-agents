# Record values of A355432

The paper proves the maximal order and two limits for the prime support along records. The Lean reduction verifies the smooth-nondivisor identity, all record restrictions except exclusion of squareful records, and the implication from the remaining descent cases to the registered conjecture.

The census file contains the record argument, height and radical, separated by spaces. Compile census.cpp with GNU C++17 and pass the upper cutoff as a power of two. The command below reproduced the archived table. An independent Python verifier checks the initial million arguments by an integer sieve and tests the remaining conjectural condition on all 78,829 listed records.

```sh
g++ -O3 -std=c++17 census.cpp -o census
./census 80 > records.txt
python verify.py records.txt.gz
```
