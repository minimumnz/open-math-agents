# Word-pair correlation matrices

The manuscript gives the proofs, explains the census, and describes the Lean reduction. The two independent C++17 programs use 64-bit word packing and support lengths 1 through 32. The enumerator uses the GNU 128-bit unsigned integer type. On the little-endian machine used for the census, each binary certificate record consists of two little-endian 64-bit words, with two bits per letter and the first letter in the lowest two bits.

Reproduce the length-12 census and independent closure audit with the following commands.

```sh
g++ -O3 -std=c++17 enumerate.cpp -o enumerate
g++ -O3 -std=c++17 verify.cpp -o verify
./enumerate 12 generated.bin
./verify 12 generated.bin
gzip -dc witnesses-12.bin.gz > supplied.bin
./verify 12 supplied.bin
```

Omitting the output filename still searches for a four-letter representative and checks its entire matrix for each orbit. The full results are in census.txt. The independent extension audit was also run at all lengths through 23.
