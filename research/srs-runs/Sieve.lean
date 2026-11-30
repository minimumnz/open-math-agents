import Init.Data.Nat.Sqrt

namespace OMA.SRSFast

def mark (a : Nat) : Nat → Nat → Array Bool → Array Bool
  | 0, _, xs => xs
  | count+1, i, xs => mark a count (i+a) (xs.setIfInBounds i true)

def row (lo hi a : Nat) (xs : Array Bool) : Array Bool :=
  let first := max a ((lo+a-1)/a)
  let last := min (2*a) (hi/a)
  mark a (last+1-first) (a*first-lo) xs

def rows (lo hi : Nat) : Nat → Nat → Array Bool → Array Bool
  | 0, _, xs => xs
  | count+1, a, xs => rows lo hi count (a+1) (row lo hi a xs)

def sieve (lo hi : Nat) : Array Bool :=
  let a := max 1 (lo/2).sqrt
  rows lo hi (hi.sqrt+1-a) a (Array.replicate (hi+1-lo) false)

-- Return the offset of a missing bit, or none if all positions are marked.
def gap (xs : Array Bool) (i : Nat) : Nat → Option Nat
  | 0 => none
  | d+1 => if xs[i+d]?.getD false then gap xs i d else some d

def scan (xs : Array Bool) (stopIdx : Nat) : Nat → Nat → Bool
  | 0, i => decide (i >= stopIdx)
  | fuel+1, i =>
    if i >= stopIdx then true else
      match gap xs i 13 with
      | none => false
      | some d => scan xs stopIdx fuel (i+d+1)

-- Check all starting positions in the half-open interval [lo, stop).
def blockPass (lo stop : Nat) : Bool :=
  scan (sieve lo (stop+11)) (stop-lo) (stop-lo) 0

def passes (lo stop w : Nat) : Nat → Bool
  | 0 => decide (stop≤lo)
  | fuel+1 => if stop≤lo then true else
      blockPass lo (min stop (lo+w)) && passes (min stop (lo+w)) stop w fuel

end OMA.SRSFast
