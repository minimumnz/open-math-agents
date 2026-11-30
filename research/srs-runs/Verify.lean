import Sieve

-- An optional half-open interval and block size allow reproducible control runs.
def main (args : List String) : IO UInt32 := do
  let (lo, stop, width) ← match args with
    | [] => pure (1, 5591723860, 262144)
    | [l, h, w] =>
      match l.toNat?, h.toNat?, w.toNat? with
      | some lo, some stop, some width => pure (lo, stop, width)
      | _, _, _ => return 2
    | _ => return 2
  if lo >= stop || width == 0 then return 2
  let fuel := (stop-lo)/width+2
  let passed := OMA.SRSFast.passes lo stop width fuel
  IO.println s!"[{lo}, {stop}) width={width} fuel={fuel} passed={passed}"
  return if passed then 0 else 1
