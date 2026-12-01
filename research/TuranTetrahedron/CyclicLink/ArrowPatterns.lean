import FavoriteArrows
import CyclicLinkBound

namespace CyclicLinkBound.Arrows
variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- The incoming nonfavorite targets of a colour form a subsingleton. -/
theorem alternative_unique {F : V → Option V} {c : V → Fin 3} {top : Fin 3 → V}
    (fitsColor : ∀ v w, F v = some w → c w = c v + 1)
    (blocked : ∀ v, F v ≠ some (top (c v + 1)) →
      ∃ z, F (top (c v + 1)) = some z ∧ F z = some v)
    {u v a b : V} (ua : F u = some a) (vb : F v = some b)
    (same : c a = c b) (ha : a ≠ top (c a)) (hb : b ≠ top (c b)) : a = b := by
  have ca := fitsColor _ _ ua
  have cb := fitsColor _ _ vb
  have eq : u = v := unique_exception (fav := fun t => top (c t + 1)) blocked
    (by rw [← ca, ← cb, same])
    (by simpa [ua, ← ca] using ha) (by simpa [vb, ← cb] using hb)
  subst v
  exact Option.some.inj (ua.symm.trans vb)

/-- For each colour, choose its one alternative if it actually receives an arrow. -/
noncomputable def alt (F : V → Option V) (c : V → Fin 3) (top : Fin 3 → V)
    (i : Fin 3) : Option V := by
  classical
  exact if h : ∃ a, c a = i ∧ a ≠ top i ∧ ∃ u, F u = some a then some h.choose else none

omit [DecidableEq V] in
theorem alt_spec {F : V → Option V} {c : V → Fin 3} {top : Fin 3 → V}
    {i a} (h : alt F c top i = some a) : c a = i ∧ a ≠ top i ∧ ∃ u, F u = some a := by
  classical
  unfold alt at h
  split at h
  next pos => cases Option.some.inj h; exact pos.choose_spec
  next => contradiction

omit [DecidableEq V] in
theorem hits_alt {F : V → Option V} {c : V → Fin 3} {top : Fin 3 → V}
    (fitsColor : ∀ v w, F v = some w → c w = c v + 1)
    (blocked : ∀ v, F v ≠ some (top (c v + 1)) →
      ∃ z, F (top (c v + 1)) = some z ∧ F z = some v)
    {a u : V} (hu : F u = some a) (ha : a ≠ top (c a)) :
    alt F c top (c a) = some a := by
  classical
  have pos : ∃ b, c b = c a ∧ b ≠ top (c a) ∧ ∃ v, F v = some b := ⟨a,rfl,ha,u,hu⟩
  obtain ⟨col,ne,v,hv⟩ := pos.choose_spec
  have eq := alternative_unique fitsColor blocked hv hu col (by rwa [col]) ha
  simp [alt, pos, eq]

/-- Every group outside the favorite and alternative has no incoming arrows
and points to the favorite. Its internal contribution can thus be bounded
by treating its vertices as separate singletons. -/
theorem outside_groups {F : V → Option V} {c : V → Fin 3} {top : Fin 3 → V}
    (fitsColor : ∀ v w, F v = some w → c w = c v + 1)
    (blocked : ∀ v, F v ≠ some (top (c v + 1)) →
      ∃ z, F (top (c v + 1)) = some z ∧ F z = some v)
    {a : V} (notTop : a ≠ top (c a)) (notAlt : alt F c top (c a) ≠ some a) :
    (∀ u, F u ≠ some a) ∧ F a = some (top (c a + 1)) := by
  have noIn (u : V) (hu : F u = some a) : False := notAlt (hits_alt fitsColor blocked hu notTop)
  refine ⟨noIn, ?_⟩
  by_contra no
  obtain ⟨z,_,hz⟩ := blocked a no
  exact noIn z hz

def rep (top : Fin 3 → V) (alt : Fin 3 → Option V) (i : Fin 3) : Bool → Option V
  | false => some (top i)
  | true => alt i

def code (F : V → Option V) (top : Fin 3 → V) (alt : Fin 3 → Option V)
    (i : Fin 3) (s : Bool) : Option Bool :=
  match rep top alt i s with
  | none => some false
  | some v => (F v).map (fun u => decide (u ≠ top (i + 1)))

private theorem action_exists (g : Bool → Option Bool)
    (h : g false = some false ∨ g true = some false) :
    ∃ p : Fin 5, ∀ s, action p s = g s := by
  revert g
  decide +kernel

/-- The compressed action of every optimized cyclic assignment is dominated
by one of the four tabulated patterns, up to cyclic rotation. -/
theorem compressed_patterns {F : V → Option V} {c : V → Fin 3} {top : Fin 3 → V}
    (colors : ∀ i, c (top i) = i)
    (fitsColor : ∀ v w, F v = some w → c w = c v + 1)
    (blocked : ∀ v, F v ≠ some (top (c v + 1)) →
      ∃ z, F (top (c v + 1)) = some z ∧ F z = some v)
    (safe : noCycle F) :
    ∃ a b d : Fin 5,
      (∀ i s, action (![a,b,d] i) s = code F top (alt F c top) i s) ∧
      noTriangle (a,b,d) = true ∧
      (patterns.any fun p => dominates p (a,b,d) || dominates (rotate p) (a,b,d) ||
        dominates (rotate (rotate p)) (a,b,d)) = true := by
  classical
  let A := alt F c top
  let R := rep top A
  let D := code F top A
  have color {i s v} (h : R i s = some v) : c v = i := by
    cases s
    · exact Option.some.inj h ▸ colors i
    · exact (alt_spec h).1
  have sameCode {i s v} (h : R i s = some v) :
      D i s = (F v).map (fun u => decide (u ≠ top (i+1))) := by
    simp [D,code,show rep top A i s = some v from h]
  have dummy {i s} (h : R i s = none) : D i s = some false := by
    simp [D,code,show rep top A i s = none from h]
  have favored_real {i s v} (h : R i s = some v) :
      D i s ≠ some false → F v ≠ some (top (c v + 1)) := by
    intro bad good
    apply bad
    rw [color h] at good
    simp [sameCode h,good]
  have localAction (i : Fin 3) : ∃ p : Fin 5, ∀ s, action p s = D i s := by
    apply action_exists
    by_contra! bad
    cases ha : A i with
    | none => exact bad.2 (dummy (s := true) ha)
    | some v =>
      have h0 : R i false = some (top i) := rfl
      have h1 : R i true = some v := ha
      have eq := unique_exception (fav := fun t => top (c t + 1)) blocked
        (by rw [colors i,color h1]) (favored_real h0 bad.1) (favored_real h1 bad.2)
      exact (alt_spec ha).2.1 eq.symm
  choose p hp using localAction
  have step {i s t} (h : D i s = some t) :
      ∃ w, R (i+1) t = some w ∧ ∀ v, R i s = some v → F v = some w := by
    cases hs : R i s with
    | none =>
      have ht := Option.some.inj ((dummy hs).symm.trans h)
      subst t
      exact ⟨top _,rfl,by simp⟩
    | some v =>
      rw [sameCode hs] at h
      obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp h
      have cw : c w = i+1 := (fitsColor v w hw).trans (by rw [color hs])
      refine ⟨w,?_,by simpa [hs] using hw⟩
      by_cases eq : w = top (i+1)
      · simp [eq, R, rep]
      · have h := hits_alt fitsColor blocked hw (by simpa [cw] using eq)
        rw [cw] at h
        simpa [eq,R,rep,A] using h
  have acyclic : noTriangle (p 0,p 1,p 2) = true := by
    unfold noTriangle
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne]
    have loop (s : Bool) :
        ((action (p 0) s).bind (action (p 1)) |>.bind (action (p 2))) ≠ some s := by
      simp_rw [funext (hp _)]
      intro h
      obtain ⟨b,hb,hd⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨a,ha,hab⟩ := Option.bind_eq_some_iff.mp hb
      obtain ⟨x,hx,fx⟩ := step ha
      obtain ⟨y,hy,fy⟩ := step hab
      obtain ⟨z,hz,fz⟩ := step hd
      exact safe z x y (fx z hz) (fy x hx) (fz y hy)
    exact ⟨loop false,loop true⟩
  refine ⟨p 0,p 1,p 2,?_,acyclic,four_cases _ _ _ acyclic⟩
  intro i s
  fin_cases i <;> apply hp

#print axioms outside_groups
#print axioms compressed_patterns
end CyclicLinkBound.Arrows
