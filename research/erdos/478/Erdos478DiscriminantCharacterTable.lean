import Erdos478ModularRemainderCertificates
import Erdos478GapSplittingTest

/-! A modular certificate for the integral discriminant at a factorial gap. -/

namespace Erdos478.DiscriminantCharacters
open Polynomial FrobeniusCertificates SplittingDensity

noncomputable def gapDiscriminant (k : ℕ) : ℤ :=
  (-1)^(k*(k-1)/2)*(gapPoly k).resultant (gapPoly k).derivative k (k-1)

def normalized (p : ℕ) (v : List ℕ) := reduced (v.map (· % p))

theorem normalized_value {K : Type*} [CommRing K] (p : ℕ) [CharP K p] (v : List ℕ) :
    poly (R := K) (normalized p v) = poly v := by
  unfold normalized poly
  rw [val_reduced]
  induction v with
  | nil => rfl
  | cons a v ih => simp only [List.map_cons,val,←CharP.cast_eq_mod K[X] p,ih]

/-- A quotient proposal may fail over arbitrary input. Its use is always subject
to the checked remainder equations and terminal constant. -/
def proposeQuotient (p : ℕ) (g f : List ℕ) : ℕ → List ℕ
  | 0 => []
  | t+1 =>
    if g.length ≤ f.length ∧ 0 < g.length then
      let i := f.length-g.length
      let c := (f.getD (bound f) 0*(g.getD (bound g) 0)^(p-2))%p
      let a := List.replicate i 0 ++ [c]
      plus p a (proposeQuotient p g (remainderVector p f g a) t)
    else []

def proposeTrace (p : ℕ) (f g : List ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | t+1 =>
    if g.length ≤ 1 then [] else
      let u := proposeQuotient p g f (f.length-g.length+1)
      u :: proposeTrace p g (remainderVector p f g u) t

def signedTrace (p k : ℕ) (f g : List ℕ) (qs : List (List ℕ)) : Option ℕ :=
  if bound f = k ∧ bound g ≤ k-1 ∧ f.getD k 0 = 1 then
    (traceValue p f g qs).map fun v ↦ (parityFactor p (k*(k-1)/2)*v)%p
  else none

theorem signed_value {K : Type*} [CommRing K] (p k : ℕ) [CharP K p] (hp : 0 < p)
    (f g : List ℕ) (qs : List (List ℕ)) {z : ℕ} (ok : signedTrace p k f g qs = some z) :
    (-1)^(k*(k-1)/2)*(poly (R := K) f).resultant (poly g) k (k-1) = (z:K) := by
  unfold signedTrace at ok
  split_ifs at ok with h
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp ok
  have step := trace_value (K := K) p hp f g qs hv
  have grow := resultant_add_right_deg (poly (R := K) f) (poly g) k (bound g)
    (k-1-bound g) (poly_bound g)
  rw [Nat.add_sub_of_le h.2.1,poly_coeff,h.2.2,Nat.cast_one,one_pow,one_mul] at grow
  rw [h.1] at step
  rw [grow,step,←CharP.cast_eq_mod K p,Nat.cast_mul,parity_value p hp]

def gapInputs (p k : ℕ) : List ℕ × List ℕ :=
  (normalized p (gapVector p k), normalized p (derivativeCoeffs p (gapVector p k)))

def gapValue (p k : ℕ) :=
  let (f,g) := gapInputs p k
  signedTrace p k f g (proposeTrace p f g (k+1))

theorem gap_value_correct {K : Type*} [CommRing K] (p k : ℕ) [CharP K p] (hp : 0 < p)
    {z : ℕ} (ok : gapValue p k = some z) : (gapDiscriminant k : K) = (z:K) := by
  let φ := Int.castRingHom K
  have hmap : (gapPoly k).map φ = descPochhammer K k-1 := by
    rw [gapPoly,Polynomial.map_sub,descPochhammer_map,Polynomial.map_one]
  have h := signed_value (K := K) p k hp (gapInputs p k).1 (gapInputs p k).2 _ ok
  change (-1)^(k*(k-1)/2)*(poly (R := K) (normalized p (gapVector p k))).resultant
    (poly (normalized p (derivativeCoeffs p (gapVector p k)))) k (k-1) = (z:K) at h
  rw [normalized_value,normalized_value,←derivative_poly,gap_polynomial p hp,←hmap,
    derivative_map,resultant_map_map] at h
  have hφ (a : ℤ) : φ a = (a:K) := by simpa only [Int.cast_id] using map_intCast φ a
  rw [hφ] at h
  unfold gapDiscriminant
  simpa only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using h

#print axioms signed_value
#print axioms gap_value_correct
end Erdos478.DiscriminantCharacters
