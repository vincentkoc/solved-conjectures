import Green82PrescribedOrderConstruction
import Green82SymmetricFrequencyHalf

/-! # Which cardinalities permit prescribed rational cosine zeros? -/

open Green82PrescribedOrderNecessity Green82RationalCosine
open Green82SeparatedDigitMasks Green82SymmetricFrequencyHalf Green82PrescribedOrderConstruction

namespace Green82PrimePowerCosineZeros

theorem positive_witness {E : Finset ℕ} {s : ℕ} (hp : ∀ q ∈ E, IsPrimePow q)
    (hcard : cost E ∣ 2*s) : ∃ A : Finset ℤ, A.card=s ∧
      (∀ a ∈ A, 0<a) ∧ ∀ t : ℚ, t.den ∈ E → cosineSum A t=0 := by
  obtain ⟨W,B,hEven,hB⟩ := blocks hp
  obtain ⟨r,hr⟩ := hcard
  let d := 2*(W+1)
  have hd : W<d := by dsimp [d]; omega
  have hg := grow (r:=r) hB hd
  let D := W/2+(W+1)*(r-1)
  have hW : W+d*(r-1)=2*D := by
    obtain ⟨u,hu⟩ := hEven
    have hdiv : W=2*(W/2) := by omega
    unfold D d
    nlinarith only [hdiv]
  rw [hW,← hr] at hg
  obtain ⟨hc,hbound,hs,hzeros⟩ := hg
  obtain ⟨ha,hpos,hmask⟩ := half_mask hbound hs hc
  refine ⟨_,ha,fun a hh => (hpos a hh).1,?_⟩
  intro t ht
  rw [zero_iff (fun a hh => (hpos a hh).2),hmask]
  apply hzeros _ ht
  simpa [point] using Complex.isPrimitiveRoot_exp_rat t

theorem attainable_iff {E : Finset ℕ} (hp : ∀ q ∈ E, IsPrimePow q) (s : ℕ) :
    (∃ A : Finset ℤ, A.card=s ∧ Hits A E) ↔ cost E ∣ 2*s := by
  constructor
  · rintro ⟨A,rfl,h⟩
    exact cost_dvd hp h
  · intro h
    obtain ⟨A,ha,_,hz⟩ := positive_witness hp h
    refine ⟨A,ha,?_⟩
    intro q hq
    have hq' := (hp q hq).one_lt
    have hr : 1 < (q:ℚ) := by exact_mod_cast hq'
    have hden := Rat.inv_natCast_den_of_pos (show 0<q by omega)
    exact ⟨(q:ℚ)⁻¹,⟨(inv_pos.2 (by linarith)).le,inv_lt_one_of_one_lt₀ hr⟩,hden,
      hz _ (by rwa [hden])⟩

#print axioms attainable_iff
end Green82PrimePowerCosineZeros
