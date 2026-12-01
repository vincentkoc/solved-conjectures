import WilfSparseProfileModel
import WilfSparsePrimitiveLeaders

/-! Reconstruction of each numerical semigroup and enumeration of the sparse fibers. -/

set_option pp.fullNames true

namespace WilfNumericalSemigroupConjecture.SparseDefect

open Finset AddSubmonoid
open scoped Classical

def Fiber (m K s t : ℕ) := {S : AddSubmonoid ℕ // IsNumericalSemigroup S ∧ m∈S ∧
  conductor S=m*K+s+1 ∧ (off S m).card=t}

theorem level_zero {S : AddSubmonoid ℕ} (hS : IsNumericalSemigroup S) {m : ℕ} (hm : 0 < m)
    (i : Fin m) (hi : i.val=0) : level hS hm i=0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.find_min' (point_exists hS hm i)
  simp [point,hi]

theorem ext_of_tally {S T : AddSubmonoid ℕ} (hS : IsNumericalSemigroup S) (hT : IsNumericalSemigroup T)
    {m K s : ℕ} (hm : 0 < m) (hms : m∈S) (hmt : m∈T) (hs : s < m)
    (hcS : conductor S=m*K+s+1) (hcT : conductor T=m*K+s+1)
    (he : ∀ i,tally S hm i=tally T hm i) : S=T := by
  have hl (i : Fin m) : level hS hm i=level hT hm i := by
    by_cases hi : i.val=0
    · rw [level_zero hS hm i hi,level_zero hT hm i hi]
    · have h := he i
      rw [tally_at_nonzero hS hm hms hs hcS i hi,tally_at_nonzero hT hm hmt hs hcT i hi] at h
      have := level_le_ceiling hS hm hs hcS i
      have := level_le_ceiling hT hm hs hcT i
      omega
  ext x
  rw [← split_point hm x,← level_le_iff hS hm hms,← level_le_iff hT hm hmt,hl]

namespace Fiber

variable {m K s t : ℕ}

noncomputable def encode (hs : s < m) (hpos : 0 < s) (S : Fiber m K s t) : Patterns m s t :=
  ⟨counts S.val (hpos.trans hs),by simpa only [S.property.2.2.2] using counts_mem S.property.1 _ S.property.2.1 hs hpos S.property.2.2.1⟩

def decode (hs : s < m) (hpos : 0 < s) (hk : 2*t+3 ≤ K) (v : Patterns m s t) : Fiber m K s t :=
  let b := Patterns.band v (hpos.trans hs) hk
  ⟨b.semigroup,b.numerical,b.m_mem,Patterns.model_conductor v hs hpos hk,Patterns.model_total v hs hpos hk⟩

theorem decode_encode (hs : s < m) (hpos : 0 < s) (hk : 2*t+3 ≤ K) (S : Fiber m K s t) :
    decode hs hpos hk (encode hs hpos S)=S := by
  apply Subtype.ext
  let V := decode hs hpos hk (encode hs hpos S)
  apply ext_of_tally V.property.1 S.property.1 (hpos.trans hs) V.property.2.1 S.property.2.1 hs
      V.property.2.2.1 S.property.2.2.1
  intro i
  exact Patterns.model_tally (encode hs hpos S) hs hpos hk i

theorem encode_decode (hs : s < m) (hpos : 0 < s) (hk : 2*t+3 ≤ K) (v : Patterns m s t) :
    encode hs hpos (decode hs hpos hk v)=v := by
  apply Subtype.ext
  apply Finsupp.ext
  intro i
  exact Patterns.model_tally v hs hpos hk i

noncomputable def equiv (hs : s < m) (hpos : 0 < s) (hk : 2*t+3 ≤ K) :
    Fiber m K s t ≃ Patterns m s t :=
  ⟨encode hs hpos,decode hs hpos hk,decode_encode hs hpos hk,encode_decode hs hpos hk⟩

theorem card_allowed (hs : s < m) (hpos : 0 < s) : (allowed m s).card=m-2 := by
  let a : Fin m := ⟨0,hpos.trans hs⟩
  let b : Fin m := ⟨s,hs⟩
  have hne : b≠a := by intro he; have hh := congrArg Fin.val he; change s=0 at hh; omega
  have hu : allowed m s=(univ.erase a).erase b := by
    ext i
    simp only [allowed,mem_filter,mem_univ,true_and,mem_erase,and_true]
    have he₁ : i=a ↔ i.val=0 := Fin.ext_iff
    have he₂ : i=b ↔ i.val=s := Fin.ext_iff
    tauto
  rw [hu,card_erase_of_mem (mem_erase.mpr ⟨hne,mem_univ _⟩),card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

theorem fiber_count (hs : s < m) (hpos : 0 < s) (hk : 2*t+3 ≤ K) :
    Nat.card (Fiber m K s t)=(m-2+t-1).choose t := by
  rw [Nat.card_congr (equiv hs hpos hk),Nat.card_eq_fintype_card]
  change Fintype.card ↥((allowed m s).finsuppAntidiag t)=_
  rw [Fintype.card_coe,card_finsuppAntidiag_nat_eq_choose,card_allowed hs hpos]

theorem spectrum (hs : s < m) (hpos : 0 < s) (hk : 2*t+3 ≤ K) (S : Fiber m K s t) :
    (∀ x,0 < x → x∈S.val → m ≤ x) ∧ embeddingDim S.val=m ∧ sporadicCount S.val=K+1+t := by
  let v := encode hs hpos S
  let b := Patterns.band v (hpos.trans hs) hk
  have he : b.semigroup=S.val := congrArg Subtype.val (decode_encode hs hpos hk S)
  refine ⟨fun x hx hm => b.least_positive hx (he ▸ hm),he ▸ b.dimension (by change K+1+1 ≤ (K-t)+(K-t); omega),?_⟩
  rw [sporadic_formula S.property.2.1 hs S.property.2.2.1,S.property.2.2.2]

#print axioms WilfNumericalSemigroupConjecture.SparseDefect.Fiber.equiv
#print axioms WilfNumericalSemigroupConjecture.SparseDefect.Fiber.fiber_count
#print axioms WilfNumericalSemigroupConjecture.SparseDefect.Fiber.spectrum

end Fiber
end WilfNumericalSemigroupConjecture.SparseDefect
