import Green53CoreFailureExponent
import Green53GrowingBallScales
import Green53GrowingBasisFlats
import Green53RandomBasisHoles

/-! # Uniform affine holes through the square-root range for the number of bases -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53GrowingBasisCovers
open scoped Classical

def dimension_threshold (K : ℕ) := 2*((K+1).log2+2)*(growing_scale K)^2

theorem growing_holes (n K : ℕ) (large : dimension_threshold K≤n) :
    (univ.filter fun b : Fin K → Frame n => ¬uniform_hole (growing_scale K) b).card *
      2^(n/2) ≤ Fintype.card (Fin K → Frame n) := by
  classical
  let Q := growing_scale K
  let L := (K+1).log2+1
  have big : K<2^L := (Nat.lt_succ_self K).trans ((Nat.log2_lt (n:=K+1) (by omega)).mp (by dsimp [L]; omega))
  have size : 2*(L+1)*(Q*Q)≤n := by simpa only [L,Q,sq,dimension_threshold,Nat.add_assoc] using large
  obtain ⟨m,b,pin,span,margin,budget,room,core,short,dim⟩ := growing_parameters K n L Q rfl big size
  obtain ⟨P,_,hc⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin n))) (n:=8*(Q*m)) (by simpa using pin)
  have hq : 1024≤Q := by dsimp [Q,growing_scale]; omega
  have num : 64≤n := by nlinarith [Nat.zero_le (L*(Q*Q))]
  let s := 16*(K+1)
  have sk : s≤2^s := (Nat.lt_two_pow_self (n:=s)).le
  have sieve := fixed_core_rate (pins P : Finset (Fin K × Fin n)) (Q*m) s num (by simpa [pins,hc] using core) sk short
  apply le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)) sieve
  intro bases hb
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun free => (mem_filter.mp hb).2 ?_⟩
  obtain ⟨H,hH,avoid⟩ := fixed_pins_flat bases P Q m b (n/2+n/Q) (by omega) hc (by omega) span budget
    (by simpa [hc] using room) free
  exact ⟨H,by simpa only [hH] using dim,avoid⟩

end Green53GrowingBasisCovers

#print axioms Green53GrowingBasisCovers.dimension_threshold
#print axioms Green53GrowingBasisCovers.growing_holes
