import QuasiperfectScaleFactorization
import QuasiperfectAggregateCount

/-! # Covering actual quasiperfect numbers by admissible cofactor squares -/

open Finset Nat

namespace QuasiperfectNumbers.DivisorSpacing

/-- At the scale y = T^(2k), every quasiperfect number between y and the
upper square cutoff lies in the finite set used for cofactor summation. -/
theorem canonical_coverage {n T k D : ℕ} (hq : Quasiperfect n) (hT : 0 < T)
    (hlo : T^(2*k) ≤ n) (hhi : n ≤ (T^(4*k))^2)
    (hscale : (2*n.divisors.card)*D^2 ≤ T^(2*k)) :
    n ∈ cofactorSquares (T^(4*k)) (carrierSet T k D) := by
  let Y := T^(2*k)
  let M := T^(4*k)
  have hY : 1 ≤ Y := one_le_pow _ _ hT
  obtain ⟨d,e,f,hn,hde,hdY,hbig,_,hs,hcon⟩ :=
    scale_factorization hq (Y:ℝ) (by exact_mod_cast hY) (by exact_mod_cast hlo)
  have hn0 : n ≠ 0 := by rintro rfl; simp [Quasiperfect] at hq
  have he : 0 < e := by by_contra! h; simp [show e=0 by omega] at hn; contradiction
  have hf : 0 < f := by by_contra! h; simp [show f=0 by omega] at hn; contradiction
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hde (pow_pos he _)
  have hnτ : 0 < n.divisors.card := Finset.card_pos.mpr ⟨n,Nat.mem_divisors_self n hn0⟩
  have hbig' : Y ≤ (2*n.divisors.card)*d := by exact_mod_cast hbig
  have he2 : D^2 ≤ e^2 := (Nat.le_of_mul_le_mul_left (hscale.trans hbig') (by omega)).trans
    (Nat.le_of_dvd (pow_pos he _) hde)
  have hef : e*f ≤ M := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hn ▸ hhi)
  have hsmall : e ≤ M := (Nat.le_mul_of_pos_right _ hf).trans hef
  have hs' : e.primeFactors ⊆ d.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      hs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp),hd.ne'⟩
  refine mem_biUnion.mpr ⟨e,?_,mem_image.mpr ⟨f,?_,hn.symm⟩⟩
  · refine mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨hd,by exact_mod_cast hdY⟩,?_⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp he2,hsmall⟩,hs'⟩
  · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le he).mpr (mul_comm e f ▸ hef))),hcon⟩

end QuasiperfectNumbers.DivisorSpacing

#print axioms QuasiperfectNumbers.DivisorSpacing.canonical_coverage
