import Green53PhysicalPairBlockers
import Green53ThinQuotientColumns

/-! # The ordinary frequency of a majority image in some chart -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking
namespace Green53ThreeZeroHammingWindow
open scoped Classical
local notation "F" => ZMod 2

noncomputable local instance (n d : ℕ) : Fintype (Cube n →ₗ[F] Cube d) := Fintype.ofInjective (fun Q : Cube n →ₗ[F] Cube d => (Q : Cube n → Cube d)) DFunLike.coe_injective

theorem dense_tuple_rate (K n d : ℕ) :
    ((univ.filter fun b : Fin K → Frame n => ¬majority_columns b d).card:ℝ) ≤
      (Fintype.card (Fin K → Frame n):ℝ)*(4*2^(2^d))^K*(2^d*((1:ℝ)/2)^K)^n := by
  classical
  let U := (univ : Finset (Cube n →ₗ[F] Cube d)).filter (fun Q : Cube n →ₗ[F] Cube d => Function.Surjective Q)
  let T (Q : Cube n →ₗ[F] Cube d) := Fintype.piFinset fun _ : Fin K => thin_frames Q
  have incl : (univ.filter fun b : Fin K → Frame n => ¬majority_columns b d) ⊆ U.biUnion T := by
    intro b hb
    have no := (mem_filter.mp hb).2
    unfold majority_columns at no
    push_neg at no
    obtain ⟨Q,onto,h⟩ := no
    refine mem_biUnion.mpr ⟨Q,mem_filter.mpr ⟨mem_univ _,onto⟩,Fintype.mem_piFinset.mpr fun i => ?_⟩
    exact mem_filter.mpr ⟨mem_univ _,h i⟩
  let bnd : ℝ := 4*2^(2^d)*(((1:ℝ)/2)^n)*(Fintype.card (Frame n):ℝ)
  have single (Q) (hQ : Q∈U) : ((T Q).card:ℝ)≤bnd^K := by
    have h := thin_frequency Q (mem_filter.mp hQ).2
    have count : (T Q).card=(thin_frames Q).card^K := by simp [T,Fintype.card_piFinset]
    rw [count,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) h K
  have all := (card_le_card incl).trans card_biUnion_le
  have realAll := (Nat.cast_le (α:=ℝ)).mpr all
  rw [Nat.cast_sum] at realAll
  have many : (U.card:ℝ)≤((2:ℝ)^d)^n := by exact_mod_cast U.card_le_univ.trans (quotient_count n d)
  have non : (0:ℝ)≤(2:ℝ)^d-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  calc
    _ ≤ ∑ _Q∈U,bnd^K := realAll.trans (sum_le_sum single)
    _ = (U.card:ℝ)*bnd^K := by simp
    _ ≤ ((2:ℝ)^d)^n*bnd^K := mul_le_mul_of_nonneg_right many (by dsimp [bnd]; positivity)
    _ = _ := by simp [bnd,mul_pow,←pow_mul,Fintype.card_pi,Nat.mul_comm]; ring

end Green53ThreeZeroHammingWindow

#print axioms Green53ThreeZeroHammingWindow.dense_tuple_rate
