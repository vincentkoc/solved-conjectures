import ThetaHorizontalBlockMoment
import ThetaHorizontalPrefixGrid

/-! A uniform finite exception count over all prefix lengths and all short signed multipliers. -/
namespace Arxiv.«2501.03234».ThetaHorizontalGridExceptions
open Finset ThetaHorizontalFourthMoment ThetaHorizontalUnitWave ThetaHorizontalBlockMoment
open ThetaAdditiveReciprocity
noncomputable section
open scoped Classical
variable (L : ℕ) [NeZero L]

def exceptional (D R J : ℕ) (T : ℝ) : Finset (ZMod L)ˣ :=
  univ.filter fun u => ∃ N∈Icc D R,∃ j : ℤ,j≠0 ∧ j.natAbs≤J ∧
    T+2*(D:ℝ)<‖horizontal (u:ZMod L).val N j‖

def site (D : ℕ) (a : ℕ×ℕ) (T : ℝ) : Finset (ZMod L)ˣ :=
  univ.filter fun u => T<‖wave (Ioc D (a.1*D)) a.2 (parameter u)‖

theorem site_count {D R J : ℕ} (hD : 0<D) (hd : ∀ d∈Ioc 0 R,4*d∣L)
    {T : ℝ} (hT : 0≤T) {a : ℕ×ℕ} (hm : a.1*D≤R) (hj : a.2∈Icc 1 J) :
    ((site L D a T).card:ℝ)*T^4 ≤
      (L:ℝ)*(R:ℝ)^2*divisorMax R*((2*J/D+1:ℕ):ℝ) := by
  let s := Ioc D (a.1*D)
  have hs : s⊆Ioc D R := fun d h => mem_Ioc.mpr ⟨(mem_Ioc.mp h).1,(mem_Ioc.mp h).2.trans hm⟩
  have H := unit_moment (L:=L) (mem_Icc.mp hj).1 hD s hs
    (fun d h => hd d (mem_Ioc.mpr ⟨hD.trans (mem_Ioc.mp h).1,(mem_Ioc.mp (hs h)).2⟩))
  calc
    _ = ∑ _u∈site L D a T,T^4 := by simp
    _ ≤ ∑ u∈site L D a T,‖wave s a.2 (parameter u)‖^4 := by
      apply sum_le_sum
      exact fun u h => pow_le_pow_left₀ hT (mem_filter.mp h).2.le 4
    _ ≤ ∑ u : (ZMod L)ˣ,‖wave s a.2 (parameter u)‖^4 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros;positivity)
    _ ≤ _ := by
      apply H.trans (mul_le_mul_of_nonneg_left _ (by positivity))
      exact_mod_cast (Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left 2 (mem_Icc.mp hj).2)) 1)

theorem bound {D R J : ℕ} (hD : 0<D) (hd : ∀ d∈Ioc 0 R,4*d∣L) {T : ℝ} (hT : 0≤T) :
    ((exceptional L D R J T).card:ℝ)*T^4 ≤
      ((R/D+1:ℕ):ℝ)*J*((L:ℝ)*(R:ℝ)^2*divisorMax R*((2*J/D+1:ℕ):ℝ)) := by
  let g := range (R/D+1) ×ˢ Icc 1 J
  have sub : exceptional L D R J T ⊆ g.biUnion (fun a => site L D a T) := by
    intro u hu
    obtain ⟨N,hN,j,hj,hJ,hs⟩ := (mem_filter.mp hu).2
    have h := ThetaHorizontalPrefixGrid.round hD (mem_Icc.mp hN).1 (fun d h =>
      hd (d+1) (mem_Ioc.mpr ⟨by omega,by have := mem_range.mp h;have := (mem_Icc.mp hN).2;omega⟩)) u j
    apply mem_biUnion.mpr
    refine ⟨(N/D,j.natAbs),mem_product.mpr ⟨mem_range.mpr ?_,mem_Icc.mpr ⟨?_,hJ⟩⟩,?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hN).2)
    · exact Int.natAbs_pos.mpr hj
    · exact mem_filter.mpr ⟨mem_univ _,by dsimp;linarith⟩
  have hcard : (exceptional L D R J T).card≤∑ a∈g,(site L D a T).card :=
    (card_le_card sub).trans card_biUnion_le
  calc
    _ ≤ (∑ a∈g,((site L D a T).card:ℝ))*T^4 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hcard
    _ = ∑ a∈g,((site L D a T).card:ℝ)*T^4 := sum_mul ..
    _ ≤ ∑ _a∈g,((L:ℝ)*(R:ℝ)^2*divisorMax R*((2*J/D+1:ℕ):ℝ)) := by
      apply sum_le_sum
      intro a ha
      obtain ⟨hm,hj⟩ := mem_product.mp ha
      apply site_count L hD hd hT _ hj
      exact (Nat.mul_le_mul_right D (Nat.le_of_lt_succ (mem_range.mp hm))).trans (Nat.div_mul_le_self ..)
    _ = _ := by simp [g]

#print axioms bound
end
end Arxiv.«2501.03234».ThetaHorizontalGridExceptions
