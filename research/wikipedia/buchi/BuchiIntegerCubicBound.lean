import BuchiConicDiscrepancy
import BuchiConicBranchCounts

/-! An unconditional cubic length bound for the integer Büchi window modulo an odd prime. -/

set_option pp.fullNames true

open Finset
namespace Buchi.ConicWindow

theorem cubic_budget {P h C U : ℝ} (pos : 0 < P) (size : 4 ≤ h) (card : U ≤ P)
    (lo : 2*h^2 ≤ C+2*h) (hi : (P*C-U*h^2)^4 ≤ 6*P^6*h^5) :
    h^3 ≤ 96*P^2 := by
  have hpos : 0 < h := by linarith
  have scale : P*h^2/2 ≤ P*C-U*h^2 := by
    nlinarith only [mul_nonneg pos.le (sub_nonneg.mpr lo),
      mul_nonneg (sub_nonneg.mpr card) (sq_nonneg h),
      mul_nonneg (mul_nonneg pos.le hpos.le) (sub_nonneg.mpr size)]
  have hpow := (pow_le_pow_left₀ (by positivity) scale 4).trans hi
  apply (mul_le_mul_iff_right₀ (show 0 < P^4*h^5 by positivity)).mp
  nlinarith only [hpow]

theorem run_cubic {p M H : ℕ} [Fact p.Prime] (odd : (2:ZMod p) ≠ 0)
    {x a : ℤ} (run : ∀ n ∈ range M, IsSquare ((x+(n:ℤ))^2+a)) (nz : (a : ZMod p) ≠ 0)
    (size : 4 ≤ H) (length : 2*H ≤ M+1) (width : H ≤ p) : H^3 ≤ 96*p^2 := by
  classical
  let I := (range H).image (fun i : ℕ => (i:ZMod p))
  have card : I.card = H := by
    dsimp [I]
    rw [card_image_of_injOn,card_range]
    intro i hi j hj eq
    have := congrArg ZMod.val eq
    rwa [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le width),
      ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le width)] at this
  let t : ZMod p := x + ((H-1:ℕ):ZMod p)
  let f := fun u : (ZMod p)ˣ => (point (a : ZMod p) u).1
  have low := incidence_lower (t:=t) nz odd I (by
    intro i hi j hj
    change i ∈ (range H).image (fun n : ℕ => (n : ZMod p)) at hi
    change j ∈ (range H).image (fun n : ℕ => (n : ZMod p)) at hj
    obtain ⟨i0,hi0,ei⟩ := mem_image.mp hi
    obtain ⟨j0,hj0,ej⟩ := mem_image.mp hj
    have ib := mem_range.mp hi0
    have jb := mem_range.mp hj0
    have sub : j0 ≤ H-1+i0 := by omega
    obtain ⟨u,eq⟩ := run_points odd run nz (H-1+i0-j0) (mem_range.mpr (by omega))
    refine ⟨u,?_⟩
    rw [← ei,← ej,eq,Nat.cast_sub sub,Nat.cast_add]
    dsimp [t];ring)
  have high := conic_discrepancy nz odd I t
  rw [card] at low high
  have units : Fintype.card (ZMod p)ˣ ≤ p := by
    simpa [ZMod.card] using Fintype.card_le_of_injective (fun u : (ZMod p)ˣ => (u:ZMod p)) Units.val_injective
  exact_mod_cast cubic_budget (P:=(p:ℝ)) (h:=(H:ℝ)) (C:=(incidence f I t:ℝ))
    (by exact_mod_cast (Fact.out : p.Prime).pos) (by exact_mod_cast size)
    (by exact_mod_cast units) (by exact_mod_cast low) high

#print axioms Buchi.ConicWindow.cubic_budget
#print axioms Buchi.ConicWindow.run_cubic

end Buchi.ConicWindow
