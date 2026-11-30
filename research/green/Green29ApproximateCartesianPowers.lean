import Green29ProductCoverRounding
import Green29FractionalTranslateCovers
import Green29CartesianRootCapacity

/-! Turn a fractional translate cover of the square into an actual
approximate subgroup on every Cartesian power. -/

namespace Green29ApproximateCartesianPowers

open Finset Green29CartesianRootCapacity Green29FractionalTranslateCovers
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]

/-- Explicit ordinary approximate-group parameter on the `d`-fold power. -/
noncomputable def budget (K : ℝ) (m d : ℕ) : ℕ := ⌈K^d⌉₊*(m*d+1)

theorem positive {K : ℝ} (h : 1 ≤ K) (m d : ℕ) : 1 ≤ budget K m d := by
  have p : 0 < K^d := pow_pos (by linarith) _
  exact Nat.mul_pos (Nat.ceil_pos.mpr p) (by omega)

theorem growth {K : ℝ} (h : 1 ≤ K) (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (budget K m d : ℝ) ≤ (2*((m:ℝ)+1))*(d:ℝ)*K^d := by
  have KP := one_le_pow₀ (n := d) h
  have bound := Nat.ceil_lt_add_one (show 0 ≤ K^d by linarith)
  have dd : (1:ℝ) ≤ d := by exact_mod_cast hd
  have upper : (⌈K^d⌉₊:ℝ) ≤ 2*K^d := by linarith
  have line : (m*d+1:ℝ) ≤ ((m:ℝ)+1)*d := by linarith
  unfold budget
  push_cast
  calc
    _ ≤ (2*K^d)*(((m:ℝ)+1)*d) := mul_le_mul upper line (by positivity) (by positivity)
    _ = _ := by ring

theorem approximate {K : ℝ} {A : Finset G} (hK : 1 ≤ K) (frac : Cover K A) (d : ℕ) :
    IsApproximateSubgroup (budget K (A^2).card d) (cart d A : Set (Fin d → G)) := by
  classical
  obtain ⟨F,w,nonneg,total,mass⟩ := frac.translates
  let : Nonempty F := by
    by_contra! none
    have z : ∑ j, w j=0 := by simp
    linarith
  obtain ⟨C,sized,hit⟩ := Green29ProductCoverRounding.cover (A^2)
    (fun x (j : F) => j.val⁻¹*x ∈ A) w nonneg total hK mass d
  let center (j : Fin d → F) : Fin d → G := fun i => (j i).val
  refine ⟨?_,?_,C.image center,?_,?_⟩
  · apply Fintype.mem_piFinset.mpr
    exact fun _ => frac.identity
  · have eq : (cart d A)⁻¹ = cart d A := by
      change (Fintype.piFinset (fun _ : Fin d => A))⁻¹ = _
      rw [← Fintype.piFinset_inv,frac.symmetric]
      rfl
    rw [←Finset.coe_inv,eq]
  · exact_mod_cast card_image_le.trans sized
  · intro x hx
    have m : x ∈ cart d (A^2) := by rw [←cart_pow]; simpa only [←coe_pow,mem_coe] using hx
    obtain ⟨j,hj,fits⟩ := hit x m
    refine ⟨center j,mem_image_of_mem _ hj,fun i => (j i).val⁻¹*x i,?_,?_⟩
    · exact Fintype.mem_piFinset.mpr fits
    · ext i; change (j i).val*((j i).val⁻¹*x i)=x i; group

end Green29ApproximateCartesianPowers

#print axioms Green29ApproximateCartesianPowers.budget
#print axioms Green29ApproximateCartesianPowers.positive
#print axioms Green29ApproximateCartesianPowers.growth
#print axioms Green29ApproximateCartesianPowers.approximate
