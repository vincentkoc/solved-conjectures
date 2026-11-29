import CunninghamFourFactorCutoff

/-! Compatible power cutoffs for a fifth-root sift and distribution strictly
below one half. The scaled modulus includes the fixed terminal prime five. -/
namespace CunninghamChain.LinearPrefix
open Filter Finset
open scoped Classical
noncomputable section

def scale (h : ℕ) := h^48
def cutoff (h : ℕ) := h^10-1
def sieveLevel (h : ℕ) := h^22

theorem bv_room {h : ℕ} (hp : 5≤h) :
    5*sieveLevel h ≤ ⌊(scale h:ℝ)^(23/48:ℝ)⌋₊ := by
  have poweq : (scale h:ℝ)^(23/48:ℝ)=(h^23:ℕ) := by
    unfold scale;push_cast
    rw [←Real.rpow_natCast_mul (Nat.cast_nonneg h)]
    norm_num
  rw [poweq,Nat.floor_natCast]
  unfold sieveLevel
  rw [pow_succ' h 22]
  exact Nat.mul_le_mul_right _ hp

theorem sieve_ratio {h : ℕ} (hp : 2≤h) :
    Real.log (sieveLevel h)/Real.log ((cutoff h:ℝ)+1)=11/5 := by
  have hs : cutoff h+1=h^10 := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
  have hr : (cutoff h:ℝ)+1=(h:ℝ)^10 := by exact_mod_cast hs
  rw [hr]
  have lp : 0<Real.log h := Real.log_pos (by exact_mod_cast (show 1<h by omega))
  simp only [sieveLevel,Nat.cast_pow,Real.log_pow]
  field_simp
  ring

theorem error_sum_subset (y Q : ℕ) (f : ℕ → ℝ) (nonneg : ∀ q, 0 ≤ f q) :
    ∑ d∈(modulus y).divisors with d≤Q,f (5*d) ≤ ∑ m∈Icc 1 (5*Q),f m := by
  let S := (modulus y).divisors.filter fun d => d≤Q
  have inject : Function.Injective (fun d : ℕ => 5*d) := fun _ _ eq => Nat.eq_of_mul_eq_mul_left (by decide) eq
  have inc : S.image (fun d => 5*d)⊆Icc 1 (5*Q) := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    obtain ⟨dv,le⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨by have := Nat.pos_of_mem_divisors dv;omega,Nat.mul_le_mul_left _ le⟩
  change ∑ d∈S,f (5*d)≤_
  calc
    _ = ∑ m∈S.image (fun d => 5*d),f m := (sum_image (fun _ _ _ _ => @inject _ _)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inc (fun m _ _ => nonneg m)

#print axioms bv_room
#print axioms error_sum_subset
end
end CunninghamChain.LinearPrefix
