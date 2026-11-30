import MahlerActualStrips

/-! # Flatto's counting exponent for the pinned Z-number predicate -/

open Finset
namespace Mahler32.Survivors

/-- The normalization by `3/2` accounts for the canonical test starting at index one. -/
def originalBlock (a k : ℕ) : Set ℝ :=
  {x | IsZNumber x ∧ (a:ℝ) ≤ (3/2)*x ∧ (3/2)*x < a+(2:ℝ)^k}

theorem original_block (a k : ℕ) :
    (originalBlock a k).Finite ∧ ((originalBlock a k).ncard:ℝ) ≤ 3*(3/2:ℝ)^k-2 := by
  classical
  let f (x : ℝ) := ⌊(3/2)*x⌋₊-a
  have low {x : ℝ} (h : x ∈ originalBlock a k) : a ≤ ⌊(3/2)*x⌋₊ :=
    Nat.le_floor h.2.1
  have map : Set.MapsTo f (originalBlock a k) (strips k a : Set ℕ) := by
    intro x h
    have high : ⌊(3/2)*x⌋₊ < a+2^k :=
      (Nat.floor_lt (by linarith only [h.1.1] : 0≤(3/2:ℝ)*x)).mpr (by
        push_cast; exact h.2.2)
    have lower := low h
    have ax : a+f x=⌊(3/2)*x⌋₊ := by dsimp [f]; omega
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by dsimp [f]; omega),?_⟩
    rw [ax]
    exact ⟨_,path_iff_fractional.mp (original_path h.1 k)⟩
  have inj : Set.InjOn f (originalBlock a k) := by
    intro x hx y hy eq
    have lx := low hx
    have ly := low hy
    change ⌊(3/2)*x⌋₊-a = ⌊(3/2)*y⌋₊-a at eq
    have floors : ⌊(3/2)*x⌋₊ = ⌊(3/2)*y⌋₊ := by omega
    have same := unique_in_strip (original_path hx.1) (fun j => floors ▸ original_path hy.1 j)
    linarith only [same]
  have cmp := Set.ncard_le_ncard_of_injOn f map inj (strips k a).finite_toSet
  rw [Set.ncard_coe_finset] at cmp
  exact ⟨Set.Finite.of_injOn map inj (strips k a).finite_toSet,
    (Nat.cast_le.mpr cmp).trans (finite_sides k a).2⟩

noncomputable def exponent : ℝ := Real.log (3/2)/Real.log 2

theorem two_pow_exponent : (2:ℝ)^exponent=3/2 := by
  rw [exponent,Real.rpow_def_of_pos (by norm_num)]
  rw [show Real.log 2*(Real.log (3/2)/Real.log 2)=Real.log (3/2) by
    field_simp [Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0:ℝ)<2) (by norm_num)],
    Real.exp_log (by norm_num)]

theorem initial_count (X : ℝ) (hX : 1≤X) :
    let Z := {x : ℝ | IsZNumber x ∧ x<X}
    Z.Finite ∧ (Z.ncard:ℝ) ≤ (9/2)*((3/2)*X)^exponent := by
  let Z := {x : ℝ | IsZNumber x ∧ x<X}
  obtain ⟨k,low,high⟩ := exists_nat_pow_near (x:=(3/2:ℝ)*X) (by linarith) (by norm_num : (1:ℝ)<2)
  obtain ⟨finite,bound⟩ := original_block 0 (k+1)
  have sub : Z ⊆ originalBlock 0 (k+1) := by
    intro x hx
    refine ⟨hx.1,by rw [Nat.cast_zero]; linarith only [hx.1.1],?_⟩
    simp only [Nat.cast_zero,zero_add]
    linarith only [high,hx.2]
  have nonneg : 0≤exponent := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  have power := Real.rpow_le_rpow (by positivity : (0:ℝ)≤2^k) low nonneg
  have changeBase : ((2:ℝ)^k)^exponent=(3/2:ℝ)^k := by
    rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num), two_pow_exponent]
  rw [changeBase] at power
  have cnt : (Z.ncard:ℝ) ≤ (originalBlock 0 (k+1)).ncard := by exact_mod_cast Set.ncard_le_ncard sub finite
  rw [pow_succ] at bound
  exact ⟨finite.subset sub,by change (Z.ncard:ℝ) ≤ _; linarith only [cnt,bound,power]⟩

end Mahler32.Survivors

#print axioms Mahler32.Survivors.original_block
#print axioms Mahler32.Survivors.two_pow_exponent
#print axioms Mahler32.Survivors.initial_count
