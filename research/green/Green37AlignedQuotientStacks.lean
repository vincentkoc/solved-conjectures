import Green37BalancedResidueStacks
import Green37LiteralAPWitness

/-! # Quotient and remainder count the common-start construction -/

open Finset Green37PrimeCoordinateUnion Green37BalancedResidueStacks
open Green37PeriodicKakeyaFibres Green37LiteralAPWitness

namespace Green37AlignedQuotientStacks

theorem upper_stack (N k L : ℕ) (lp : 0 < L) (h : ℕ → ℕ)
    (period : ∀ d ∈ directions N, d ∣ L)
    (capacity : ∀ d ∈ directions N, k * d ≤ h d * L) :
    (aligned N k).card ≤ ∑ x ∈ range L, height (directions N) h x := by
  classical
  let code := fun y : ℕ => (y % L, y / L)
  have inj : Function.Injective code := by
    intro u v eq
    have r : u % L = v % L := congrArg Prod.fst eq
    have t : u / L = v / L := congrArg Prod.snd eq
    calc
      u = u % L + L * (u / L) := (Nat.mod_add_div ..).symm
      _ = v % L + L * (v / L) := by rw [r,t]
      _ = v := Nat.mod_add_div ..
  have sub : (aligned N k).image code ⊆ stack L (directions N) (fun _ => 0) h := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨d,hd,hy⟩ := mem_biUnion.mp hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have dp : 0 < d := (mem_Icc.mp hd).1
    have dvd : d ∣ (0 + j * d) % L :=
      (Nat.dvd_mod_iff (period d hd)).mpr (by simp)
    have ht : (0 + j * d) / L < h d := (Nat.div_lt_iff_lt_mul lp).mpr (by
      simpa only [zero_add] using (Nat.mul_lt_mul_of_pos_right (mem_range.mp hj) dp).trans_le (capacity d hd))
    exact mem_biUnion.mpr ⟨d,hd,mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ lp),Nat.modEq_zero_iff_dvd.mpr dvd⟩,mem_range.mpr ht⟩⟩
  rw [←centered_size,←card_image_of_injective _ inj]
  exact card_le_card sub

theorem map_height (D : Finset ℕ) (f : ℕ → ℕ) (mono : Monotone f) (z : f 0 = 0) (x : ℕ) :
    height D f x = f (height D id x) := by
  unfold height
  induction D.filter (fun d => d ∣ x) using Finset.induction_on with
  | empty => simp [z]
  | insert d S hd ih =>
    simp only [sup_insert,ih,id_eq]
    exact (mono.map_max ..).symm

theorem height_congr (D : Finset ℕ) (f g : ℕ → ℕ) (eq : ∀ d ∈ D, f d = g d) (x : ℕ) :
    height D f x = height D g x := by
  unfold height
  apply le_antisymm <;> apply Finset.sup_le
  · intro d hd
    rw [eq d (mem_filter.mp hd).1]
    exact Finset.le_sup hd
  · intro d hd
    rw [←eq d (mem_filter.mp hd).1]
    exact Finset.le_sup hd

#print axioms upper_stack
#print axioms map_height
#print axioms height_congr

end Green37AlignedQuotientStacks
