import Erdos478FiniteWeightedInformation
import Mathlib.Algebra.Order.Floor.Semiring

/-! # A counting bound on every probability bin of an observable -/
namespace Erdos478.WeightedInformation.Law
open Finset Real
noncomputable section
variable {X Y : Type*} [DecidableEq Y] (P : Law X)

def level (f : X → Y) (y : Y) : ℕ := ⌊-log (P.mass f y)⌋₊
def bin (f : X → Y) (k : ℕ) := (P.support.image f).filter fun y => P.level f y=k

theorem level_le (f : X → Y) {x : X} (hx : x∈P.support) :
    ((P.level f (f x):ℕ):ℝ)≤P.info f x := Nat.floor_le (P.info_nonneg f hx)

theorem observed_mem (f : X → Y) {x : X} (hx : x∈P.support) :
    f x∈P.bin f (P.level f (f x)) := mem_filter.mpr ⟨mem_image_of_mem f hx,rfl⟩

theorem bin_mass_lower (f : X → Y) {k : ℕ} {y : Y} (hy : y∈P.bin f k) :
    exp (-((k:ℝ)+1))≤P.mass f y := by
  obtain ⟨pop,lev⟩ := mem_filter.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp pop
  have pos := (P.positive x hx).trans_le (P.mass_ge f hx)
  have key := ((Nat.floor_eq_iff (P.info_nonneg f hx)).mp lev).2
  have l : -((k:ℝ)+1)≤log (P.mass f (f x)) := by
    change -log (P.mass f (f x))<(k:ℝ)+1 at key
    linarith
  exact (exp_le_exp.mpr l).trans (exp_log pos).le

theorem bin_card (f : X → Y) (k : ℕ) : ((P.bin f k).card:ℝ)≤exp ((k:ℝ)+1) := by
  have h := sum_le_sum (s:=P.bin f k) fun y hy => P.bin_mass_lower f hy
  have subset : P.bin f k⊆P.support.image f := filter_subset ..
  have tot : (∑ y∈P.bin f k,P.mass f y)≤1 := by
    rw [←P.mass_total f]
    apply sum_le_sum_of_subset_of_nonneg subset
    intro y hy _
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ((P.positive _ hx).trans_le (P.mass_ge f hx)).le
  simp only [sum_const,nsmul_eq_mul,exp_neg,←div_eq_mul_inv] at h
  exact (div_le_one (exp_pos _)).mp (h.trans tot)

theorem log_bin (f : X → Y) {x : X} (hx : x∈P.support) :
    log (P.bin f (P.level f (f x))).card≤P.info f x+1 := by
  have pos : 0<((P.bin f (P.level f (f x))).card:ℝ) :=
    by exact_mod_cast card_pos.mpr ⟨f x,P.observed_mem f hx⟩
  have h := log_le_log pos (P.bin_card f (P.level f (f x)))
  rw [log_exp] at h
  exact h.trans (add_le_add_left (P.level_le f hx) _)

#print axioms log_bin
end
end Erdos478.WeightedInformation.Law
