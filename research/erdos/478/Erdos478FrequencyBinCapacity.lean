import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Dyadic bins of the sample multiplicities of a finite observable -/
namespace Erdos478.SampleEntropy
open Finset
noncomputable section
variable {X Y : Type*} [DecidableEq Y]

def freq (I : Finset X) (f : X → Y) (y : Y) := (I.filter fun i => f i=y).card

def bin (I : Finset X) (f : X → Y) (k : ℕ) :=
  (I.image f).filter fun y => Nat.log 2 (freq I f y)=k

def key (I : Finset X) (f : X → Y) (x : X) := Nat.log 2 (freq I f (f x))

theorem pos_freq {I : Finset X} {f : X → Y} {y : Y} (hy : y∈I.image f) : 0<freq I f y := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩

theorem freq_le (I : Finset X) (f : X → Y) (y : Y) : freq I f y≤I.card := card_filter_le _ _

theorem in_bin {I : Finset X} {f : X → Y} {i : X} (hi : i∈I) : f i∈bin I f (key I f i) :=
  mem_filter.mpr ⟨mem_image_of_mem _ hi,rfl⟩

theorem bin_capacity (I : Finset X) (f : X → Y) (k : ℕ) :
    (bin I f k).card*2^k≤I.card := by
  calc _ = ∑ _y ∈ bin I f k,2^k := by simp
       _ ≤ ∑ y ∈ bin I f k,freq I f y := sum_le_sum fun y hy => by
         obtain ⟨hy,eq⟩ := mem_filter.mp hy
         rw [←eq]
         exact Nat.pow_log_le_self 2 (Nat.ne_of_gt (pos_freq hy))
       _ = (I.filter fun i => f i∈bin I f k).card := sum_card_fiberwise_eq_card_filter ..
       _ ≤ _ := card_filter_le _ _

theorem weighted_bin_bound (I : Finset X) (f : X → Y) (i : X) :
    (bin I f (key I f i)).card*freq I f (f i)≤2*I.card := by
  let k := key I f i
  have hi : freq I f (f i)<2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  calc _ ≤ (bin I f k).card*2^(k+1) := Nat.mul_le_mul_left _ hi.le
       _ = 2*((bin I f k).card*2^k) := by ring
       _ ≤ _ := Nat.mul_le_mul_left 2 (bin_capacity I f k)

def information (I : Finset X) (f : X → Y) (i : X) : ℝ :=
  Real.log ((I.card:ℝ)/(freq I f (f i):ℝ))

def entropy (I : Finset X) (f : X → Y) : ℝ :=
  (∑ i ∈ I,information I f i)/I.card

theorem information_nonneg {I : Finset X} {f : X → Y} {i : X} (hi : i∈I) :
    0 ≤ information I f i := by
  have hp : (0:ℝ)<freq I f (f i) := by exact_mod_cast pos_freq (mem_image_of_mem f hi)
  exact Real.log_nonneg ((one_le_div hp).mpr (by exact_mod_cast freq_le I f (f i)))

theorem bin_log_bound {I : Finset X} {f : X → Y} {i : X} (hi : i∈I) :
    Real.log ((bin I f (key I f i)).card:ℝ)≤Real.log 2+information I f i := by
  have hf : (0:ℝ)<freq I f (f i) := by exact_mod_cast pos_freq (mem_image_of_mem f hi)
  have hn : (0:ℝ)<I.card := by exact_mod_cast card_pos.mpr ⟨i,hi⟩
  have hb : (0:ℝ)<(bin I f (key I f i)).card := by exact_mod_cast card_pos.mpr ⟨f i,in_bin hi⟩
  rw [information,←Real.log_mul (by norm_num) (div_pos hn hf).ne',←mul_div_assoc]
  apply Real.log_le_log hb ((le_div_iff₀ hf).mpr ?_)
  exact_mod_cast weighted_bin_bound I f i

#print axioms bin_capacity
#print axioms weighted_bin_bound
#print axioms information_nonneg
#print axioms bin_log_bound
end
end Erdos478.SampleEntropy
