import Green21DyadicPartialSums
import Green21ControlledDyadicEquation
import Mathlib.Data.Nat.Log

/-! # A uniform bound independent of the gaps between coefficient valuations -/

namespace Green21BoundedOddParts

open Finset Green21ExactDyadicOrder Green21DyadicPartialSums Green21DyadicSubsetProfile

def Bounded {k : ℕ} (a : Fin k → ℤ) (B : ℕ) : Prop :=
  ∀ i, |a i| ≤ B*(2:ℤ)^(ord (a i))

theorem controlled {k B L : ℕ} (a : Fin k → ℤ) (bound : Bounded a B)
    (safe : ∀ I : Finset (Fin k), I.Nonempty → (∑ i∈I,a i)≠0)
    (bits : B*(B+1)^(k-1)<2^L) : Controlled a L := by
  intro I ne
  refine ⟨safe I ne,?_⟩
  intro i hi
  have size : I.card≤k := by simpa using I.card_le_univ
  have sg : ({i} : Finset (Fin k))⊆I := singleton_subset_iff.mpr hi
  have step := growth a I B (fun J _ => safe J) (fun j _ => bound j) (k-1)
    {i} sg (singleton_nonempty _) (by simp; have := card_pos.mpr ne; omega)
  simp only [sum_singleton] at step
  have powpos : 0<(2:ℤ)^(ord (a i)) := by positivity
  have bit : (B:ℤ)*((B:ℤ)+1)^(k-1)<(2:ℤ)^L := by exact_mod_cast bits
  apply (pow_lt_pow_iff_right₀ (by norm_num : (1:ℤ)<2)).mp
  calc
    _ ≤ _ := step
    _ ≤ ((B:ℤ)*2^(ord (a i)))*((B:ℤ)+1)^(k-1) :=
      mul_le_mul_of_nonneg_right (bound i) (by positivity)
    _ = 2^(ord (a i))*((B:ℤ)*((B:ℤ)+1)^(k-1)) := by ring
    _ < (2:ℤ)^(ord (a i)+L) := by rw [pow_add]; exact mul_lt_mul_of_pos_left bit powpos

theorem dyadic {k r B L : ℕ} (a : Fin k → ℤ) (bound : Bounded a B)
    (bits : B*(B+1)^(k-1)<2^L) :
    ∃ col : ZMod (2^r) → Fin (((2^k)^2+1)*2^L),
      ∀ x : Fin k → ZMod (2^r), (∀ i j, col (x i)=col (x j)) →
      ∑ i,(a i : ZMod (2^r))*x i=0 →
      ∀ i,2^(r-Green21.maxDepth (r := r) (fun j => (a j : ZMod (2^r)))) ∣ (x i).val := by
  classical
  by_cases safe : ∀ I : Finset (Fin k), I.Nonempty → (∑ i∈I,a i)≠0
  · exact Green21ControlledDyadicEquation.uniform a (controlled a bound safe bits)
  · push Not at safe
    obtain ⟨I,hI,zero⟩ := safe
    have de := Green21LiteralDyadicDepth.zero_depth (r := r) a I hI zero
    refine ⟨fun _ => ⟨0,by positivity⟩,?_⟩
    intro x mono eq i
    simp [Nat.sub_eq_zero_of_le de]

def bits (k B : ℕ) := Nat.log 2 (B*(B+1)^(k-1))+1

theorem enough (k B : ℕ) : B*(B+1)^(k-1)<2^(bits k B) :=
  Nat.lt_pow_succ_log_self (by decide) _

end Green21BoundedOddParts

#print axioms Green21BoundedOddParts.dyadic
