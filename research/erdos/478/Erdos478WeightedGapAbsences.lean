import Erdos478LowerDegreeActions

/-! # Fixed-point-free mass after prescribing lower factorial-gap observations -/

namespace Erdos478.CollisionPatterns
open Finset MulAction Polynomial FrobeniusCounts FirstCollision BinaryGap
open scoped Classical
noncomputable section

/-- Each coset of a subgroup transitive on ordered distinct pairs has derangement
mass at least the reciprocal of its degree, also for any nonnegative coset weight. -/
theorem weighted_derangements {G Y : Type*} [Group G] [Fintype G] [Fintype Y]
    [Nontrivial Y] [MulAction G Y] (N : Subgroup G) [Fintype N]
    (pairs : ∀ a b c d : Y, (a=b ↔ c=d) → ∃ n : N, n.val • a=c ∧ n.val • b=d)
    (w : G → ℝ) (hn : ∀ g, 0≤w g) (stable : ∀ (n : N) g, w (n.val*g)=w g) :
    uniform G w ≤ (Fintype.card Y : ℝ)*uniform G (fun g => if fixedCount Y g=0 then w g else 0) := by
  let m : ℝ := Fintype.card Y
  let a (g : G) := w g*(fixedCount Y g : ℝ)
  let b (g : G) := w g*(fixedCount Y g : ℝ)^2
  let z (g : G) := if fixedCount Y g=0 then w g else 0
  have le (g : G) : (b-(m+1) • a+m • w) g≤(m • z) g := by
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,a,b,z]
    by_cases zero : fixedCount Y g=0
    · simp [zero]
    · rw [if_neg zero]
      have hi : (fixedCount Y g : ℝ)≤m := by
        change (Nat.card (fixedBy Y g) : ℝ)≤(Fintype.card Y : ℝ)
        exact_mod_cast (Nat.card_le_card_of_injective (Subtype.val : fixedBy Y g → Y)
          Subtype.val_injective).trans_eq Nat.card_eq_fintype_card
      have lo : (1:ℝ)≤fixedCount Y g := by exact_mod_cast (show 1≤fixedCount Y g by omega)
      nlinarith [mul_nonneg (hn g) (mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo))]
  obtain ⟨one,two⟩ := conditional_moments N pairs w stable
  change uniform G a=uniform G w at one
  change uniform G b=2*uniform G w at two
  have h := uniform_mono le
  rw [map_add,map_sub,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,one,two] at h
  change uniform G w≤m*uniform G z
  linarith

/-- The earlier observations may use every smaller positive degree, including composites. -/
theorem weighted_absence (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K] [FiniteDimensional ℚ K]
    (s : Finset ℕ) {l : ℕ} (hl : l.Prime) (hb : broad l) (h₃ : 3<l)
    (small : ∀ k∈s, 0<k ∧ k<l)
    (split : ∀ k∈insert l s, ((rationalGap k).map (algebraMap ℚ K)).Splits)
    (w : Aut K → ℝ) (hn : ∀ g, 0≤w g) (stable : ∀ (n : LowerKernel K s) g, w (n.val*g)=w g) :
    uniform (Aut K) w≤(l:ℝ)*uniform (Aut K) (fun g => if fixedGap K l g=0 then w g else 0) := by
  have hc := gap_card K hl (split _ (mem_insert_self ..))
  let : Nontrivial (GapRoots K l) := Fintype.one_lt_card_iff_nontrivial.mp (hc.symm ▸ hl.one_lt)
  have bound := weighted_derangements (LowerKernel K s)
    (lower_pairs K s hl hb h₃ small split) w hn stable
  rw [hc] at bound
  apply bound.trans_eq
  congr 1

#print axioms weighted_derangements
#print axioms weighted_absence
end
end Erdos478.CollisionPatterns
