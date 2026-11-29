import Erdos478MixedGapWords
import Erdos478PredictionDensity

/-! # Positive ordinary prime densities for mixed presence and absence of factorial gaps -/

namespace Erdos478.CollisionPatterns
open Finset Polynomial Filter Topology FrobeniusCounts FirstCollision BinaryGap GapDensity SplittingDensity
open scoped Classical
noncomputable section

def realizesWord (s : Finset ℕ) (want : ℕ → Bool) (p : ℕ) : Prop :=
  ∀ l∈s, GapSieve.HasGap p l ↔ want l=true

theorem matches_iff (s : Finset ℕ) (want : ℕ → Bool) (p : ℕ) :
    realizesWord s want p ↔ fits s want (fun k => (endpoints k p).card) := by
  unfold realizesWord fits
  apply forall_congr' fun l => forall_congr' fun _ => ?_
  cases h : want l <;> simp [ConditionalGaps.hasGap_iff]

theorem fits_extend {s T : Finset ℕ} (inside : s⊆T) (want : ℕ → Bool) (x : ℕ → ℕ) :
    fits s want (extend T (fun i => x i.val)) ↔ fits s want x := by
  unfold fits
  exact forall_congr' fun l => forall_congr' fun hl => by simp [extend,inside hl]

def wordTest (J : ℕ) (s : Finset ℕ) (want : ℕ → Bool) (a : Icc 2 J → ℕ) :=
  fits s want (extend (Icc 2 J) a)

def wordLaw (J : ℕ) (s : Finset ℕ) (want : ℕ → Bool) :=
  density (Icc 2 J) (wordTest J s want)

theorem word_model {s : Finset ℕ} {J : ℕ} (inside : s⊆Icc 2 J) (want : ℕ → Bool) :
    wordLaw J s want=wordMass (FieldOf (Icc 2 J)) s want := by
  apply congrArg (uniform _)
  funext g
  let x := counts (FieldOf (Icc 2 J)) g
  have eq := fits_extend inside want x
  by_cases h : fits s want x
  · exact (if_pos (eq.mpr h)).trans (if_pos h).symm
  · exact (if_neg (fun e => h (eq.mp e))).trans (if_neg h).symm

theorem word_limit (pit : DegreeOnePrimeIdealTheorem) {s : Finset ℕ} {J : ℕ}
    (inside : s⊆Icc 2 J) (want : ℕ → Bool) :
    Tendsto (fun X => GapSieve.fraction X (realizesWord s want)) atTop (𝓝 (wordLaw J s want)) := by
  apply density_limit pit _ (fun _ h => (mem_Icc.mp h).1) _ _ 0
  intro p _ _
  exact (matches_iff s want p).trans (fits_extend inside want _).symm

theorem word_law_bounds {s : Finset ℕ} {J : ℕ} (inside : s⊆Icc 2 J) (prime : ∀ l∈s, l.Prime)
    (want : ℕ → Bool) :
    (∏ l∈s, signFloor l (want l))≤wordLaw J s want ∧
      wordLaw J s want≤∏ l∈s, (1-signFloor l (!want l)) := by
  let K := FieldOf (Icc 2 J)
  let : Normal ℚ K := SplittingField.instNormal _
  rw [word_model inside]
  exact word_bounds K s prime (fun _ hi => gap_splits (fun k hk => by have := (mem_Icc.mp hk).1; omega)
    (inside hi)) want

/-- Every prime hit may be prescribed. Every absence may be prescribed at a
prime above three in classes three and four modulo seven. -/
theorem word_positive {s : Finset ℕ} {J : ℕ} (inside : s⊆Icc 2 J) (prime : ∀ l∈s, l.Prime)
    (want : ℕ → Bool) (absent : ∀ l∈s, want l=false → broad l ∧ 3<l) :
    0<wordLaw J s want := by
  apply lt_of_lt_of_le _ (word_law_bounds inside prime want).1
  apply prod_pos
  intro l hl
  have p : 0<(l:ℝ) := by exact_mod_cast (prime l hl).pos
  cases e : want l
  · simp [signFloor,absent l hl e,p]
  · simp only [signFloor,if_true]
    split_ifs <;> positivity

#print axioms matches_iff
#print axioms fits_extend
#print axioms word_limit
#print axioms word_law_bounds
#print axioms word_positive
end
end Erdos478.CollisionPatterns
