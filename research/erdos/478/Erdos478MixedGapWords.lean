import Erdos478PrescribedGapSigns
import Erdos478ForecastHistory

/-! # Multiplicative bounds for complete factorial-gap words in a splitting field -/

namespace Erdos478.CollisionPatterns
open Finset Polynomial FrobeniusCounts FirstCollision BinaryGap
open scoped Classical
noncomputable section

def fits (s : Finset ℕ) (want : ℕ → Bool) (x : ℕ → ℕ) : Prop :=
  ∀ l∈s, decide (0<x l)=want l

theorem fits_insert (s : Finset ℕ) (l : ℕ) (want : ℕ → Bool) (x : ℕ → ℕ) :
    fits (insert l s) want x ↔ decide (0<x l)=want l ∧ fits s want x := by simp [fits]

variable (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K] [FiniteDimensional ℚ K]

def wordMass (s : Finset ℕ) (want : ℕ → Bool) : ℝ :=
  uniform (Aut K) (fun g => if fits s want (counts K g) then 1 else 0)

theorem word_step (s : Finset ℕ) {l : ℕ} (hl : l.Prime) (small : ∀ k∈s, 0<k ∧ k<l)
    (split : ∀ k∈insert l s, ((rationalGap k).map (algebraMap ℚ K)).Splits) (want : ℕ → Bool) :
    signFloor l (want l)*wordMass K s want≤wordMass K (insert l s) want ∧
    wordMass K (insert l s) want≤(1-signFloor l (!want l))*wordMass K s want := by
  let w (g : Aut K) : ℝ := if fits s want (counts K g) then 1 else 0
  let accept (g : Aut K) : ℝ := if decide (0<fixedGap K l g)=want l then w g else 0
  let reject (g : Aut K) : ℝ := if decide (0<fixedGap K l g)= !want l then w g else 0
  have nn (g) : 0≤w g := by dsimp [w]; split_ifs <;> norm_num
  have stable (n : LowerKernel K s) (g : Aut K) : w (n.val*g)=w g := by
    have eq : fits s want (counts K (n.val*g)) ↔ fits s want (counts K g) := by
      unfold fits counts
      exact forall_congr' fun k => forall_congr' fun hk => by rw [stable_count K n g hk]
    simp only [w,eq]
  have A := weighted_sign K s hl small split w nn stable (want l)
  have R := weighted_sign K s hl small split w nn stable (!want l)
  change signFloor l (want l)*uniform (Aut K) w≤uniform (Aut K) accept at A
  change signFloor l (!want l)*uniform (Aut K) w≤uniform (Aut K) reject at R
  have eq : w=accept+reject := by
    funext g
    cases e : decide (0<fixedGap K l g) <;> cases v : want l <;> simp only [accept,reject,Pi.add_apply,e,v] <;> simp
  have new : wordMass K (insert l s) want=uniform (Aut K) accept := by
    apply congrArg (uniform _)
    funext g
    dsimp only [accept,w]
    split_ifs <;> grind [fits_insert,counts]
  rw [new]
  change _ ∧ uniform (Aut K) accept≤(1-signFloor l (!want l))*uniform (Aut K) w
  have total := congrArg (uniform (Aut K)) eq
  rw [map_add] at total
  exact ⟨A,by linarith only [R,total]⟩

/-- All smaller prime hits can be requested, including outside the broad classes.
Positive lower factors for absences require the two broad classes. -/
theorem word_bounds (s : Finset ℕ) (prime : ∀ l∈s, l.Prime)
    (split : ∀ k∈s, ((rationalGap k).map (algebraMap ℚ K)).Splits) (want : ℕ → Bool) :
    (∏ l∈s, signFloor l (want l))≤wordMass K s want ∧
      wordMass K s want≤∏ l∈s, (1-signFloor l (!want l)) := by
  induction s using Finset.induction_on_max_value (fun k : ℕ => k) with
  | empty => simp [wordMass,fits,uniform_one]
  | insert l s hl top ih =>
    have small (k) (hk : k∈s) : 0<k ∧ k<l :=
      ⟨(prime k (mem_insert_of_mem hk)).pos,(top k hk).lt_of_ne (fun h => hl (h ▸ hk))⟩
    have lp := prime l (mem_insert_self ..)
    obtain ⟨lo,up⟩ := ih (fun k hk => prime k (mem_insert_of_mem hk)) (fun k hk => split k (mem_insert_of_mem hk))
    obtain ⟨down,high⟩ := word_step K s lp small split want
    simp only [prod_insert hl]
    exact ⟨(mul_le_mul_of_nonneg_left lo (signFloor_bounds lp _).1).trans down,
      high.trans (mul_le_mul_of_nonneg_left up (sub_nonneg.mpr (signFloor_bounds lp _).2))⟩

#print axioms fits_insert
#print axioms word_step
#print axioms word_bounds
end
end Erdos478.CollisionPatterns
