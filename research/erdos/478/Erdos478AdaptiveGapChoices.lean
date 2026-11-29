import Erdos478WeightedGapAbsences

/-! # A conditional lower bound for either outcome chosen from earlier observations -/

namespace Erdos478.CollisionPatterns
open Finset Polynomial FrobeniusCounts FirstCollision BinaryGap
open scoped Classical
noncomputable section

/-- Choosing the desired next outcome using lower-degree observations retains
at least the same reciprocal-degree fraction of the original weighted mass. -/
theorem weighted_choice (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K] [FiniteDimensional ℚ K]
    (s : Finset ℕ) {l : ℕ} (hl : l.Prime) (hb : broad l) (h₃ : 3<l)
    (small : ∀ k∈s, 0<k ∧ k<l)
    (split : ∀ k∈insert l s, ((rationalGap k).map (algebraMap ℚ K)).Splits)
    (w : Aut K → ℝ) (hn : ∀ g, 0≤w g) (stable : ∀ (n : LowerKernel K s) g, w (n.val*g)=w g)
    (pick : Aut K → Bool) (known : ∀ (n : LowerKernel K s) g, pick (n.val*g)=pick g) :
    uniform (Aut K) w≤(l:ℝ)*uniform (Aut K)
      (fun g => if decide (0<fixedGap K l g)=pick g then w g else 0) := by
  let yes (g : Aut K) := if pick g=true then w g else 0
  let no (g : Aut K) := if pick g=false then w g else 0
  have non (g : Aut K) : 0≤yes g ∧ 0≤no g := by cases h : pick g <;> simp [yes,no,h,hn]
  have Y := weighted_hit K s hl small split yes (fun g => (non g).1)
    (fun n g => by simp only [yes,known n g,stable n g])
  have N := weighted_absence K s hl hb h₃ small split no (fun g => (non g).2)
    (fun n g => by simp only [no,known n g,stable n g])
  let hit (g : Aut K) := if 0<fixedGap K l g then yes g else 0
  let miss (g : Aut K) := if fixedGap K l g=0 then no g else 0
  have H : uniform (Aut K) yes≤2*uniform (Aut K) hit := by simpa only [if_pos (show broad l ∧ 3<l from ⟨hb,h₃⟩)] using Y
  change uniform (Aut K) no≤(l:ℝ)*uniform (Aut K) miss at N
  have eq : w=yes+no := by funext g; cases e : pick g <;> simp [yes,no,e]
  have accept : (fun g => if decide (0<fixedGap K l g)=pick g then w g else 0)=hit+miss := by
    funext g
    cases e : pick g <;> by_cases h : 0<fixedGap K l g <;>
      simp [hit,miss,yes,no,e,h,show fixedGap K l g=0 ↔ ¬0<fixedGap K l g by omega]
  have hp : 0≤uniform (Aut K) hit := uniform_nonneg fun g => by dsimp [hit]; split_ifs <;> simp [non]
  have size : (2:ℝ)≤l := by exact_mod_cast hl.two_le
  rw [accept,map_add,mul_add,eq,map_add]
  exact add_le_add (H.trans (mul_le_mul_of_nonneg_right size hp)) N

#print axioms weighted_choice
end
end Erdos478.CollisionPatterns
