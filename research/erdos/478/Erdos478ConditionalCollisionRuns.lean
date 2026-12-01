import Erdos478CollisionRunTails

/-! A solvable side observation leaves a conditional hit probability at
least one half, even when the full count history up to the new length is known. -/
namespace Erdos478.CollisionRuns
open Polynomial Finset BinaryGap FirstCollision FrobeniusCounts StoppedGaps SolvableConditioning
open scoped Classical
noncomputable section
variable (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K] [FiniteDimensional ℚ K]
variable {B : Type*} [Group B] [Group.IsSolvable B]

theorem conditioned_half_history (χ : Aut K →* B) (w : B → ℝ) (wn : ∀ b,0≤w b)
    (f : Schedule) (T : ℕ) (ord : ordered f T) (three : ∀ i<T,2<(f i).val)
    (obs : ∀ i<T,obstructed (f i).val)
    (split : ∀ i<T,((rationalGap (f i).val).map (algebraMap ℚ K)).Splits) :
    halfGivenPast (fun g ↦ w (χ g)) (fixedHistory K f) T := by
  intro n hn P hp
  let l := (f n).val
  let S := earlier f n
  have small (k : ℕ) (hk : k∈S) : 0<k ∧ k<l := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact ⟨(f i).prop.pos,ord i n (mem_range.mp hi) hn⟩
  have splits (k : ℕ) (hk : k∈insert l S) : ((rationalGap k).map (algebraMap ℚ K)).Splits := by
    rcases mem_insert.mp hk with rfl|h
    · exact split n hn
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact split i (lt_trans (mem_range.mp hi) hn)
  have card := gap_card K (f n).prop (split n hn)
  let : Nontrivial (GapRoots K l) := Fintype.one_lt_card_iff_nontrivial.mp (card.symm ▸ (f n).prop.one_lt)
  let N := conditionedKernel K S χ
  let W (g : Aut K) := if P (fixedHistory K f g) then w (χ g) else 0
  have stable (u : N) (g : Aut K) : W (u.val*g)=W g := by
    have past := past_unchanged K f (⟨u.val,u.property.1⟩ : LowerKernel K S) g
    simp only [W,hp _ _ past,map_mul,show χ u.val=1 from u.property.2,one_mul]
  have h := conditional_half N (solvable_lower_pairs K S (f n).prop (three n hn) (obs n hn) small splits χ)
    W stable (fun g ↦ by dsimp [W];split <;> simp_all)
  have eq : (fun g : Aut K ↦ if 0<fixedCount (GapRoots K l) g then W g else 0)=
      fun g ↦ if P (fixedHistory K f g) ∧ 0<fixedHistory K f g n then w (χ g) else 0 := by
    funext g
    change (if 0<fixedCount (GapRoots K l) g then W g else 0)=
      (if P (fixedHistory K f g) ∧ 0<fixedCount (GapRoots K l) g then w (χ g) else 0)
    by_cases pos : 0<fixedCount (GapRoots K l) g <;> simp [W,pos]
  rw [eq] at h
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  unfold mass
  rw [mul_comm _ (2:ℝ)]
  apply h.trans_eq
  congr 2
  funext g
  by_cases yes : P (fixedHistory K f g) ∧ 0<fixedHistory K f g n <;> simp [yes]

#print axioms conditioned_half_history
end
end Erdos478.CollisionRuns
