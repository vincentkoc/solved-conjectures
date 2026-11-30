import Erdos478SolvableGapKernels
import Erdos478PredictableGapTests

/-! The stopped exponential test after an arbitrary solvable Galois
observation. Both the capital weight and the strategy can use that observation. -/
namespace Erdos478.SolvableConditioning
open Polynomial Finset BinaryGap FirstCollision FrobeniusCounts StoppedGaps
open scoped Classical
noncomputable section
variable (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K] [FiniteDimensional ℚ K]
variable {B : Type*} [Group B] [Group.IsSolvable B]

theorem conditioned_wealth (χ : Aut K →* B) (w : B → ℝ) (wn : ∀ b,0≤w b)
    (f : Schedule) (T : ℕ) (ord : ordered f T) (three : ∀ i<T,2<(f i).val)
    (obs : ∀ i<T,obstructed (f i).val)
    (split : ∀ i<T,((rationalGap (f i).val).map (algebraMap ℚ K)).Splits)
    (z : B → Stakes) (pred : ∀ b,predictable (z b)) (hz : ∀ b,legal (z b))
    (m : ℕ) (hm : m≤T) :
    uniform (Aut K) (fun g => w (χ g)*wealth (z (χ g)) (fixedHistory K f g) m)
      ≤ uniform (Aut K) (fun g => w (χ g)) := by
  induction m with
  | zero => simp [wealth]
  | succ n ih =>
    have hn : n<T := by omega
    let l := (f n).val
    let s := earlier f n
    have small (k : ℕ) (hk : k∈s) : 0<k ∧ k<l := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      exact ⟨(f i).prop.pos,ord i n (mem_range.mp hi) hn⟩
    have splits (k : ℕ) (hk : k∈insert l s) : ((rationalGap k).map (algebraMap ℚ K)).Splits := by
      rcases mem_insert.mp hk with rfl | h
      · exact split n hn
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact split i (lt_trans (mem_range.mp hi) hn)
    have card := gap_card K (f n).prop (split n hn)
    let : Nontrivial (GapRoots K l) := Fintype.one_lt_card_iff_nontrivial.mp
      (card.symm ▸ (f n).prop.one_lt)
    let N := conditionedKernel K s χ
    let hist := fixedHistory K f
    have gate (u : N) (g : Aut K) : χ (u.val*g)=χ g := by
      rw [map_mul,show χ u.val=1 from u.property.2,one_mul]
    have past (u : N) (g : Aut K) : ∀ i<n,hist (u.val*g) i=hist g i :=
      past_unchanged K f (⟨u.val,u.property.1⟩ : LowerKernel K s) g
    have step := conditional_ticket N (solvable_lower_pairs K s (f n).prop (three n hn) (obs n hn) small splits χ)
      (fun g => w (χ g)*wealth (z (χ g)) (hist g) n) (fun g => z (χ g) n (hist g))
      (fun g => mul_nonneg (wn _) (wealth_nonnegative (hz _) (hist g) n))
      (fun g => (hz (χ g) n (hist g)).1) (fun g => (hz (χ g) n (hist g)).2)
      (fun u g => by rw [gate u g,wealth_congr (pred (χ g)) _ _ _ (past u g)])
      (fun u g => by rw [gate u g]; exact pred (χ g) n _ _ (past u g))
    change uniform (Aut K) (fun g => w (χ g)*(wealth (z (χ g)) (hist g) n*
      ticket (z (χ g) n (hist g)) (fixedCount (GapRoots K l) g))) ≤ _
    simpa only [mul_assoc] using step.trans (ih (by omega))

theorem conditioned_crossing (χ : Aut K →* B) (w : B → ℝ) (wn : ∀ b,0≤w b)
    (f : Schedule) (T : ℕ) (ord : ordered f T) (three : ∀ i<T,2<(f i).val)
    (obs : ∀ i<T,obstructed (f i).val)
    (split : ∀ i<T,((rationalGap (f i).val).map (algebraMap ℚ K)).Splits)
    (z : B → Stakes) (pred : ∀ b,predictable (z b)) (hz : ∀ b,legal (z b))
    {c : ℝ} (hc : 0<c) :
    uniform (Aut K) (fun g => if crossed c (z (χ g)) (fixedHistory K f g) T then w (χ g) else 0)
      ≤ uniform (Aut K) (fun g => w (χ g))/c := by
  let A (g : Aut K) : ℝ := if crossed c (z (χ g)) (fixedHistory K f g) T then w (χ g) else 0
  have maj (g : Aut K) : (c • A) g ≤ w (χ g)*wealth (stopped c (z (χ g))) (fixedHistory K f g) T := by
    simp only [Pi.smul_apply,smul_eq_mul,A]
    split_ifs with hit
    · rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left (after_first_crossing T hit) (wn _)
    · rw [mul_zero]
      exact mul_nonneg (wn _) (wealth_nonnegative (stopped_legal (hz _) c) _ _)
  have bound := (uniform_mono maj).trans (conditioned_wealth K χ w wn f T ord three obs split
    (fun b => stopped c (z b)) (fun b => stopped_predictable (pred b) c)
    (fun b => stopped_legal (hz b) c) T le_rfl)
  rw [map_smul,smul_eq_mul] at bound
  exact (le_div_iff₀ hc).mpr ((mul_comm (uniform (Aut K) A) c) ▸ bound)

#print axioms conditioned_wealth
#print axioms conditioned_crossing
end
end Erdos478.SolvableConditioning
