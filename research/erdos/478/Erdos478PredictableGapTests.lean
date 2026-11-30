import Erdos478CertifiedLowerKernel
import Erdos478StoppedGapProducts

/-! Exponential wealth is a supermartingale along increasing obstructed
factorial gap lengths in a common normal splitting field. -/

namespace Erdos478.StoppedGaps
open Polynomial Finset BinaryGap FirstCollision FrobeniusCounts
open scoped Classical
noncomputable section

abbrev Schedule := ℕ → Nat.Primes

def ordered (f : Schedule) (T : ℕ) : Prop :=
  ∀ i j, i<j → j<T → (f i).val < (f j).val

def earlier (f : Schedule) (n : ℕ) : Finset ℕ :=
  (range n).image fun j => (f j).val

variable (K : Type*) [Field K] [Algebra ℚ K]

def fixedHistory (f : Schedule) (g : Aut K) : History :=
  fun j => fixedGap K (f j).val g

theorem past_unchanged (f : Schedule) {n : ℕ} (u : LowerKernel K (earlier f n))
    (g : Aut K) (i : ℕ) (hi : i<n) : fixedHistory K f (u.val*g) i = fixedHistory K f g i :=
  stable_count K u g (mem_image_of_mem _ (mem_range.mpr hi))

variable [Normal ℚ K] [FiniteDimensional ℚ K]

theorem uniform_wealth (f : Schedule) (T : ℕ) (ord : ordered f T)
    (obs : ∀ i<T, obstructed (f i).val)
    (split : ∀ i<T, ((rationalGap (f i).val).map (algebraMap ℚ K)).Splits)
    (z : Stakes) (pred : predictable z) (hz : legal z) (m : ℕ) (hm : m≤T) :
    uniform (Aut K) (fun g => wealth z (fixedHistory K f g) m) ≤ 1 := by
  induction m with
  | zero => exact (uniform_one (Aut K)).le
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
    let hist := fixedHistory K f
    have agrees (u : LowerKernel K s) (g : Aut K) : ∀ i<n, hist (u.val*g) i=hist g i :=
      past_unchanged K f u g
    exact (conditional_ticket (LowerKernel K s)
      (obstructed_lower_pairs K s (f n).prop (obs n hn) small splits)
      (fun g => wealth z (hist g) n) (fun g => z n (hist g))
      (fun g => wealth_nonnegative hz (hist g) n)
      (fun g => (hz n (hist g)).1) (fun g => (hz n (hist g)).2)
      (fun u g => wealth_congr pred _ _ _ (agrees u g))
      (fun u g => pred n _ _ (agrees u g))).trans (ih (by omega))

theorem uniform_crossing (f : Schedule) (T : ℕ) (ord : ordered f T)
    (obs : ∀ i<T, obstructed (f i).val)
    (split : ∀ i<T, ((rationalGap (f i).val).map (algebraMap ℚ K)).Splits)
    (z : Stakes) (pred : predictable z) (hz : legal z) {B : ℝ} (hB : 0<B) :
    uniform (Aut K) (fun g => if crossed B z (fixedHistory K f g) T then (1:ℝ) else 0) ≤ 1/B := by
  let A (g : Aut K) : ℝ := if crossed B z (fixedHistory K f g) T then 1 else 0
  have le (g : Aut K) : (B • A) g ≤ wealth (stopped B z) (fixedHistory K f g) T := by
    simp only [Pi.smul_apply,smul_eq_mul,A]
    split_ifs with hit
    · simpa only [mul_one] using after_first_crossing T hit
    · simpa only [mul_zero] using wealth_nonnegative (stopped_legal hz B) (fixedHistory K f g) T
  have hm := (uniform_mono le).trans (uniform_wealth K f T ord obs split (stopped B z)
    (stopped_predictable pred B) (stopped_legal hz B) T le_rfl)
  rw [map_smul,smul_eq_mul] at hm
  exact (le_div_iff₀ hB).mpr ((mul_comm _ B) ▸ hm)

#print axioms ordered
#print axioms earlier
#print axioms fixedHistory
#print axioms past_unchanged
#print axioms uniform_wealth
#print axioms uniform_crossing
end
end Erdos478.StoppedGaps
