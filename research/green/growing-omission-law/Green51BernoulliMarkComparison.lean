import Green51RestrictedOmissionMarks
import Green51CountCovarianceBound

/-! # Event discrepancy of decreasing marks with bounded pair covariances -/

open scoped Pointwise

namespace Green51GrowingOmissionLaw
open Finset Green39WeightedSubsetAverage
open scoped Classical
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

theorem mark_event_comparison {p q e : ℝ} (pl : 0≤p) (pu : p≤1) (ql : 0≤q) (qu : q≤1)
    (S : Finset X) (M : Finset X → Finset Y) (anti : Antitone M) (T : Finset Y)
    (hm : ∀ i∈T, expect p S (mark M i)=q)
    (hc : ∀ i∈T, ∀ j∈T, i≠j → cov p S (mark M i) (mark M j)≤e)
    (F : Finset Y → ℝ) (hf : ∀ B, 0≤F B ∧ F B≤1) :
    |expect p S (fun A => F (T∩M A))-expect q T F| ≤
      (T.card:ℝ)*((T.card:ℝ)-1)*e := by
  induction T using Finset.induction_on generalizing F with
  | empty => simp [expect_const,expect]
  | @insert i T out ih =>
    let G (B : Finset Y) := (1-q)*F B+q*F (insert i B)
    have hg (B : Finset Y) : 0≤G B ∧ G B≤1 := by
      dsimp [G]
      constructor
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr qu) (hf B).1) (mul_nonneg ql (hf _).1)
      · nlinarith only [mul_le_mul_of_nonneg_left (hf B).2 (sub_nonneg.mpr qu),
          mul_le_mul_of_nonneg_left (hf (insert i B)).2 ql]
    have old := ih (fun j hj => hm j (mem_insert_of_mem hj))
      (fun j hj k hk hne => hc j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hne) G hg
    have score := insertion_identity p q S M i T F (hm i (mem_insert_self ..))
    have changeBound := bounded_covariance pl pu S (mark M i) (mark_antitone anti i)
      (fun A => T∩M A) (fun _ _ sub => inter_subset_inter_left (anti sub))
      (fun B => F (insert i B)-F B) (fun B => abs_le.mpr ⟨by linarith [(hf B).2,(hf (insert i B)).1],
        by linarith [(hf B).1,(hf (insert i B)).2]⟩)
    simp_rw [count_marks] at changeBound
    rw [cov_sum] at changeBound
    have bound : ∑ j∈T, cov p S (mark M i) (mark M j)≤(T.card:ℝ)*e := by
      calc _ ≤ ∑ _j∈T, e := sum_le_sum fun j hj =>
              hc i (mem_insert_self ..) j (mem_insert_of_mem hj) (fun h => out (h ▸ hj))
           _ = _ := by simp
    have same : expect q (insert i T) F=expect q T G := avg_insert q (1-q) out F
    rw [same,card_insert_of_notMem out,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ |expect p S (fun A => F (insert i T∩M A))-expect p S (fun A => G (T∩M A))| +
          |expect p S (fun A => G (T∩M A))-expect q T G| := abs_sub_le ..
      _ ≤ 2*((T.card:ℝ)*e)+(T.card:ℝ)*((T.card:ℝ)-1)*e := by
        apply add_le_add _ old
        rw [show (expect p S (fun A => F (insert i T∩M A)) -
          expect p S (fun A => G (T∩M A)))=_ from score]
        exact changeBound.trans (by linarith)
      _ = _ := by ring

end Green51GrowingOmissionLaw

#print axioms Green51GrowingOmissionLaw.mark_event_comparison
