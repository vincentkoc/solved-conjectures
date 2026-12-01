import MoserWormGridWords

/-! Each admissible integer word traces an actual worm after rational rescaling. -/

set_option pp.fullNames true

namespace MoserWorm.RationalTests

open MoserWorm.FiniteTests

private theorem sum_succ {m : ℕ} (v : Fin m → Plane) (k : Fin m) :
    (∑ j : Fin m, if j.val < k.succ.val then v j else 0) =
      (∑ j : Fin m, if j.val < k.castSucc.val then v j else 0) + v k := by
  classical
  calc
    _ = ∑ j : Fin m, ((if j.val < k.val then v j else 0) + (if j = k then v j else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      change (if j.val < k.val + 1 then v j else 0) = _
      by_cases h : j = k
      · subst j
        simp
      · have h' : j.val ≠ k.val := fun he => h (Fin.ext he)
        by_cases hj : j.val < k.val
        · rw [if_pos (by omega),if_pos hj,if_neg h,add_zero]
        · rw [if_neg (by omega),if_neg hj,if_neg h,add_zero]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem partial_edges {m : ℕ} (p : Fin (m+1) → Plane) (j : Fin (m+1)) :
    p 0 + (∑ k : Fin m, if k.val < j.val then p k.succ-p k.castSucc else 0) = p j := by
  induction j using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [sum_succ,← add_assoc,ih]
    abel

theorem edge_norm {m : ℕ} (hm : 0 < m) {a : Word m} (ha : admissible m a) (k : Fin m) :
    ‖position a k.succ-position a k.castSucc‖ ≤ 1/(m:ℝ) := by
  let z := vertices a k.succ-vertices a k.castSucc
  have hx : (normSq z:ℝ) ≤ ((m:ℝ)+4)^2 := by exact_mod_cast ha k
  rw [← square_norm] at hx
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hz : ‖embed z‖ ≤ (m:ℝ)+4 := by nlinarith [norm_nonneg (embed z)]
  have hs : 0 ≤ scale m := by unfold scale; positivity
  rw [position,position,← smul_sub,← embed_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
  refine (mul_le_mul_of_nonneg_left hz hs).trans_eq ?_
  unfold scale
  field_simp

theorem genuine {m : ℕ} (hm : 0 < m) {A : Finset Plane} (hA : A ∈ rationalTests m) :
    A.card ≤ m+1 ∧ ∃ w ∈ Worms, (A : Set Plane) ⊆ w := by
  classical
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hA
  have had := (Finset.mem_filter.mp ha).2
  let v (k : Fin m) := position a k.succ-position a k.castSucc
  let f (t : Time) := position a 0 + polygonPath v t
  have hf : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun t u => by
    simpa [f,dist_add_left] using (polygon_lipschitz hm (v:=v) (edge_norm hm had)).dist_le_mul t u
  refine ⟨Finset.card_image_le.trans (by simp), Set.range f, ⟨f,hf,rfl⟩,?_⟩
  rintro x hx
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
  refine ⟨sample m k, ?_⟩
  simpa [f,polygon_sample hm,v] using partial_edges (position a) k

end MoserWorm.RationalTests

#print axioms MoserWorm.RationalTests.partial_edges
#print axioms MoserWorm.RationalTests.genuine
