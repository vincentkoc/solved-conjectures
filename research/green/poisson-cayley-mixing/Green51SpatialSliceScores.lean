import Green51SliceExponentialTails
import Green51EmpiricalTotalVariation

/-! # Changes of spatial representation scores under a single exchange -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers Green51UniformSliceConcentration
namespace Green51PoissonCayleyMixing
open scoped Classical Pointwise

noncomputable def score {n : ℕ} (w : Cube n→ℝ) (v : ℕ→ℝ) (A : Finset (Cube n)) : ℝ :=
  ∑ a∈univ.erase (0:Cube n),w a*v ((representatives A a).card/2)

theorem term_bound {u x y : ℝ} (wu : |u|≤1) (vx : 0≤x) (up : x≤1) (vy : 0≤y) (vp : y≤1) :
    |u*x-u*y|≤1 := by
  rw [←mul_sub,abs_mul]
  have b : |x-y|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
  simpa using mul_le_mul wu b (abs_nonneg _) (by norm_num : (0:ℝ)≤1)

theorem increment_score {n : ℕ} (w : Cube n→ℝ) (v : ℕ→ℝ) (ww : ∀ a, |w a|≤1)
    (vv : ∀ j, 0≤v j ∧ v j≤1) (T : Finset (Cube n)) (x : Cube n) :
    |score w v (insert x T)-score w v T|≤T.card := by
  classical
  let U := (univ : Finset (Cube n)).erase 0
  let B := T.image fun y => y+x
  let f (a : Cube n) := w a*v ((representatives (insert x T) a).card/2)-w a*v ((representatives T a).card/2)
  have each (a : Cube n) (ha : a∈U) : |f a|≤ (if a∈B then 1 else 0) := by
    split_ifs with hit
    · exact term_bound (ww a) (vv _).1 (vv _).2 (vv _).1 (vv _).2
    · have off : a+x∉T := by
        intro live;exact hit (mem_image.mpr ⟨a+x,live,by rw [add_assoc,ZModModule.add_self,add_zero]⟩)
      simp [f,reps_off_new_sums T x a (mem_erase.mp ha).1 off]
  unfold score
  rw [←sum_sub_distrib]
  change |∑ a∈U, f a|≤_
  calc _ ≤ ∑ a∈U,|f a| := abs_sum_le_sum_abs _ _
       _ ≤ ∑ a∈U,if a∈B then (1:ℝ) else 0 := sum_le_sum each
       _ = ((U∩B).card:ℝ) := by simp
       _ ≤ (B.card:ℝ) := by exact_mod_cast card_le_card (show U∩B⊆B from inter_subset_right)
       _ ≤ _ := by exact_mod_cast (card_image_le : B.card≤T.card)

theorem exchange_score {n : ℕ} (w : Cube n→ℝ) (v : ℕ→ℝ) (ww : ∀ a, |w a|≤1)
    (vv : ∀ j, 0≤v j ∧ v j≤1) (s : ℕ) :
    swap_bound univ s (score w v) (2*(s:ℝ)) := by
  intro T _ sz x _ y _
  have xx := increment_score w v ww vv T x
  have yy := increment_score w v ww vv T y
  have le : (T.card:ℝ)≤ s := by exact_mod_cast (show T.card≤ s by omega)
  have tri := abs_sub_le (score w v (insert x T)) (score w v T) (score w v (insert y T))
  rw [abs_sub_comm (score w v T) (score w v (insert y T))] at tri
  linarith

end Green51PoissonCayleyMixing

#print axioms Green51PoissonCayleyMixing.score
#print axioms Green51PoissonCayleyMixing.term_bound
#print axioms Green51PoissonCayleyMixing.increment_score
#print axioms Green51PoissonCayleyMixing.exchange_score
