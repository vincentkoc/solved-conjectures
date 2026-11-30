import Green51PhysicalMultiplicityReference
import Green51LogCountTightness

/-! # Transferring logarithmic thresholds to the distinct flats in the original sumset -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Filter Finset Real Green53BasisHoles Green51FixedCodimensionFlats Green51OmissionHyperplaneWindow
open scoped Classical Topology

noncomputable def tail (n r : ℕ) (p u : ℝ) := prob p (univ : Finset (Cube (n+2))) (fun A =>
  u< log (1+(contained r A:ℝ)))

theorem tail_bounds (n r : ℕ) (p : Set.Icc (0:ℝ) 1) (u t : ℝ) :
    tailRef n r p (u+t)-failure n r p t≤ tail n r p u ∧
    tail n r p u≤ tailRef n r p (u-t)+failure n r p t := by
  let Z := fun A : Finset (Cube (n+2)) => log (1+(contained r A:ℝ))
  let M := fun A : Finset (Cube (n+2)) => log (max 1 (graphMean (n+2-r) r (vacancies A)))
  let E := fun A => t≤|Z A-M A|
  have aux (P Q : Finset (Cube (n+2)) → Prop) (h : ∀ A,P A → Q A ∨ E A) :
      prob (p:ℝ) univ P≤ prob p univ Q+prob p univ E :=
    (prob_mono p.2.1 p.2.2 univ (fun A _ hA => h A hA)).trans (prob_union p.2.1 p.2.2 univ Q E)
  have l := aux (fun A => u+t< M A) (fun A => u< Z A) (fun A h => by
    by_cases e : E A
    · exact Or.inr e
    · exact Or.inl (by have b := (abs_lt.mp (lt_of_not_ge e)).1;linarith))
  have h := aux (fun A => u< Z A) (fun A => u-t< M A) (fun A h => by
    by_cases e : E A
    · exact Or.inr e
    · exact Or.inl (by have b := (abs_lt.mp (lt_of_not_ge e)).2;linarith))
  exact ⟨sub_le_iff_le_add.mpr l,h⟩

theorem fourth_scale {r : ℕ} (hr : 0< r) :
    Tendsto (fun n => sqrt (sqrt (flatTarget r n))) atTop atTop ∧
    Tendsto (fun n => sqrt (sqrt (flatTarget r n))/sqrt (flatTarget r n)) atTop (𝓝 0) := by
  have g := tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp (target_grows hr))
  refine ⟨g,?_⟩
  have h : Tendsto (fun n => 1/sqrt (sqrt (flatTarget r n))) atTop (𝓝 0) := tendsto_const_nhds.div_atTop g
  apply h.congr'
  apply Eventually.of_forall
  intro n
  have pos := sqrt_pos.mpr (sqrt_pos.mpr (target_pos hr n))
  have nn := sq_sqrt (sqrt_nonneg (flatTarget r n))
  field_simp [pos.ne',(sqrt_pos.mpr (target_pos hr n)).ne']
  nlinarith only [nn]

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.tail_bounds
#print axioms Green51FlatMultiplicityLaw.fourth_scale
