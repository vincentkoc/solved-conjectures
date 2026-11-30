import PittelRowLabels

/-! # Exact probabilities for one last-choice label -/

open scoped ENNReal
open Finset MeasureTheory ProbabilityTheory
namespace Arxiv.«2406.10319».RankCollisions

noncomputable def activeProb (n : ℕ) (p : unitInterval) : ℝ := 1-(1-(p:ℝ))^n

def labelEvent {n : ℕ} (a : Option (Fin n)) : Set (Row n) := {x | rowLabel x = a}

theorem no_choice (n : ℕ) (p : unitInterval) :
    (rowLaw n p).real (labelEvent none) = (1-(p:ℝ))^n := by
  have eq : labelEvent (n:=n) none = Set.univ ×ˢ {(fun _ : Fin n => false)} := by
    ext x
    simp only [labelEvent,Set.mem_setOf_eq,label_none,Set.mem_prod,Set.mem_univ,true_and,
      Set.mem_singleton_iff]
  rw [eq,rowLaw,measureReal_prod_prod,probReal_univ,one_mul,measureReal_def,Measure.pi_singleton]
  simp [ENNReal.toReal_pow]

theorem equal_hits {n : ℕ} (p : unitInterval) (a b : Fin n) :
    (rowLaw n p) (labelEvent (some a)) = (rowLaw n p) (labelEvent (some b)) := by
  classical
  let σ := Equiv.swap a b
  have pre : (relabel σ) ⁻¹' labelEvent (some b) = labelEvent (some a) := by
    ext x
    simpa only [labelEvent,Set.mem_preimage,Set.mem_setOf_eq,σ,Equiv.swap_apply_left] using
      relabel_label σ x a
  rw [← pre,← Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
    (relabel_preserves p σ).map_eq]

theorem choice_mass {n : ℕ} (p : unitInterval) (a : Fin n) :
    (rowLaw n p).real (labelEvent (some a)) = activeProb n p / n := by
  let μ := rowLaw n p
  have disj : Pairwise (Function.onFun Disjoint (labelEvent (n:=n))) := by
    intro a b h
    exact Set.disjoint_left.mpr (fun _ ha hb => h (ha.symm.trans hb))
  have cover : (⋃ o : Option (Fin n), labelEvent o) = Set.univ := by
    ext x; simp [labelEvent]
  have h := measureReal_iUnion_fintype (μ:=μ) disj (fun o => (labelEvent o).toFinite.measurableSet)
  rw [cover,probReal_univ,Fintype.sum_option] at h
  have eq (b : Fin n) : μ.real (labelEvent (some b)) = μ.real (labelEvent (some a)) :=
    congrArg ENNReal.toReal (equal_hits p b a)
  simp only [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hn : (0:ℝ)<n := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  apply (eq_div_iff hn.ne').mpr
  change μ.real (labelEvent (some a))*n=1-(1-(p:ℝ))^n
  change _ = μ.real (labelEvent none)+_ at h
  have hnul := no_choice n p
  change μ.real (labelEvent none) = _ at hnul
  linarith only [h,hnul]

theorem avoid_columns {n : ℕ} (p : unitInterval) (T : Finset (Fin n)) :
    (rowLaw n p).real {x | ∀ a ∈ T, rowLabel x ≠ some a} =
      1-T.card*(activeProb n p/n) := by
  let E (a : T) := labelEvent (some a.val)
  have disj : Pairwise (Function.onFun Disjoint E) := by
    intro a b h
    exact Set.disjoint_left.mpr (fun _ ha hb => h (Subtype.ext (Option.some.inj (ha.symm.trans hb))))
  have eq : {x | ∀ a ∈ T, rowLabel x ≠ some a} = (⋃ a, E a)ᶜ := by
    ext x; simp [E,labelEvent]
  rw [eq,probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
    measureReal_iUnion_fintype disj (fun _ => (Set.toFinite _).measurableSet)]
  simp only [E,choice_mass,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]

end Arxiv.«2406.10319».RankCollisions

#print axioms Arxiv.«2406.10319».RankCollisions.no_choice
#print axioms Arxiv.«2406.10319».RankCollisions.equal_hits
#print axioms Arxiv.«2406.10319».RankCollisions.choice_mass
#print axioms Arxiv.«2406.10319».RankCollisions.avoid_columns
