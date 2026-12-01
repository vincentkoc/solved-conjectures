import Green91AdaptiveQueryCylinder
import FormalConjectures.GreensOpenProblems.«91»

/-! # The literal Green 91 probability on the finite cube of nonloop edges -/

open Finset SimpleGraph MeasureTheory Green91AdaptiveQueryCylinder
open scoped Classical ENNReal NNReal

namespace Green91UniformGraphCube

noncomputable def edges (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset

theorem edges_card (n : ℕ) : (edges n).card = n.choose 2 := by
  simpa [edges] using card_edgeFinset_top_eq_card_choose_two (V := Fin n)

theorem restore {n : ℕ} (s : Finset (Sym2 (Fin n))) (hs : s ⊆ edges n) :
    (fromEdgeSet (s : Set (Sym2 (Fin n)))).edgeSet = (s : Set _) := by
  classical
  rw [edgeSet_fromEdgeSet,sdiff_eq_left]
  exact Set.disjoint_left.2 fun e he hd => not_isDiag_of_mem_edgeFinset (hs he) hd

theorem singleton (n : ℕ) (G : SimpleGraph (Fin n)) :
    (Green91.prob n (fun H => H = G)).toReal = 1 / (2:ℝ)^(n.choose 2) := by
  classical
  unfold Green91.prob
  rw [show {H : SimpleGraph (Fin n) | H = G} = {G} by rfl,binomialRandom_singleton]
  have hG : G.edgeSet.ncard ≤ n.choose 2 := by
    rw [← G.coe_edgeFinset,Set.ncard_coe_finset]
    simpa using G.card_edgeFinset_le_card_choose_two
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_pow]
  simp only [ENNReal.coe_toReal,unitInterval.coe_toNNReal,unitInterval.coe_symm_eq,
    Nat.card_fin]
  norm_num only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  rw [← pow_add, Nat.add_sub_of_le hG, one_div_pow]

theorem literal_cube (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    (Green91.prob n P).toReal =
      cube (edges n) ∅ (fun s => if P (fromEdgeSet (s : Set _)) then 1 else 0) := by
  classical
  let : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨fun G => by
    have hG : {G} = (edgeSet : SimpleGraph (Fin n) → _) ⁻¹' {G.edgeSet} := by ext; simp
    rw [hG]
    exact measurable_edgeSet (measurableSet_singleton _)⟩
  let graphs : Finset (SimpleGraph (Fin n)) := Finset.univ.filter P
  have hg : {G : SimpleGraph (Fin n) | P G} = (graphs : Set _) := by ext; simp [graphs]
  have hcount : graphs.card = ((edges n).powerset.filter fun s : Finset (Sym2 (Fin n)) =>
      P (fromEdgeSet (s : Set _))).card := by
    apply Finset.card_bij' (fun (G : SimpleGraph (Fin n)) _ => G.edgeFinset)
      (fun (s : Finset (Sym2 (Fin n))) _ => fromEdgeSet (s : Set _))
    · intro G hG
      simp only [graphs,mem_filter,mem_univ,true_and] at hG
      apply Finset.mem_filter.2
      exact ⟨Finset.mem_powerset.2 (SimpleGraph.edgeFinset_mono le_top),by simpa using hG⟩
    · intro s hs
      simpa [graphs] using (mem_filter.1 hs).2
    · intro G _; simp
    · intro s hs
      apply Finset.coe_injective
      rw [coe_edgeFinset]
      exact restore s (mem_powerset.1 (mem_filter.1 hs).1)
  let μ := SimpleGraph.binomialRandom (Fin n) ⟨1/2,by norm_num⟩
  change μ.real {G | P G} = _
  rw [hg,← MeasureTheory.sum_measureReal_singleton]
  have hS (G : SimpleGraph (Fin n)) : μ.real {G} = 1/(2:ℝ)^(n.choose 2) := singleton n G
  simp_rw [hS]
  simp only [sum_const,nsmul_eq_mul,cube,union_empty,Finset.sum_boole,edges_card]
  rw [hcount]
  ring

#print axioms literal_cube
end Green91UniformGraphCube
