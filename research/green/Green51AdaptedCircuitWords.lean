import Green51AllDenseCenters

/-! # Short odd presentations after contracting the dense translations -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical Pointwise symmDiff
namespace Green51CircuitContraction
open Green51GirthFrame
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

/-- Every direction has an odd presentation with at most one more circuit letter than the rank excess. -/
theorem adapted_word {D C J Z : Finset G} (m : ShortestOddCircuit D C) (e : ℕ)
    (smallJ : J.card ≤ e) (smallZ : Z.card ≤ e) (zd : Z ⊆ D)
    (dense : J ⊆ centers D C (4 * (e + 1) + 1)) {x : G} (xd : x ∈ D)
    (mem : x ∈ Submodule.span F (C : Set G) ⊔ (Submodule.span F (J : Set G) ⊔ Submodule.span F (Z : Set G))) :
    ∃ P ⊆ J, ∃ Q ⊆ Z, ∃ S ⊆ C, Odd (S.card + Q.card) ∧ S.card ≤ e + 1 ∧
      (∑ s ∈ S, s) + ((∑ p ∈ P, p) + (∑ q ∈ Q, q)) = x := by
  classical
  obtain ⟨w, wc, v, vj, wx⟩ := Submodule.mem_sup.mp mem
  obtain ⟨u, uj, t, tz, ut⟩ := Submodule.mem_sup.mp vj
  obtain ⟨P, pj, up⟩ := subset_sum J u uj
  obtain ⟨Q, qz, tq⟩ := subset_sum Z t tz
  obtain ⟨S, sc, par, sw⟩ := parity_lift m wc (Q.card + 1)
  have pc := (card_le_card pj).trans smallJ
  have qc := (card_le_card qz).trans smallZ
  have model : (∑ s ∈ S, s) + ((∑ p ∈ P, p) + (∑ q ∈ Q, q)) = x := by rw [sw, up, tq, ut, wx]
  have row : (∑ s ∈ S, s) = P.toList.sum + (x::Q.toList).sum := by
    simp only [List.sum_cons, sum_toList]
    rw [←model]
    symm
    calc
      _ = (∑ s ∈ S, s) + ((∑ p ∈ P, p) + (∑ p ∈ P, p)) + ((∑ q ∈ Q, q) + (∑ q ∈ Q, q)) := by abel
      _ = _ := by simp only [ZModModule.add_self, add_zero]
  have weight := dense_contraction m sc P.toList (x::Q.toList) (fun z h =>
    (List.mem_cons.mp h).elim (fun eq => eq ▸ xd) (fun q => zd (qz (by simpa using q))))
    (by simpa [Nat.add_comm] using par) row (fun y hy => by
      have h := (mem_filter.mp (dense (pj (by simpa using hy)))).2
      simp only [length_toList, List.length_cons]; omega)
  simp only [List.length_cons, length_toList] at weight
  refine ⟨P, pj, Q, qz, S, sc, ?_, by omega, model⟩
  rw [Nat.odd_iff]; omega

end Green51CircuitContraction
#print axioms Green51CircuitContraction.adapted_word
