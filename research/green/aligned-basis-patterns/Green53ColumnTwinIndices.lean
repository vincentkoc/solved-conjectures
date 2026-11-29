import Green53BalancedColumnTypes

/-! # Pairing equal columns and keeping one representative of each odd type -/

open scoped Pointwise

namespace Green53AlignedGaussianWindows
open Finset Green53AlignedBallPatterns
open scoped Classical
abbrev F := ZMod 2

abbrev halfIndex {C : Type*} (s : C → ℕ) := Σ t : C, Fin (s t/2)
abbrev remainderIndex {C : Type*} (s : C → ℕ) := Σ t : C, Fin (s t%2)
abbrev splitIndex {C : Type*} (s : C → ℕ) := halfIndex s ⊕ (halfIndex s ⊕ remainderIndex s)

theorem remainder_bound {C : Type*} [Fintype C] (s : C → ℕ) :
    Fintype.card (remainderIndex s) ≤ Fintype.card C := by
  simp only [remainderIndex,Fintype.card_sigma,Fintype.card_fin]
  calc
    _ ≤ ∑ _t:C,1 := sum_le_sum fun t _ => by omega
    _ = _ := by simp

/-- An arbitrary finite coordinate labelling can be rearranged into two
identically labelled halves and at most one extra point per label. -/
theorem twin_chart {J C : Type*} [Fintype J] [Fintype C] (f : J → C) :
    ∃ (s : C → ℕ) (e : splitIndex s ≃ J),
      (∀ a : halfIndex s, f (e (.inl a))=a.1 ∧ f (e (.inr (.inl a)))=a.1) ∧
      (∀ a : remainderIndex s, f (e (.inr (.inr a)))=a.1) := by
  classical
  let s (t : C) := Fintype.card {j : J // f j=t}
  let D (t : C) := Fin (s t/2) ⊕ (Fin (s t/2) ⊕ Fin (s t%2))
  have cards (t : C) : Fintype.card (D t)=Fintype.card {j : J // f j=t} := by
    change Fintype.card (Fin (s t/2) ⊕ (Fin (s t/2) ⊕ Fin (s t%2)))=s t
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  let into (t : C) : D t ≃ {j : J // f j=t} := Fintype.equivOfCardEq (cards t)
  let pack : splitIndex s ≃ (Σ t:C, D t) :=
    ((Equiv.refl _).sumCongr (Equiv.sigmaSumDistrib (fun t => Fin (s t/2)) (fun t => Fin (s t%2))).symm).trans
      (Equiv.sigmaSumDistrib (fun t => Fin (s t/2)) (fun t => Fin (s t/2) ⊕ Fin (s t%2))).symm
  let e := pack.trans ((Equiv.sigmaCongrRight into).trans (Equiv.sigmaFiberEquiv f))
  refine ⟨s,e,?_,?_⟩
  · rintro ⟨t,k⟩
    exact ⟨(into t (.inl k)).property,(into t (.inr (.inl k))).property⟩
  · rintro ⟨t,k⟩
    exact (into t (.inr (.inr k))).property
end Green53AlignedGaussianWindows

#print axioms Green53AlignedGaussianWindows.F
#print axioms Green53AlignedGaussianWindows.halfIndex
#print axioms Green53AlignedGaussianWindows.remainderIndex
#print axioms Green53AlignedGaussianWindows.splitIndex
#print axioms Green53AlignedGaussianWindows.remainder_bound
#print axioms Green53AlignedGaussianWindows.twin_chart
