import SubprimeThreeRunClassification

/-! Original returns, least periods and numbers of even entries of the two published cycles. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

open TwoRun

theorem given_cycles {L : ℕ} {P : ℕ × ℕ} (h : known L P = true) :
    PositiveState P ∧ ¬Function.IsFixedPt step P ∧ Function.IsPeriodicPt step L P ∧
    (evenPlaces P L).card = 3 ∧
    ∀ j, 0 < j → j < L → ¬Function.IsPeriodicPt step j P := by
  rcases (known_iff L P).mp h with ⟨rfl,k,hk,rfl⟩ | ⟨rfl,k,hk,rfl⟩
  · have bounded : ∀ k : Fin 10,
        let P := (step^[k.val]) (127,509)
        PositiveState P ∧ ¬Function.IsFixedPt step P ∧ Function.IsPeriodicPt step 10 P ∧
        (evenPlaces P 10).card = 3 ∧
        ∀ j : Fin 10, 0 < j.val → ¬Function.IsPeriodicPt step j.val P := by
      unfold PositiveState Function.IsPeriodicPt Function.IsFixedPt
      decide +kernel
    obtain ⟨a,b,c,d,e⟩ := bounded ⟨k,hk⟩
    exact ⟨a,b,c,d,fun j hj hz => e ⟨j,hz⟩ hj⟩
  · have bounded : ∀ k : Fin 11,
        let P := (step^[k.val]) (37,199)
        PositiveState P ∧ ¬Function.IsFixedPt step P ∧ Function.IsPeriodicPt step 11 P ∧
        (evenPlaces P 11).card = 3 ∧
        ∀ j : Fin 11, 0 < j.val → ¬Function.IsPeriodicPt step j.val P := by
      unfold PositiveState Function.IsPeriodicPt Function.IsFixedPt
      decide +kernel
    obtain ⟨a,b,c,d,e⟩ := bounded ⟨k,hk⟩
    exact ⟨a,b,c,d,fun j hj hz => e ⟨j,hz⟩ hj⟩

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.given_cycles
