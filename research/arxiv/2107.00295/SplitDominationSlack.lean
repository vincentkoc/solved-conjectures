import SplitDominationDefect

/-! Exact excess in the two original independent-domination inequalities. -/

set_option pp.fullNames true

namespace Arxiv.«2107.00295».SplitSpectrum

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : Finset V}

theorem capacity_even {d : ℕ} (h : Even d) : 4*capacity d=(d+2)^2 := by
  obtain ⟨k,rfl⟩ := h
  unfold capacity
  rw [show (k+k+2)^2=((k+1)^2)*4 by ring,Nat.mul_div_cancel _ (by decide : 0<4)]
  ring

theorem capacity_odd {d : ℕ} (h : Odd d) : 4*capacity d=(d+1)*(d+3) := by
  obtain ⟨k,rfl⟩ := h
  unfold capacity
  have he : (2*k+1+2)^2=1+((k+1)*(k+2))*4 := by ring
  rw [he,show (1+(k+1)*(k+2)*4)/4=(k+1)*(k+2) by omega]
  ring

theorem slack_core [Nonempty V] (h : Partition G C) (hIso : 0 < G.minDegree) :
    let d := G.maxDegree
    let b := capacity d
    let n := Fintype.card V
    let i := G.indepDominationNumber
    b*i+d*(b-n)+d*n=b*n := by
  dsimp only
  rw [number_formula h hIso]
  obtain ⟨hn,hb⟩ := order_interval h hIso
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le hn)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hb
  rw [hv,hu]
  simp only [Nat.add_sub_cancel_left]
  ring

omit [DecidableEq V] in
theorem nonempty_of_minDegree (hIso : 0 < G.minDegree) : Nonempty V := by
  cases isEmpty_or_nonempty V with
  | inl he => simp at hIso
  | inr hn => exact hn

theorem even_original_slack (h : Partition G C) (hIso : 0 < G.minDegree)
    (hEven : Even G.maxDegree) :
    (G.maxDegree+2)^2*G.indepDominationNumber+
      4*G.maxDegree*(capacity G.maxDegree-Fintype.card V)=(G.maxDegree^2+4)*Fintype.card V := by
  let _ := nonempty_of_minDegree hIso
  have hs := slack_core h hIso
  dsimp only at hs
  have he := capacity_even hEven
  nlinarith only [congrArg (fun z : ℕ => 4*z) hs,
    congrArg (fun z : ℕ => z*G.indepDominationNumber) he,congrArg (fun z : ℕ => z*Fintype.card V) he]

theorem odd_original_slack (h : Partition G C) (hIso : 0 < G.minDegree)
    (hOdd : Odd G.maxDegree) :
    (G.maxDegree+1)*(G.maxDegree+3)*G.indepDominationNumber+
      4*G.maxDegree*(capacity G.maxDegree-Fintype.card V)=(G.maxDegree^2+3)*Fintype.card V := by
  let _ := nonempty_of_minDegree hIso
  have hs := slack_core h hIso
  dsimp only at hs
  have he := capacity_odd hOdd
  nlinarith only [congrArg (fun z : ℕ => 4*z) hs,
    congrArg (fun z : ℕ => z*G.indepDominationNumber) he,congrArg (fun z : ℕ => z*Fintype.card V) he]

#print axioms Arxiv.«2107.00295».SplitSpectrum.even_original_slack
#print axioms Arxiv.«2107.00295».SplitSpectrum.odd_original_slack

end Arxiv.«2107.00295».SplitSpectrum
