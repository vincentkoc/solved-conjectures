import BondySaturatedComponents
import BondyDiracPathThreshold

/-! Recover spanning paths unconditionally from Dirac's theorem at saturated separators. -/

open SimpleGraph Finset

namespace Arxiv.«2606.03696».SeparatorCycles

universe u

/-- The classical finite Dirac cycle theorem at the universe of the vertices. -/
def DiracCycles : Prop :=
  ∀ (T : Type u) [Fintype T] [DecidableEq T] (F : SimpleGraph T) [DecidableRel F.Adj],
    3 ≤ Fintype.card T → (∀ z, (Fintype.card T + 1) / 2 ≤ F.degree z) →
    ∃ z, ∃ w : F.Walk z z, w.IsHamiltonianCycle

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem traceable_at_saturated_cut (D : DiracCycles.{u}) {k : ℕ} (S : Finset V) (hS : S.card = k)
    (sat : Nat.card (G.induce ((S:Set V)ᶜ)).ConnectedComponent = k)
    (bound : ((Fintype.card V:ℝ)+k*(k-1))/(k+1) ≤ G.minDegree) : TraceablePieces G S := by
  classical
  intro c
  let H := G.induce ((S:Set V)ᶜ)
  let K := H.induce c.supp
  obtain ⟨x,hx⟩ := c.nonempty_supp
  have : Nonempty c.supp := ⟨⟨x,hx⟩⟩
  apply traceable_from_cone K (fun F _ => D _ F)
  intro z
  rw [Set.fintypeCard_eq_ncard]
  exact saturated_component_dirac G S hS sat bound c z

theorem source_type : (type_of% @Arxiv.«2606.03696».bondy_conjecture) =
    (∀ (k : ℕ), 1 ≤ k → ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], IsKConnected G k →
      ((Fintype.card V:ℝ)+k*(k-1))/(k+1) ≤ G.minDegree →
      ∀ (a : V) (C : G.Walk a a), C.IsCycle → C.length = G.circumference →
      ∀ (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v), P.IsPath →
        P.support.length + 1 ≤ k) := rfl

#print axioms Arxiv.«2606.03696».SeparatorCycles.traceable_at_saturated_cut
#print axioms Arxiv.«2606.03696».SeparatorCycles.source_type

end Arxiv.«2606.03696».SeparatorCycles
