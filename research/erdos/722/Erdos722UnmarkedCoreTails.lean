import Erdos722SharpPointGroupMultiplicity

/-! # The common-dimension tail of uniformly counted unmarked point groups -/
namespace Erdos722.UnmarkedClassLaw
open Finset ConjugacyCensus
noncomputable section

abbrev CoreTail (d k : ℕ) := {p : Slice d // k≤p.1.core}

def dropCore (k : ℕ) (p : Parts) : Parts := {p with core:=p.core-k}
def addCore (k : ℕ) (p : Parts) : Parts := {p with core:=p.core+k}

def coreTailEquiv (d k : ℕ) (hk : k≤d) : CoreTail d k ≃ Slice (d-k) where
  toFun p := ⟨dropCore k p.1.1,by
    have fit := p.1.2;have cut := p.2
    dsimp [weight,dropCore] at fit ⊢
    omega⟩
  invFun p := ⟨⟨addCore k p.1,by
    have fit := p.2
    dsimp [weight,addCore] at fit ⊢
    omega⟩,by dsimp [addCore];omega⟩
  left_inv p := by
    obtain ⟨⟨⟨a,b,c,e,f,g⟩,fit⟩,cut⟩ := p
    apply Subtype.ext
    apply Subtype.ext
    dsimp [addCore,dropCore] at cut ⊢
    congr 1
    omega
  right_inv p := by
    obtain ⟨⟨a,b,c,e,f,g⟩,fit⟩ := p
    apply Subtype.ext;simp [addCore,dropCore]

theorem core_tail_card (d k : ℕ) : Nat.card (CoreTail d k)=
    if k≤d then Nat.card (Slice (d-k)) else 0 := by
  split_ifs with hk
  · exact Nat.card_congr (coreTailEquiv d k hk)
  · let : IsEmpty (CoreTail d k) := ⟨fun x => hk (x.2.trans (ConjugacyMultiplicity.code_core_le x.1))⟩
    exact Nat.card_of_isEmpty

#print axioms coreTailEquiv
#print axioms core_tail_card
end
end Erdos722.UnmarkedClassLaw
