import Erdos722SteinerUnmarkedPointGroups

/-! # Fixed core and rank among the unmarked Steiner point-group classes -/

namespace Erdos722.ConjugacyMultiplicity
open ConjugacyCensus
noncomputable section

/-- Ordered axis gaps and the remaining relation dimension, after removing the compulsory part. -/
structure Partition where
  minimum : ℕ
  middleGap : ℕ
  upperGap : ℕ
  relation : ℕ
  deriving DecidableEq

def mass (q : Partition) := 3*q.minimum+2*q.middleGap+q.upperGap+3*q.relation
def axisSum (p : Parts) := 3*p.minimum+2*p.middleGap+p.upperGap+3*p.relation

abbrev Partitions (s : ℕ) := {q : Partition // mass q=s}
abbrev Level (k N s : ℕ) := {p : Slice (k+N) // p.val.core=k ∧ axisSum p.val=s}

def residual (N s : ℕ) := s-3*(s-N)

theorem feasible {k N s : ℕ} (p : Level k N s) : 2*s≤3*N := by
  obtain ⟨⟨⟨k',t,u,v,w,h⟩,fit⟩,core,rank⟩ := p
  dsimp [weight,axisSum] at fit core rank
  omega

def extract {k N s : ℕ} (p : Level k N s) : Partitions (residual N s) := by
  refine ⟨⟨p.1.1.minimum,p.1.1.middleGap,p.1.1.upperGap,p.1.1.relation-(s-N)⟩,?_⟩
  obtain ⟨⟨⟨k',t,u,v,w,h⟩,fit⟩,core,rank⟩ := p
  dsimp [weight,axisSum] at fit core rank
  dsimp [mass,residual]
  omega

def assemble (k N s : ℕ) (ok : 2*s≤3*N) (q : Partitions (residual N s)) : Level k N s := by
  obtain ⟨⟨u,v,w,h⟩,fit⟩ := q
  refine ⟨⟨⟨k,(N-s)+h,u,v,w,(s-N)+h⟩,?_⟩,rfl,?_⟩
  all_goals dsimp [mass,residual] at fit
  · dsimp [weight];omega
  · dsimp [axisSum];omega

theorem assemble_extract {k N s : ℕ} (ok : 2*s≤3*N) (p : Level k N s) :
    assemble k N s ok (extract p)=p := by
  obtain ⟨⟨⟨k',t,u,v,w,h⟩,fit⟩,core,rank⟩ := p
  apply Subtype.ext
  apply Subtype.ext
  dsimp [extract,assemble]
  dsimp [weight,axisSum] at fit core rank
  congr 1 <;> omega

theorem extract_assemble (k N s : ℕ) (ok : 2*s≤3*N) (q : Partitions (residual N s)) :
    extract (assemble k N s ok q)=q := by
  obtain ⟨⟨u,v,w,h⟩,fit⟩ := q
  apply Subtype.ext
  dsimp [extract,assemble]
  congr 1
  omega

/-- The fixed rank level depends on the unused ambient dimension only through the residual. -/
def levelEquiv (k N s : ℕ) (ok : 2*s≤3*N) : Level k N s ≃ Partitions (residual N s) where
  toFun := extract
  invFun := assemble k N s ok
  left_inv := assemble_extract ok
  right_inv := extract_assemble k N s ok

theorem level_card (k N s : ℕ) : Nat.card (Level k N s)=
    if 2*s≤3*N then Nat.card (Partitions (residual N s)) else 0 := by
  split_ifs with ok
  · exact Nat.card_congr (levelEquiv k N s ok)
  · let : IsEmpty (Level k N s) := ⟨fun p => ok (feasible p)⟩
    exact Nat.card_of_isEmpty

#print axioms feasible
#print axioms levelEquiv
#print axioms level_card
end
end Erdos722.ConjugacyMultiplicity
