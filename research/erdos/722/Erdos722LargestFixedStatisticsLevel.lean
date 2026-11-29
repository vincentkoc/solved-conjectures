import Erdos722ConjugacyClassStatistics
import Erdos722ParityPartitionBound

/-! # Largest common core, rank and edit level in the point-group census -/
namespace Erdos722.ConjugacyMultiplicity
open Finset ConjugacyCensus
noncomputable section

abbrev Fibre (d k s e : ℕ) := {p : Slice d // p.1.core=k ∧ axisSum p.1=s ∧ editCount p.1=e}

def forgetCost {k N s e : ℕ} (p : Fibre (k+N) k s e) : Level k N s :=
  ⟨p.1,p.2.1,p.2.2.1⟩

theorem forgetCost_injective (k N s e : ℕ) : Function.Injective (forgetCost (k:=k) (N:=N) (s:=s) (e:=e)) :=
  fun _ _ h => Subtype.ext (congrArg (fun a : Level k N s => a.1) h)

theorem critical_odd {d e : ℕ} (p : Fibre (0+d) 0 d e) :
    oddAxes (extract (forgetCost p)).1=2*e-d := by
  obtain ⟨⟨⟨k,t,u,v,w,z⟩,fit⟩,core,rank,cost⟩ := p
  dsimp at core
  subst k
  dsimp [axisSum] at rank
  simp only [editCount,Fin.sum_univ_three] at cost
  dsimp [residualAxes] at cost
  dsimp [oddAxes,extract,forgetCost]
  omega

theorem critical_bound (d e : ℕ) : Nat.card (Fibre (0+(d+1)) 0 (d+1) e)≤partitionCount d := by
  let ok : 2*(d+1)≤3*(d+1) := by omega
  let f (p : Fibre (0+(d+1)) 0 (d+1) e) : OddLevel (d+1) (2*e-(d+1)) :=
    ⟨⟨(extract (forgetCost p)).1,by simpa [residual] using (extract (forgetCost p)).2⟩,critical_odd p⟩
  apply le_trans (Nat.card_le_card_of_injective f ?_) (oddLevel_bound d _)
  intro p q eq
  apply forgetCost_injective 0 (d+1) (d+1) e
  apply (levelEquiv 0 (d+1) (d+1) ok).injective
  exact Subtype.ext (congrArg (fun a => a.1.1) eq)

theorem coarse_bound {k N s e : ℕ} (ok : 2*s≤3*N) :
    Nat.card (Fibre (k+N) k s e)≤partitionCount (residual N s) :=
  Nat.card_le_card_of_injective ((levelEquiv k N s ok) ∘ forgetCost)
    ((levelEquiv k N s ok).injective.comp (forgetCost_injective k N s e))

theorem fibre_bound (d k s e : ℕ) (hd : 0<d) : Nat.card (Fibre d k s e)≤partitionCount (d-1) := by
  by_cases empty : IsEmpty (Fibre d k s e)
  · rw [Nat.card_of_isEmpty];omega
  have p := Classical.choice (not_isEmpty_iff.mp empty)
  have fit := p.1.2
  have core := p.2.1
  dsimp only [weight] at fit
  have bound : k≤d := by omega
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le bound
  have ok := feasible (forgetCost p)
  by_cases critical : k=0 ∧ s=N
  · obtain ⟨rfl,rfl⟩ := critical
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s≠0 by omega)
    simpa using critical_bound n e
  · apply (coarse_bound ok).trans (partitionCount_mono ?_)
    dsimp [residual]
    omega

theorem maximizer (N : ℕ) :
    Nat.card (Fibre (1+N) 1 N ((2+N+1)/2))=partitionCount N := by
  let eqv : Fibre (1+N) 1 N ((2+N+1)/2) ≃ Level 1 N N := {
    toFun := forgetCost
    invFun := fun p => ⟨p.1,p.2.1,p.2.2,by simp [editCount,indexExponent,p.2.1,p.2.2]⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr eqv,level_card,if_pos (by omega)]
  simp [partitionCount,residual]

theorem greatest_level {d : ℕ} (hd : 0<d) :
    IsGreatest {n : ℕ | ∃ k s e,n=Nat.card (Fibre d k s e)} (partitionCount (d-1)) := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  constructor
  · exact ⟨1,N,(2+N+1)/2,by simpa [Nat.add_comm 1] using (maximizer N).symm⟩
  · rintro n ⟨k,s,e,rfl⟩
    exact fibre_bound _ _ _ _ hd

#print axioms critical_bound
#print axioms fibre_bound
#print axioms maximizer
#print axioms greatest_level
end
end Erdos722.ConjugacyMultiplicity
