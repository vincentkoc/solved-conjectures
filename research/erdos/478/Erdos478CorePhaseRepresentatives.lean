import Erdos478ExceptionalMidpointValues

/-! # Keeping exactly one representative of each forced coincidence -/
namespace Erdos478.CentralWindows
open Finset
open scoped Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem core_represented (odd : p%2=1) (hp : 3<p) (i : Fin 7) :
    ∃ j∈coreKeep p,value p (.inl j)=value p (.inl i) := by
  have recover (i j : Fin 7) (den : (corePair i).2=(corePair j).2) (e : coreScaled p i=coreScaled p j) :
      value p (.inl i)=value p (.inl j) := by
    have bounds := (by decide : ∀ k : Fin 7,0<(corePair k).2 ∧ (corePair k).2≤2) j
    have nz : ((corePair j).2:ZMod p)≠0 := by
      intro h
      have dvd := (ZMod.natCast_eq_zero_iff _ _).mp h
      have := Nat.le_of_dvd bounds.1 dvd
      omega
    apply mul_left_cancel₀ nz
    exact ((congrArg (fun n : ℕ => (n:ZMod p)*value p (.inl i)) den.symm).trans (core_read odd hp i)).trans (e.trans (core_read odd hp j).symm)
  by_cases keep : i∈coreKeep p
  · exact ⟨i,keep,rfl⟩
  by_cases neg : phase p= -1
  · have k : coreKeep p={0,1,2,3} := by simp [coreKeep,neg]
    rw [k] at keep ⊢
    have cases := (by decide : ∀ i : Fin 7,i∉({0,1,2,3}:Finset (Fin 7)) → i=4 ∨ i=5 ∨ i=6) i keep
    rcases cases with rfl|rfl|rfl
    · exact ⟨1,by decide,recover _ _ rfl (show -1=phase p from neg.symm)⟩
    · exact ⟨3,by decide,recover _ _ rfl (show -1=phase p from neg.symm)⟩
    · exact ⟨2,by decide,recover _ _ rfl (by change 2= -(2*phase p);rw [neg];ring)⟩
  by_cases pos : phase p=1
  · have k : coreKeep p={0,1,2,3,5,6} := by rw [coreKeep,if_neg neg,if_pos pos]
    rw [k] at keep ⊢
    obtain rfl := (by decide : ∀ i : Fin 7,i∉({0,1,2,3,5,6}:Finset (Fin 7)) → i=4) i keep
    exact ⟨0,by decide,recover _ _ rfl (show 1=phase p from pos.symm)⟩
  · simp [coreKeep,neg,pos] at keep

#print axioms core_represented
end
end Erdos478.CentralWindows
