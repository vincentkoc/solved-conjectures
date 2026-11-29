import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Insertion and deletion counts between two finite families -/

open Finset
open scoped Classical
namespace Green51OrbitPopulations

variable {α : Type} [DecidableEq α] [Fintype α]

noncomputable def upwards (A : Finset α) (Q : Finset (Finset α)) :=
  univ.filter (fun x => x∉A ∧ insert x A∈Q)

noncomputable def downwards (B : Finset α) (P : Finset (Finset α)) :=
  B.filter (fun x => B.erase x∈P)

theorem total_incidence (P Q : Finset (Finset α)) :
    (∑A∈P,(upwards A Q).card)=∑B∈Q,(downwards B P).card := by
  classical
  have fixed (x : α) :
      (P.filter (fun A => x∉A ∧ insert x A∈Q)).card=(Q.filter (fun B => x∈B ∧ B.erase x∈P)).card := by
    apply card_bij (fun A _ => insert x A)
    · intro A ha
      obtain ⟨hp,fresh,hq⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hq,mem_insert_self ..,by simpa [erase_insert fresh] using hp⟩
    · intro A ha B hb eq
      have eq' := congrArg (fun S : Finset α => S.erase x) eq
      simpa only [erase_insert (mem_filter.mp ha).2.1,erase_insert (mem_filter.mp hb).2.1] using eq'
    · intro B hb
      obtain ⟨hq,hx,hp⟩ := mem_filter.mp hb
      have back := insert_erase hx
      exact ⟨_,mem_filter.mpr ⟨hp,notMem_erase _ _,back.symm ▸ hq⟩,back⟩
  have count {β : Type} (s : Finset β) (p : β → Prop) [DecidablePred p] :
      (s.filter p).card=∑i∈s,if p i then 1 else 0 := by
    simp only [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  have down (B : Finset α) : downwards B P=univ.filter (fun x => x∈B ∧ B.erase x∈P) := by
    ext x;simp [downwards]
  calc
    _ = ∑x : α,∑A∈P,if x∉A ∧ insert x A∈Q then 1 else 0 := by
      rw [sum_comm];exact sum_congr rfl (fun A _ => count _ _)
    _ = ∑x : α,∑B∈Q,if x∈B ∧ B.erase x∈P then 1 else 0 := by
      apply sum_congr rfl;intro x _;rw [←count,←count,fixed]
    _ = _ := by
      rw [sum_comm];apply sum_congr rfl;intro B _;rw [down,count]

theorem incidence_uniform (P Q : Finset (Finset α)) (up down : ℕ)
    (u : ∀A∈P,(upwards A Q).card=up) (v : ∀B∈Q,(downwards B P).card=down) :
    P.card*up=Q.card*down := by
  have h := total_incidence P Q
  rw [sum_congr rfl u,sum_congr rfl v] at h
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using h

end Green51OrbitPopulations
#print axioms Green51OrbitPopulations.incidence_uniform
