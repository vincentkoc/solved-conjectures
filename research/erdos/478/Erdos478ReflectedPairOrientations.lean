import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! Permutations of a finite set of labelled reflection pairs are determined by pair labels and orientations. -/
namespace Erdos478.ReflectedOrbit
open Equiv Fintype
noncomputable section

abbrev PairChoice (r : ℕ) := Perm (Fin r) × (Fin r → Bool)

def reflect {r : ℕ} (x : Fin r × Bool) : Fin r × Bool := (x.1,!x.2)

theorem choice_card (r : ℕ) : Fintype.card (PairChoice r)=2^r*r.factorial := by
  simp [PairChoice,Fintype.card_perm,Nat.mul_comm]

theorem pair_orientation {r : ℕ} (f : (Fin r × Bool) ↪ (Fin r × Bool))
    (commutes : ∀ x,f (reflect x)=reflect (f x)) :
    ∃ c : PairChoice r, ∀ i, f (i,false)=(c.1 i,c.2 i) := by
  let label (i : Fin r) := (f (i,false)).1
  have inj : Function.Injective label := by
    intro i j eq
    have same : (f (i,false)).1=(f (j,false)).1 := eq
    by_cases sign : (f (i,false)).2=(f (j,false)).2
    · exact congrArg Prod.fst (f.injective (Prod.ext same sign))
    · have opp : (f (i,false)).2= !(f (j,false)).2 := by
        cases a : (f (i,false)).2 <;> cases b : (f (j,false)).2 <;> simp_all
      have clash : f (i,false)=f (reflect (j,false)) := by
        rw [commutes]
        exact Prod.ext same opp
      have impossible := congrArg Prod.snd (f.injective clash)
      simp [reflect] at impossible
  let perm : Perm (Fin r) := Equiv.ofBijective label ((Finite.injective_iff_bijective).mp inj)
  exact ⟨(perm,fun i => (f (i,false)).2),fun _ => rfl⟩

#print axioms reflect
#print axioms choice_card
#print axioms pair_orientation
end
end Erdos478.ReflectedOrbit