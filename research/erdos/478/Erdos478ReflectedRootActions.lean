import Erdos478ReflectedPairOrientations
import Mathlib.Algebra.Polynomial.Roots

/-! The image of all chosen representatives under one root-preserving embedding. -/
namespace Erdos478.ReflectedOrbit
open Equiv Finset Polynomial
noncomputable section

theorem root_action_choice {K : Type*} [Field K] {r : ℕ}
    (a : (Fin r × Bool) ↪ K) (c : K) (pair : ∀ x,a (reflect x)=c-a x)
    (σ : K →+* K) (fixed : σ c=c) (closed : ∀ x,∃ y,a y=σ (a x)) :
    ∃ b : PairChoice r,∀ i,σ (a (i,false))=a (b.1 i,b.2 i) := by
  classical
  choose f hf using closed
  have inj : Function.Injective f := by
    intro x y eq
    exact a.injective (σ.injective ((hf x).symm.trans ((congrArg a eq).trans (hf y))))
  let e : (Fin r × Bool) ↪ (Fin r × Bool) := ⟨f,inj⟩
  have comm (x) : e (reflect x)=reflect (e x) := by
    apply a.injective
    change a (f (reflect x))=a (reflect (f x))
    rw [hf,pair,pair,map_sub,fixed,hf]
  obtain ⟨b,hb⟩ := pair_orientation e comm
  exact ⟨b,fun i => (hf (i,false)).symm.trans (congrArg a (hb i))⟩

theorem pair_from_halves {K : Type*} [AddCommGroup K] {r : ℕ}
    (a : (Fin r × Bool) ↪ K) (c : K) (pair : ∀ i,a (i,true)=c-a (i,false)) :
    ∀ x,a (reflect x)=c-a x := by
  rintro ⟨i,b⟩
  cases b
  · exact pair i
  · change a (i,false)=c-a (i,true)
    rw [pair]
    abel

#print axioms root_action_choice
#print axioms pair_from_halves
end
end Erdos478.ReflectedOrbit