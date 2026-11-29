import Green53SyndromeWordLift
import Mathlib.InformationTheory.Hamming

/-! # Simultaneous Hamming balance with syndrome-dependent centres -/

open scoped Pointwise

namespace Green53AlignedBallPatterns
open Finset Green53Threshold
open scoped Classical
variable {J V : Type*} [Fintype J] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

def central (n r z : ℕ) : Prop := n ≤ 2*z+r ∧ 2*z ≤ n+r

theorem spin_distance (c x : J → F) :
    ∑ j, spin (c j)*spin (x j) = (Fintype.card J:ℝ)-2*(hammingDist x c:ℝ) := by
  classical
  have bit : ∀ a : F, a=0 ∨ a=1 := by decide
  have entry (j : J) (_ : j∈(univ : Finset J)) :
      spin (c j)*spin (x j) = 1-(if x j≠c j then 2 else 0) := by
    rcases bit (c j) with u|u <;> rcases bit (x j) with v|v <;> norm_num [u,v,spin]
  rw [sum_congr rfl entry,sum_sub_distrib,←sum_filter]
  simp [hammingDist,mul_comm]

theorem mem_slab {m r : ℕ} (c : Fin m → J → F) (x : J → F) :
    x∈slab c r ↔ ∀ i, central (Fintype.card J) r (hammingDist x (c i)) := by
  classical
  simp only [slab,mem_filter,mem_univ,true_and,spin_distance,abs_le,central]
  apply forall_congr'
  intro i
  constructor
  · rintro ⟨hl,hr⟩
    constructor
    · exact_mod_cast (show (Fintype.card J:ℝ) ≤ 2*(hammingDist x (c i):ℝ)+r by linarith)
    · exact_mod_cast (show 2*(hammingDist x (c i):ℝ) ≤ Fintype.card J+r by linarith)
  · rintro ⟨a,b⟩
    have h₁ : (Fintype.card J:ℝ) ≤ 2*(hammingDist x (c i):ℝ)+r := by exact_mod_cast a
    have h₂ : 2*(hammingDist x (c i):ℝ) ≤ Fintype.card J+r := by exact_mod_cast b
    constructor <;> linarith

/-- Each parity syndrome may prescribe an entirely different list of centres. -/
theorem conditional_hamming [Fintype V] {I : Type*} [Fintype I]
    (Q : (J → F) →ₗ[F] V) (surj : Function.Surjective Q) (c : V → I → J → F) :
    2^Fintype.card J ≤ (Fintype.card J+1)^(2^Fintype.card I) *
      (univ.filter fun x : J → F => ∀ i, central (Fintype.card J)
        (Fintype.card I+Module.finrank F V) (hammingDist x (c (Q x) i))).card := by
  classical
  let s := univ.filter fun x : J → F => ∀ i, central (Fintype.card J)
    (Fintype.card I+Module.finrank F V) (hammingDist x (c (Q x) i))
  let e := Fintype.equivFin I
  have single (a : V) : (fibre Q a).card ≤ (Fintype.card J+1)^(2^Fintype.card I)*
      (s.filter fun x => Q x=a).card := by
    apply (fibre_central Q surj a (fun i => c a (e.symm i))).trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    obtain ⟨fq,ok⟩ := mem_inter.mp hx
    have row := (mem_slab _ _).1 ok
    have eq : Q x=a := (mem_filter.mp fq).2
    refine mem_filter.mpr ⟨?_,eq⟩
    refine mem_filter.mpr ⟨mem_univ x,?_⟩
    intro i
    rw [eq]; simpa only [Equiv.symm_apply_apply] using row (e i)
  have all := card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=Q) (fun j _ => mem_univ _)
  have good := card_eq_sum_card_fiberwise (s:=s) (t:=univ) (f:=Q) (fun j _ => mem_univ _)
  change _ ≤ _*s.card
  rw [good,mul_sum]
  apply (le_of_eq ?_).trans (sum_le_sum (fun a _ => single a))
  simpa [fibre,Fintype.card_fun,show Fintype.card F=2 by decide] using all
end Green53AlignedBallPatterns

#print axioms Green53AlignedBallPatterns.central
#print axioms Green53AlignedBallPatterns.spin_distance
#print axioms Green53AlignedBallPatterns.mem_slab
#print axioms Green53AlignedBallPatterns.conditional_hamming
