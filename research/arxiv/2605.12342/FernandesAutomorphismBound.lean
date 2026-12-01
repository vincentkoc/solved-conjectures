import FernandesDiagonalGraphs
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.GroupAction.Quotient

/-! The image of a transposition lies among permutations returning a chosen point in two steps. -/

set_option pp.fullNames true

namespace Arxiv.«2605.12342».GeneratingPairs

open Equiv Equiv.Perm MulAction

abbrev ShortOrbit (n : ℕ) := {p : Sym (n+1) // p (p 0)=0}
abbrev PointedFix (n : ℕ) := Σ p : Sym n, fixedBy (Fin n) p

theorem pointed_count {n : ℕ} [NeZero n] : Nat.card (PointedFix n)=Nat.card (Sym n) := by
  let _ : IsPretransitive (Sym n) (Fin n) := ⟨fun x y => ⟨swap x y,swap_apply_left x y⟩⟩
  let _ : Subsingleton (orbitRel.Quotient (Sym n) (Fin n)) :=
    (pretransitive_iff_subsingleton_quotient (Sym n) (Fin n)).mp inferInstance
  have he := Nat.card_congr (sigmaFixedByEquivOrbitsProdGroup (Sym n) (Fin n))
  simpa [Nat.card_prod,Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩] using he

def shortModel {n : ℕ} : Sym n ⊕ PointedFix n → ShortOrbit n
  | .inl p => ⟨decomposeFin.symm (0,p),by simp⟩
  | .inr ⟨p,⟨i,hi⟩⟩ => ⟨decomposeFin.symm (i.succ,p),by
      change p i=i at hi
      simp [decomposeFin_symm_apply_succ,hi]⟩

theorem shortModel_surjective {n : ℕ} : Function.Surjective (shortModel (n:=n)) := by
  rintro ⟨s,hs⟩
  obtain ⟨⟨a,p⟩,rfl⟩ := decomposeFin.symm.surjective s
  cases a using Fin.cases with
  | zero => exact ⟨.inl p,rfl⟩
  | succ i =>
    rw [decomposeFin_symm_apply_zero,decomposeFin_symm_apply_succ,swap_apply_eq_iff,
      swap_apply_left] at hs
    exact ⟨.inr ⟨p,⟨i,Fin.succ_injective _ hs⟩⟩,rfl⟩

theorem short_count_le {n : ℕ} [NeZero n] : Nat.card (ShortOrbit n)≤2*Nat.card (Sym n) := by
  have he := Nat.card_le_card_of_surjective shortModel (shortModel_surjective (n:=n))
  rw [Nat.card_sum,pointed_count] at he
  omega

theorem automorphism_bound (n : ℕ) [NeZero n] :
    Nat.card (Sym (n+1) ≃* Sym (n+1))≤2*Nat.card (Sym (n+1))*Nat.card (Sym n) := by
  let c := finRotate (n+1)
  let t := swap 0 (c 0)
  have hg : generates c t := closure_cycle_adjacent_swap (isCycle_finRotate_of_le (by
    have := NeZero.pos n; omega)) (support_finRotate_of_le (by have := NeZero.pos n; omega)) 0
  have ht : t*t=1 := swap_mul_self 0 (c 0)
  let f : (Sym (n+1) ≃* Sym (n+1)) → Sym (n+1) × ShortOrbit n := fun e =>
    ⟨e c,⟨e t,by
      have he : e t * e t=1 := by rw [← map_mul,ht,map_one]
      exact congrArg (fun p : Sym (n+1) => p 0) he⟩⟩
  have hf : Function.Injective f := fun e g he => aut_ext_pair hg
    (congrArg Prod.fst he) (congrArg (fun p => p.2.val) he)
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod] at hc
  calc
    _ ≤ Nat.card (Sym (n+1))*Nat.card (ShortOrbit n) := hc
    _ ≤ Nat.card (Sym (n+1))*(2*Nat.card (Sym n)) := Nat.mul_le_mul_left _ short_count_le
    _ = _ := by ring

#print axioms Arxiv.«2605.12342».GeneratingPairs.pointed_count
#print axioms Arxiv.«2605.12342».GeneratingPairs.automorphism_bound

end Arxiv.«2605.12342».GeneratingPairs
