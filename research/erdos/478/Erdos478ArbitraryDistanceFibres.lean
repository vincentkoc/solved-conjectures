import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Endpoint fibres for arbitrary distances between factorial observations -/
namespace Erdos478.SpacedPhases
open Finset Polynomial
noncomputable section

/-- Fixing both factorial residues at a positive distance leaves at most that many starting indices. -/
theorem endpoint_fibre {p l : ℕ} (hp : p.Prime) (hl : 0 < l)
    (J : Finset ℕ) (inside : ∀ n∈J,n<p) (a c : ℕ) :
    (J.filter fun n => n.factorial%p=a ∧ (n+l).factorial%p=c).card≤l := by
  let _ : Fact p.Prime := ⟨hp⟩
  classical
  let F := descPochhammer (ZMod p) l - C ((c:ZMod p)/(a:ZMod p))
  have deg : F.natDegree=l := by simp only [F,natDegree_sub_C,descPochhammer_natDegree]
  have ne : F≠0 := by intro e;rw [e,natDegree_zero] at deg;omega
  let S := J.filter fun n => n.factorial%p=a ∧ (n+l).factorial%p=c
  let index (n : ℕ) : ZMod p := (n+l:ℕ)
  have maps (n : ℕ) (hn : n∈S) : index n∈F.roots.toFinset := by
    obtain ⟨hnJ,hna,hnc⟩ := mem_filter.mp hn
    have eqv (z v : ℕ) (e : z%p=v) : (z:ZMod p)=v := by
      rw [←e,ZMod.natCast_mod]
    have ha := eqv _ _ hna
    have hc := eqv _ _ hnc
    have nz : (n.factorial:ZMod p)≠0 := by
      rw [Ne,CharP.cast_eq_zero_iff (ZMod p) p]
      exact fun key => (Nat.not_le_of_gt (inside n hnJ)) (hp.dvd_factorial.mp key)
    have prod := congrArg (fun t : ℕ => (t:ZMod p))
      (Nat.factorial_mul_descFactorial (show l≤n+l by omega))
    rw [Nat.add_sub_cancel,Nat.cast_mul] at prod
    apply Multiset.mem_toFinset.mpr ((mem_roots ne).mpr ?_)
    change F.eval ((n+l:ℕ):ZMod p)=0
    dsimp only [F]
    rw [eval_sub,eval_C,descPochhammer_eval_eq_descFactorial,←ha,←hc,sub_eq_zero]
    exact (eq_div_iff nz).mpr ((mul_comm ..).trans prod)
  have inj : Set.InjOn index (S:Set ℕ) := by
    intro i hi j hj e
    change ((i+l:ℕ):ZMod p)=((j+l:ℕ):ZMod p) at e
    push_cast at e
    have eq := congrArg ZMod.val (add_right_cancel e)
    simpa only [ZMod.val_natCast_of_lt (inside i (mem_filter.mp hi).1),
      ZMod.val_natCast_of_lt (inside j (mem_filter.mp hj).1)] using eq
  exact (card_le_card_of_injOn index maps inj).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' F).trans_eq deg))

#print axioms endpoint_fibre
end
end Erdos478.SpacedPhases
