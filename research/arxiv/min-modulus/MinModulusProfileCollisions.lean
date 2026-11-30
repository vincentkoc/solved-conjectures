import MinModulusAnchorProfiles
import Mathlib.GroupTheory.Index

/-! # Exact collision count for distinct anchored profiles on prime moduli -/

open Finset Function
namespace Arxiv.«2607.08366».RandomValidity

def dotMap {k p : ℕ} (c : Fin k → ZMod p) : (Fin k → ZMod p) →+ ZMod p where
  toFun x := ∑ i, c i*x i
  map_zero' := by simp
  map_add' x y := by simp [mul_add,sum_add_distrib]

theorem surj_dot {k p : ℕ} [Fact p.Prime] {c : Fin k → ZMod p}
    (hc : ∃ i, c i ≠ 0) : Surjective (dotMap c) := by
  obtain ⟨i,hi⟩ := hc
  intro u
  refine ⟨fun j => if i=j then u/c i else 0,?_⟩
  change (∑ j, c j*(if i=j then u/c i else 0))=u
  simp [mul_ite]
  field_simp [hi]

theorem dot_count {k p : ℕ} [Fact p.Prime] {c : Fin k → ZMod p} (hc : ∃ i, c i ≠ 0)
    (u : ZMod p) :
    p*((univ : Finset (Fin k → ZMod p)).filter (fun x => dotMap c x=u)).card=p^k := by
  have hs := surj_dot hc
  have same (v : ZMod p) := AddMonoidHom.card_fiber_eq_of_mem_range (dotMap c) (hs v) (hs u)
  have split := card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=dotMap c) (fun _ _ => mem_univ _)
  simp_rw [same] at split
  simpa [ZMod.card,Fintype.card_fun] using split.symm

theorem collision_count {k p : ℕ} [Fact p.Prime] (hp : k+1<p) {m l : Fin k →₀ ℕ}
    (hm : m ∈ profiles k (k+1)) (hl : l ∈ profiles k (k+1)) (hne : m ≠ l) :
    p*((univ : Finset (Fin k → ZMod p)).filter (fun x => predicted m x=predicted l x)).card = p^k := by
  let c := fun i => (m i:ZMod p)-(l i:ZMod p)
  have h := dot_count (c:=c) (coefficient_diff hp hm hl hne) 0
  convert! h using 3
  apply filter_congr
  intro x _
  rw [←sub_eq_zero,predicted_sub]
  rfl

end Arxiv.«2607.08366».RandomValidity

#print axioms Arxiv.«2607.08366».RandomValidity.surj_dot
#print axioms Arxiv.«2607.08366».RandomValidity.dot_count
#print axioms Arxiv.«2607.08366».RandomValidity.collision_count
