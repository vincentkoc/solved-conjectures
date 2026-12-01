import Erdos44NestedSidonPrefixes

/-! For each prescribed null error and unbounded set of cutoffs, one single
Sidon completion exceeds the Krückeberg coefficient at the requested rate
infinitely often. It can also realize every positive difference. -/

open Finset Filter Erdos44NestedSidonPrefixes Green39ThetaSpacingInput

namespace Erdos44VanishingSurplus

theorem completion (pnt : MangoldtLimit) {N : ℕ} (A : Finset ℕ) (sub : A⊆Icc 1 N)
    (sid : IsSidon (A:Set ℕ)) (η : ℕ → ℝ) (lim : Tendsto η atTop (nhds 0))
    (H : Set ℕ) (unb : ∀ b,∃ L∈H,b ≤ L) :
    ∃ S : Set ℕ, IsSidon S ∧ S⊆Set.Ici 1 ∧ S∩Set.Icc 1 N=(A:Set ℕ) ∧
      (∀ d : ℕ, 0<d → ∃! a : ℕ,a∈S ∧ a+d∈S) ∧
      ∀ b : ℕ,∃ L∈H,b<L ∧
        (1/Real.sqrt 2+η L)*Real.sqrt L ≤ (S∩Set.Icc 1 L).ncard := by
  classical
  let init : Stage := ⟨(N,A),sub,sid⟩
  let next (n : ℕ) (P : Stage) := (step pnt η lim H unb P (n+1) (by omega)).choose
  let F : ℕ → Stage := Nat.rec init next
  have specs (n : ℕ) := (step pnt η lim H unb (F n) (n+1) (by omega)).choose_spec
  have inc (n : ℕ) : extendsTo (F n) (F (n+1)) := (specs n).1
  have strict (n : ℕ) : (F n).val.1 < (F (n+1)).val.1 := (specs n).2.1
  have grows (n : ℕ) : n ≤ (F n).val.1 := by
    induction n with
    | zero => omega
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (strict n))
  have ss := total_sidon F inc
  refine ⟨total F,ss,?_,stage_slice F inc 0,?_,?_⟩
  · rintro x ⟨i,hx⟩
    exact (mem_Icc.mp ((F i).property.1 hx)).1
  · intro d dp
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero dp.ne'
    obtain ⟨x,hx,hxd⟩ := (specs n).2.2.2.1
    have xmem : x∈total F := ⟨n+1,hx⟩
    have dmem : x+(n+1)∈total F := ⟨n+1,hxd⟩
    refine ⟨x,⟨xmem,dmem⟩,?_⟩
    rintro y ⟨hy,hyd⟩
    rcases ss y hy x xmem _ dmem _ hyd (by omega) with h|h <;> omega
  · intro b
    let L := (F (b+1)).val.1
    refine ⟨L,(specs b).2.2.1,(grows b).trans_lt (strict b),?_⟩
    rw [stage_slice F inc (b+1),Set.ncard_coe_finset]
    exact (specs b).2.2.2.2

end Erdos44VanishingSurplus
