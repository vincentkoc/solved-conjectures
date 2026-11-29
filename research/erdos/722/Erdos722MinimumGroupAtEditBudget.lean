import Erdos722SteinerRigidityDistance

/-! # The least point-group order at every transversal edit budget -/
namespace Erdos722.RigidityDistance
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem budget_lower (hd : 3≤d) {a b : AllFillings d} {k : ℕ}
    (maximal : Nat.card (automorphisms (design d hd a))=4^(d+1)) (budget : (changed a b).card≤k) :
    4^(d+1-3*k)≤Nat.card (automorphisms (design d hd b)) := by
  by_cases small : 3*k≤d+1
  · have limit := (group_order_edit_bound hd a b).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<64) budget))
    rw [maximal,show 64=4^3 by decide,←pow_mul] at limit
    have eq : 4^(d+1)=4^(3*k)*4^(d+1-3*k) := by rw [←pow_add];congr 1;omega
    rw [eq] at limit
    exact Nat.le_of_mul_le_mul_left limit (by positivity)
  · rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
    exact Nat.card_pos

private def tailMark (d k : ℕ) (j : Fin (d+1-3*k)) : Cube d :=
  mark (finSuccEquiv d ⟨3*k+j.val,by omega⟩)

theorem front_upper (hd : 3≤d) (k : ℕ) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    Nat.card (automorphisms (design d hd (replaceCosets g u (front hd k))))≤4^(d+1-3*k) := by
  let a := replaceCosets g u (front hd k)
  let G := motionGroup hd a
  obtain ⟨o,clear⟩ := clear_point hd
  have outside (B) (h : B∈front hd k) := clear B (front_subset hd k h)
  have early (t : G) (i : Fin (d+1)) (hi : i.val<3*k) : t.val (mark (finSuccEquiv d i))=0 := by
    obtain ⟨B,hB,mem⟩ := front_mark hd k i hi
    have pt := (coset_replacement_motion g u _ t.val).mp t.prop
    obtain ⟨_,vanish⟩ := (replacement_motions _ o outside _).mp pt
    apply (g _).symm.injective
    exact (vanish B hB _ mem).trans (map_zero _).symm
  let read (t : G) (j : Fin (d+1-3*k)) := t.val (tailMark d k j)
  have inj : Function.Injective read := by
    intro t v h
    apply restrict_injective hd a
    funext z
    let i := (finSuccEquiv d).symm z
    have slot : finSuccEquiv d i=z := (finSuccEquiv d).apply_symm_apply z
    change t.val (mark z)=v.val (mark z)
    rw [←slot]
    by_cases low : i.val<3*k
    · exact (early t i low).trans (early v i low).symm
    · let j : Fin (d+1-3*k) := ⟨i.val-3*k,by have := i.isLt;omega⟩
      have eq : tailMark d k j=mark (finSuccEquiv d i) := by
        unfold tailMark
        congr 2
        apply Fin.ext
        change 3*k+(i.val-3*k)=i.val
        omega
      rw [←eq]
      exact congrFun h j
  rw [←motion_group_order]
  have bound := Nat.card_le_card_of_injective read inj
  simpa only [Nat.card_fun,Nat.card_eq_fintype_card (α:=Fin _),Fintype.card_fin,
    show Nat.card Fibre=4 by simp [Fibre,Nat.card_eq_fintype_card]] using bound

/-- Over the whole Hamming ball of radius k in the labelled Latin choices,
the minimum full point-group order is exactly 4 to the truncated exponent d+1−3k. -/
theorem minimum_group_in_ball (hd : 3≤d) (a : AllFillings d)
    (maximal : Nat.card (automorphisms (design d hd a))=4^(d+1)) (k : ℕ) :
    IsLeast {n : ℕ | ∃ b : AllFillings d, (changed a b).card≤k ∧ Nat.card (automorphisms (design d hd b))=n}
      (4^(d+1-3*k)) := by
  obtain ⟨g,_,law⟩ := maximal_group_gauge hd a maximal
  obtain ⟨u,rfl⟩ := filling_from_gauge (pathArray d hd) a g fun t => (law t).mpr
  let b := replaceCosets g u (front hd k)
  have cap := (card_le_card (coset_changed_subset g u (front hd k))).trans (front_card hd k)
  refine ⟨⟨b,cap,le_antisymm (front_upper hd k g u) (budget_lower hd maximal cap)⟩,?_⟩
  rintro n ⟨c,hc,rfl⟩
  exact budget_lower hd maximal hc

#print axioms budget_lower
#print axioms front_upper
#print axioms minimum_group_in_ball
end
end Erdos722.RigidityDistance
