import Green53QuadraticGraphDifferences

/-! # Preserving complementary binary derivatives and producing a nonlinear graph -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53CriticalPairCodimension
open scoped Classical
local notation "F" => ZMod 2
variable {X Y : Type*} [Fintype X] [AddCommGroup X] [Module F X]
    [Fintype Y] [AddCommGroup Y] [Module F Y]

theorem extend_complementary {q t : X→F} (ok : complementary q t) :
    complementary (extend_pair q) (extend_pair t) := by
  rintro ⟨u,v⟩ ne a
  rw [extension_derivative,extension_derivative]
  by_cases h : v=0
  · subst v
    have nz : u≠0 := fun eu => ne (Prod.ext eu rfl)
    simp [Fintype.card_prod,ZMod.card]
    have old := ok u nz a
    omega
  · simp [h,Fintype.card_prod,ZMod.card]; omega

theorem extend_nonadd (q : X→F) (h : q 0=0) :
    ∃ x y,extend_pair q (x+y)≠extend_pair q x+extend_pair q y := by
  refine ⟨(0,(1,0)),(0,(0,1)),?_⟩
  simp [extend_pair,h]

theorem derivative_change (e : Y≃ₗ[F] X) (q : X→F) (u : Y) (a : F) :
    derivative_count (q ∘ e) u a=derivative_count q (e u) a := by
  classical
  unfold derivative_count
  exact card_bij' (fun y _ => e y) (fun x _ => e.symm x)
    (fun y hy => mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp hy).2⟩)
    (fun x hx => mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp hx).2⟩)
    (fun _ _ => e.symm_apply_apply _) (fun _ _ => e.apply_symm_apply _)

theorem complementary_change (e : Y≃ₗ[F] X) {q t : X→F} (ok : complementary q t) :
    complementary (q ∘ e) (t ∘ e) := by
  intro u ne a
  rw [derivative_change,derivative_change,Fintype.card_congr e.toEquiv]
  exact ok _ (e.map_ne_zero_iff.mpr ne) _

theorem paired_functions (m : ℕ) : ∃ q t : Cube m→F,
    q 0=0 ∧ t 0=0 ∧ complementary q t ∧ (Even m → q=t) ∧
    (2≤ m → (∃ x y,q (x+y)≠q x+q y) ∧ (∃ x y,t (x+y)≠t x+t y)) := by
  classical
  induction m using Nat.twoStepInduction with
  | zero =>
    refine ⟨fun _ => 0,fun _ => 0,rfl,rfl,?_,fun _ => rfl,by omega⟩
    intro u ne; exact False.elim (ne (Subsingleton.elim _ _))
  | one =>
    refine ⟨fun _ => 0,fun x => x 0,rfl,rfl,?_,by intro h; exact False.elim ((by decide : ¬Even 1) h),by omega⟩
    intro u ne a
    have val : u 0=1 := by
      rcases (show ∀ z:F,z=0 ∨ z=1 from by decide) (u 0) with h|h
      · exact False.elim (ne (funext fun j => by fin_cases j; exact h))
      · exact h
    have z (x : Cube 1) : x 0+u 0+x 0=1 := by
      change x 0+u 0+x 0=1
      rw [val,add_right_comm,ZModModule.add_self,zero_add]
    rcases (show ∀ z:F,z=0 ∨ z=1 from by decide) a with h|h <;> simp [derivative_count,z,h]
  | more m ih _ =>
    obtain ⟨q,t,hq,ht,ok,eqn,_⟩ := ih
    let e : Cube (m+2)≃ₗ[F] (Cube m×(F×F)) := LinearEquiv.ofFinrankEq _ _ (by simp)
    refine ⟨extend_pair q ∘ e,extend_pair t ∘ e,by simp [extend_pair,hq],by simp [extend_pair,ht],
      complementary_change e (extend_complementary ok),?_,?_⟩
    · intro h
      rw [eqn (by rw [Nat.even_iff] at h ⊢; omega)]
    · intro _
      have pull (f : (Cube m×(F×F))→F) (bad : ∃ x y,f (x+y)≠f x+f y) :
          ∃ x y,(f ∘ e) (x+y)≠(f ∘ e) x+(f ∘ e) y := by
        obtain ⟨x,y,h⟩ := bad
        exact ⟨e.symm x,e.symm y,by simpa using h⟩
      exact ⟨pull _ (extend_nonadd q hq),pull _ (extend_nonadd t ht)⟩

end Green53CriticalPairCodimension

#print axioms Green53CriticalPairCodimension.extend_complementary
#print axioms Green53CriticalPairCodimension.extend_nonadd
#print axioms Green53CriticalPairCodimension.derivative_change
#print axioms Green53CriticalPairCodimension.complementary_change
#print axioms Green53CriticalPairCodimension.paired_functions
