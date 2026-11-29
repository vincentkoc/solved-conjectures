import Green53QuadraticDotProduct

/-! # Two cubic coordinates omitting one value can require unboundedly many input bits -/

open scoped Pointwise

open Finset Green53PolynomialColours
open scoped Classical
namespace Green53QuadraticProfiles

local notation "F" => ZMod 2
abbrev SwitchSpace (r : ℕ) := F × ((Fin r → F) × (Fin r → F))
def cubic_switch (r : ℕ) (p : SwitchSpace r) (i : Fin 2) : F :=
  if i=0 then p.1 else p.1 * binary_dot p.2.1 p.2.2

theorem switch_degree (r : ℕ) (i : Fin 2) : Degree 3 (fun p => cubic_switch r p i) := by
  by_cases hi : i=0
  · simp only [cubic_switch,if_pos hi]
    intro a b c x
    simp only [fwdDiff,Prod.fst_add,Prod.fst_zero,zero_add]
    abel
  · simp only [cubic_switch,if_neg hi]
    have lin : Degree 1 (fun p : SwitchSpace r => p.1) := by
      intro a x;simp [fwdDiff]
    have q := pullback_degree (dot_degree r) (LinearMap.snd F F ((Fin r → F) × (Fin r → F)))
    exact degree_mul lin q

theorem switch_range (r : ℕ) (hr : 0<r) (y : Fin 2 → F) :
    (∃ x, cubic_switch r x=y) ↔ y 0 ≠ 0 ∨ y 1=0 := by
  constructor
  · rintro ⟨⟨a,b,c⟩,rfl⟩
    by_cases h : a=0 <;> simp [cubic_switch,h]
  · intro hv
    rcases (show ∀ a : F, a=0 ∨ a=1 from by decide) (y 0) with h|h
    · have h' := hv.resolve_left (not_not.mpr h)
      refine ⟨0,?_⟩;funext i;fin_cases i <;> simp [cubic_switch,h,h']
    · let j : Fin r := ⟨0,hr⟩
      let a : Fin r → F := fun _ => y 1
      refine ⟨(1,a,Pi.single j 1),?_⟩
      funext i
      fin_cases i <;> simp [cubic_switch,h,(dot_single a j).1,a]

theorem switch_no_period (r : ℕ) (p : SwitchSpace r)
    (period : ∀ x, cubic_switch r (x+p)=cubic_switch r x) : p=0 := by
  rcases p with ⟨a,b,c⟩
  have ha : a=0 := by simpa [cubic_switch] using congrFun (period 0) 0
  subst a
  have h (v w : Fin r → F) : binary_dot (v+b) (w+c)=binary_dot v w := by
    simpa [cubic_switch] using congrFun (period (1,v,w)) 1
  obtain ⟨rfl,rfl⟩ := dot_periods b c h
  rfl

theorem switch_factor_dimension (r m : ℕ) (L : SwitchSpace r →ₗ[F] (Fin m → F))
    (g : (Fin m → F) → Fin 2 → F) (eq' : cubic_switch r=g ∘ L) : 2*r+1 ≤ m := by
  have ker : L.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ha
    exact switch_no_period r a (fun x => by rw [eq'];simp [show L a=0 from ha])
  have rk := L.finrank_range_add_finrank_ker
  rw [ker,finrank_bot,add_zero] at rk
  have le := rk ▸ Submodule.finrank_le L.range
  simp [SwitchSpace,Module.finrank_prod] at le
  omega

end Green53QuadraticProfiles

#print axioms Green53QuadraticProfiles.cubic_switch
#print axioms Green53QuadraticProfiles.switch_degree
#print axioms Green53QuadraticProfiles.switch_range
#print axioms Green53QuadraticProfiles.switch_no_period
#print axioms Green53QuadraticProfiles.switch_factor_dimension
