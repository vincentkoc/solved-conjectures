import Green53QuadraticCoordinatePolar

/-! # A singleton fibre forcing the cost of a common difference flat and a hitting space -/

open scoped Pointwise

open Finset Green53PolynomialColours
open scoped Classical
namespace Green53CommonShiftSpace

local notation "F" => ZMod 2
abbrev PairBits (d : ℕ) := Fin d → Fin 2 → F
def pair_products {d : ℕ} (x : PairBits d) (i : Fin d) : F := x i 0 * x i 1

theorem pair_products_quadratic (d : ℕ) (i : Fin d) :
    Degree 2 (fun x : PairBits d => pair_products x i) := by
  intro a b x
  simp only [fwdDiff,pair_products,Pi.add_apply,Pi.zero_apply,zero_add]
  ring

theorem products_ones {d : ℕ} (x : PairBits d) :
    pair_products x=1 ↔ x=1 := by
  constructor
  · intro h
    funext i j
    have eq' : x i 0 * x i 1=1 := congrFun h i
    have h₁ := (show ∀ a b : F,a*b=1 → a=1 ∧ b=1 from by decide) _ _ eq'
    fin_cases j <;> first | exact h₁.1 | exact h₁.2
  · rintro rfl
    funext i; simp [pair_products]

theorem common_direction_trivial {d : ℕ} (W : Submodule F (PairBits d)) (a : PairBits d)
    (hits : ∀ w ∈ W, ∃ x, pair_products x=1 ∧ pair_products (x+(a+w))=1) :
    W=⊥ ∧ a=0 := by
  have zero (w : PairBits d) (hw : w ∈ W) : a+w=0 := by
    obtain ⟨x,h,k⟩ := hits w hw
    have he : x+(a+w)=x := ((products_ones _).mp k).trans ((products_ones _).mp h).symm
    exact add_eq_left.mp he
  have ha : a=0 := by simpa using zero 0 W.zero_mem
  refine ⟨eq_bot_iff.mpr (fun w hw => ?_),ha⟩
  exact (show w=0 by simpa [ha] using zero w hw)

theorem hitting_space_full {d : ℕ} (T : Submodule F (PairBits d))
    (hit : ∀ x, ∃ t ∈ T, pair_products (x+t)=1) : T=⊤ := by
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨t,ht,good⟩ := hit (1-x)
  have he := (products_ones _).mp good
  have eq' : t=x := by rwa [sub_add_eq_add_sub,sub_eq_iff_eq_add,add_right_inj] at he
  exact eq' ▸ ht

end Green53CommonShiftSpace

#print axioms Green53CommonShiftSpace.pair_products
#print axioms Green53CommonShiftSpace.pair_products_quadratic
#print axioms Green53CommonShiftSpace.products_ones
#print axioms Green53CommonShiftSpace.common_direction_trivial
#print axioms Green53CommonShiftSpace.hitting_space_full
