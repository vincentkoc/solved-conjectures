import Erdos478UniformQuotientLaw

/-! A uniform average conditioned on a finite group fibre. -/
namespace Erdos478.ParityResolved
open Finset FrobeniusCounts Function
open scoped Classical
noncomputable section

theorem uniform_equivalence {U V : Type*} [Fintype U] [Fintype V] (e : U ≃ V) (w : V → ℝ) :
    uniform U (fun x ↦ w (e x))=uniform V w := by
  change (∑ x : U,w (e x))/(Fintype.card U : ℝ)=(∑ y : V,w y)/_
  rw [e.sum_comp,Fintype.card_congr e]

theorem conditioned_uniform {G : Type*} [Fintype G] (P : G → Prop) (w : G → ℝ) :
    uniform G (fun x ↦ if P x then w x else 0)/
      uniform G (fun x ↦ if P x then 1 else 0)=uniform {x : G // P x} (fun x ↦ w x.val) := by
  let S := (univ : Finset G).filter P
  have sums : (∑ x : G,if P x then w x else 0)=∑ x : {x : G // P x},w x.val := by
    rw [←sum_filter,sum_subtype (p:=P) S (by simp [S]) w]
  change ((∑ x : G,if P x then w x else 0)/(Fintype.card G:ℝ))/
    ((∑ x : G,if P x then (1:ℝ) else 0)/(Fintype.card G:ℝ))=_
  by_cases h : IsEmpty G
  · let := h
    simp [uniform]
  · have : Nonempty G := not_isEmpty_iff.mp h
    rw [sums,sum_boole,div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card G:ℝ)≠0)]
    simp [uniform,Fintype.card_subtype]

variable {G B : Type*} [Group G] [Group B]

def sideFiber (χ : G →* B) (u : G) : χ.ker ≃ {g : G // χ g=χ u} where
  toFun k := ⟨k.val*u,by rw [map_mul,show χ k.val=1 from k.prop,one_mul]⟩
  invFun g := ⟨g.val*u⁻¹,by change χ (g.val*u⁻¹)=1;rw [map_mul,map_inv,g.prop,mul_inv_cancel]⟩
  left_inv k := Subtype.ext (mul_inv_cancel_right _ _)
  right_inv g := Subtype.ext (inv_mul_cancel_right _ _)

theorem kernel_mean [Fintype G] (χ : G →* B) (u : G) (w : G → ℝ) :
    uniform G (fun g ↦ if χ g=χ u then w g else 0)/
      uniform G (fun g ↦ if χ g=χ u then 1 else 0)=uniform χ.ker (fun k ↦ w (k.val*u)) := by
  rw [conditioned_uniform]
  exact (uniform_equivalence (sideFiber χ u) (fun g ↦ w g.val)).symm

#print axioms uniform_equivalence
#print axioms conditioned_uniform
#print axioms sideFiber
#print axioms kernel_mean
end
end Erdos478.ParityResolved
