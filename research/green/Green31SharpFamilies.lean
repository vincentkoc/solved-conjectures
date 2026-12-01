import Green31SharpXorProfile

/-! # Small sharp binary Sidon families -/

open Green31XorBiasProfile Green31ProfileEquality Green31EqualityGeometry
open Green31EquidistantParallelogram

namespace Green31SharpFamilies

def edge : Finset (𝔽₂ 1) := {![0],![1]}

def plane : Finset (𝔽₂ 3) := {![0,0,0],![1,1,0],![1,0,1],![0,1,1]}

theorem edge_sidon : Green31.IsBinarySidon (edge : Set (𝔽₂ 1)) := by
  have h : ∀ a ∈ edge, ∀ b ∈ edge, ∀ c ∈ edge, ∀ d ∈ edge,
      (∀ i : Fin 1, (a i).val + (b i).val = (c i).val + (d i).val) →
      (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
    set_option maxRecDepth 10000 in decide
  intro a b c d ha hb hc hd he
  exact h a ha b hb c hc d hd (congrFun he)

theorem plane_sidon : Green31.IsBinarySidon (plane : Set (𝔽₂ 3)) := by
  have h : ∀ a ∈ plane, ∀ b ∈ plane, ∀ c ∈ plane, ∀ d ∈ plane,
      (∀ i : Fin 3, (a i).val + (b i).val = (c i).val + (d i).val) →
      (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
    set_option maxRecDepth 10000 in decide
  intro a b c d ha hb hc hd he
  exact h a ha b hb c hc d hd (congrFun he)

theorem edge_shape : EdgeOrPlane edge := by
  left
  refine ⟨![0],![1],by decide,rfl,?_⟩
  unfold Equidistant
  decide

theorem plane_shape : EdgeOrPlane plane := by
  right
  refine ⟨![0,0,0],![1,1,0],![1,0,1],![0,1,1],by decide,by decide,by decide,
    by decide,by decide,by decide,rfl,by decide,?_⟩
  unfold Equidistant
  decide

theorem three_varying_coordinates {n : ℕ} {a b c d : 𝔽₂ n} (hp : a+b=c+d)
    (h₁ : hd a b=2) (h₂ : hd a c=2) (h₃ : hd a d=2) (h₄ : hd b c=2)
    (h₅ : hd b d=2) (h₆ : hd c d=2) : ∑ i, varies (a i) (b i) (c i) (d i) = 3 := by
  have h := four_coordinates a b c d hp
  omega

#print axioms edge_sidon
#print axioms plane_sidon
#print axioms three_varying_coordinates
end Green31SharpFamilies
