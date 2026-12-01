import Green31FibreEquality
import Green31XorBiasProfile

/-! # Realized distances and orientation saturation at equality -/

open Green31XorOrientations Green31XorBiasProfile Green31FibreEquality

namespace Green31ProfileEquality

variable {n : ℕ}

def hd (a b : 𝔽₂ n) := (support (a+b)).card

theorem equality_data {S : Finset (𝔽₂ n)} (hS : Green31.IsBinarySidon (S : Set (𝔽₂ n)))
    (hs : 2 ≤ S.card) :
    let m := S.card*(S.card-1)
    (m:ℝ) * Real.exp (-(Real.log 2)*(totalDistance S:ℝ)/m) = (xors S).card ↔
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ c ∈ S, ∀ d ∈ S, c ≠ d → hd a b = hd c d) ∧
      ∀ u ∈ xors S, Function.Surjective (orientation S u) := by
  let E := xors S
  have hpos (u : 𝔽₂ n) (hu : u ∈ E) : 0 < (fibre S u).card := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.1 hu
    exact Finset.card_pos.2 ⟨p,Finset.mem_filter.2 ⟨hp,rfl⟩⟩
  have h := equality_iff E (fun u => (fibre S u).card) (fun u => (support u).card)
    (Nat.mul_pos (by omega) (by omega)) (fibre_mass S) (fibre_distance S) hpos (fun u _ => capacity hS u)
  refine h.trans ?_
  have hmem {a b : 𝔽₂ n} (ha : a ∈ S) (hb : b ∈ S) (hne : a≠b) : a+b ∈ E :=
    Finset.mem_image.2 ⟨(a,b),Finset.mem_offDiag.2 ⟨ha,hb,hne⟩,rfl⟩
  constructor
  · rintro ⟨hd',hcap⟩
    exact ⟨fun a ha b hb hab c hc d hd hcd => hd' _ (hmem ha hb hab) _ (hmem hc hd hcd),
      fun u hu => (saturated hS u).1 (hcap u hu)⟩
  · rintro ⟨hd',hcap⟩
    refine ⟨?_,fun u hu => (saturated hS u).2 (hcap u hu)⟩
    intro u hu w hw
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨⟨c,d⟩,hcd,rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨ha,hb,hne⟩ := Finset.mem_offDiag.1 hab
    obtain ⟨hc,hd,hne'⟩ := Finset.mem_offDiag.1 hcd
    exact hd' a ha b hb hne c hc d hd hne'

#print axioms equality_data
end Green31ProfileEquality
