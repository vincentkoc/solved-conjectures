import Green12CommonProfileMass
import Green12CommonProductMean

/-! # Four triple-neighborhood sizes on independent five-point samples -/

namespace Green12RootedTripleMarginals

open Finset Green12CommonProfileMass Green12CommonProductMean

def row (j : Fin 5) (i : Fin 3) : Fin 5 := j-Fin.castAdd 2 i

def triple {α : Type*} (j : Fin 5) (v : Fin 5 → α) : Fin 3 → α := fun i => v (row j i)

def split {α : Type*} (j : Fin 5) : (Fin 5 → α) ≃ (Fin 3 → α) × (Fin 2 → α) :=
  (show (Fin 5 → α) ≃ (Fin 5 → α) from
    { toFun := fun v i => v (j-i)
      invFun := fun v i => v (j-i)
      left_inv := fun v => funext fun i => by simp
      right_inv := fun v => funext fun i => by simp }).trans (Fin.appendEquiv 3 2).symm

theorem marginal {α : Type*} [Fintype α] (j : Fin 5) (f : (Fin 3 → α) → ℝ) :
    ∑ v : Fin 5 → α, f (triple j v) = (Fintype.card α:ℝ)^2 * ∑ t, f t := by
  let e := split (α:=α) j
  change (∑ v, (fun t : (Fin 3 → α) × (Fin 2 → α) => f t.1) (e v)) = _
  rw [e.sum_comp (fun t : (Fin 3 → α) × (Fin 2 → α) => f t.1),Fintype.sum_prod_type]
  simp [← mul_sum]

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G)

def choices (v : Fin 5 → A) : Finset (Fin 4 → G) :=
  Fintype.piFinset fun j : Fin 4 => shifts A (triple j.succ v)

/-- Product lower bound on the number of independent completions of a five-star. -/
theorem completion_bound : A.card^17 ≤
    (∑ v : Fin 5 → A, (choices A v).card)*(realized A).card^4 := by
  classical
  by_cases empty : A=∅
  · simp [empty]
  have hi := Finset.nonempty_iff_ne_empty.mpr empty
  let _ : Nonempty A := hi.to_subtype
  let R (j : Fin 4) (v : Fin 5 → A) : ℝ := (shifts A (triple j.succ v)).card
  have rp (j v) : 0 < R j v := by dsimp [R]; exact_mod_cast shifts_pos A (triple j.succ v)
  let f (i : Fin 5) (v : Fin 5 → A) : ℝ :=
    Fin.cases ((choices A v).card:ℝ) (fun j : Fin 4 => (R j v)⁻¹) i
  have prodR (v : Fin 5 → A) : ((choices A v).card:ℝ) = ∏ j, R j v := by
    simp [R,choices,Fintype.card_piFinset]
  have fp (i v) : 0 < f i v := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change 0 < ((choices A v).card:ℝ)
      rw [prodR]; exact prod_pos (fun j _ => rp j v)
    · exact inv_pos.mpr (rp j v)
  have one (v : Fin 5 → A) : ∏ i, f i v = 1 := by
    rw [Fin.prod_univ_succ]
    change ((choices A v).card:ℝ) * ∏ j, (R j v)⁻¹ = 1
    rw [prodR,prod_inv_distrib,mul_inv_cancel₀ (prod_pos (fun j _ => rp j v)).ne']
  have h := product_of_sums f fp one
  rw [Fin.prod_univ_succ] at h
  have per (j : Fin 4) : (∑ v : Fin 5 → A, f j.succ v) = (A.card:ℝ)^2*(realized A).card := by
    change (∑ v : Fin 5 → A, (((shifts A (triple j.succ v)).card:ℝ)⁻¹)) = _
    rw [marginal j.succ (fun t => (((shifts A t).card:ℝ)⁻¹)),reciprocal_shifts]
    simp
  simp only [per,prod_const,Fintype.card_fin,card_univ,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow] at h
  change ((A.card:ℝ)^5)^5 ≤ (∑ v : Fin 5 → A, ((choices A v).card:ℝ))*((A.card:ℝ)^2*(realized A).card)^4 at h
  have hp : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr hi
  have reduced : (A.card:ℝ)^17 ≤ (∑ v : Fin 5 → A, ((choices A v).card:ℝ))*((realized A).card:ℝ)^4 := by
    apply le_of_mul_le_mul_left (a:=(A.card:ℝ)^8) _ (pow_pos hp _)
    calc
      _ = ((A.card:ℝ)^5)^5 := by ring
      _ ≤ _ := h
      _ = _ := by ring
  exact_mod_cast reduced

end Green12RootedTripleMarginals

#print axioms Green12RootedTripleMarginals.row
#print axioms Green12RootedTripleMarginals.triple
#print axioms Green12RootedTripleMarginals.split
#print axioms Green12RootedTripleMarginals.marginal
#print axioms Green12RootedTripleMarginals.choices
#print axioms Green12RootedTripleMarginals.completion_bound
