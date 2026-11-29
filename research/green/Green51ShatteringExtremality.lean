import Green51ShatteredFlatDeficit

/-! # Exact density thresholds for shattering-extremal doubles -/

open Finset Green53ParityThreshold Green51DownwardDiameter
open scoped Classical Pointwise FinsetFamily symmDiff
namespace Green51Shattering

/-- Equality in the Sauer inequality for the support family, in the chosen coordinates. -/
def Extremal {n : ℕ} (D : Finset (Fin n → F)) : Prop :=
  (supports D).shatterer.card = D.card

theorem extremal_of_downward {n : ℕ} {D : Finset (Fin n → F)}
    (down : Green50Downsets.Downward D) : Extremal D := by
  classical
  have low : IsLowerSet (supports D : Set (Finset (Fin n))) := by
    intro s t sub mem
    obtain ⟨x,hx,rfl⟩ := mem_map.mp mem
    let y := (coord n).symm t
    have ys : coord n y = t := (coord n).apply_symm_apply t
    refine mem_map.mpr ⟨y, down x hx y ?_, ys⟩
    intro i nz
    have h : i ∈ coord n y := by simpa [coord_eq,Green50Sharp.supp] using nz
    rw [ys] at h
    have h' : i ∈ coord n x := sub h
    simpa [coord_eq,Green50Sharp.supp] using h'
  unfold Extremal
  rw [shatterer_eq.mpr low, supports, card_map]

theorem extremal_density_iff (n s : ℕ) (α : ℝ) :
    (∃ A : Finset (Fin n → F), α ≤ (A.dens:ℝ) ∧ Extremal (A+A) ∧
      maxCosetDim F (Fin n → F) (↑(A+A) : Set (Fin n → F)) ≤ s) ↔
    α ≤ (capacity n s:ℝ)/2^n := by
  constructor
  · rintro ⟨A, mass, ext, small⟩
    have cap : A.card ≤ capacity n s := by
      by_contra! h
      have cost := double_defect (g:=0) A (by simpa using h) small
      rw [show (supports (A+A)).shatterer.card = (A+A).card from ext] at cost
      omega
    rw [nnratCast_dens] at mass
    simp only [Fintype.card_pi, F, ZMod.card, Finset.prod_const, card_univ, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat] at mass
    exact mass.trans (div_le_div_of_nonneg_right (by exact_mod_cast cap) (by positivity))
  · intro h
    obtain ⟨A, mass, down, small⟩ := (density_iff n s α).mpr h
    exact ⟨A, mass, extremal_of_downward down, small⟩

theorem downward_witness {n : ℕ} (A : Finset (Fin n → F)) (ext : Extremal (A+A)) :
    ∃ B : Finset (Fin n → F), (A.dens:ℝ) ≤ B.dens ∧ Green50Downsets.Downward (B+B) ∧
      maxCosetDim F (Fin n → F) (↑(B+B) : Set (Fin n → F)) ≤
        maxCosetDim F (Fin n → F) (↑(A+A) : Set (Fin n → F)) := by
  exact (density_iff ..).mpr ((extremal_density_iff ..).mp ⟨A, le_rfl, ext, le_rfl⟩)

end Green51Shattering

#print axioms Green51Shattering.Extremal
#print axioms Green51Shattering.extremal_of_downward
#print axioms Green51Shattering.extremal_density_iff
#print axioms Green51Shattering.downward_witness
