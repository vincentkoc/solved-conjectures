import Green51IndependentRowWeights
import Green51BinomialSliceMixture
import Mathlib.Combinatorics.SetFamily.LYM

/-! # Uniform fixed-size densities and their exact binomial mixture -/

open scoped Pointwise

namespace Green51PoissonRows
open Finset
open scoped Classical FinsetFamily
variable {V : Type*} [Fintype V] [DecidableEq V]

def layer (R : Finset (Finset V)) (k : ℕ) := R.filter fun B => B.card=k

noncomputable def density (R : Finset (Finset V)) (k : ℕ) : ℝ :=
    ((layer R k).card:ℝ)/(Fintype.card V).choose k

theorem layer_upper (R : Finset (Finset V)) (k : ℕ) : (layer R k).card≤(Fintype.card V).choose k := by
  have sub : layer R k ⊆ univ.powersetCard k := fun _ h => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp h).2⟩
  simpa using card_le_card sub

theorem density_bounds (R : Finset (Finset V)) (k : ℕ) : 0≤density R k ∧ density R k≤1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),?_⟩
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (layer_upper R k)) (Nat.cast_nonneg _)

theorem hereditary_density (R : Finset (Finset V))
    (down : ∀ {A B : Finset V}, A⊆B → B∈R → A∈R) : Antitone (density R) := by
  apply antitone_nat_of_succ_le
  intro k
  have sized : ((layer R (k+1)) : Set (Finset V)).Sized (k+1) := fun _ hb => (mem_filter.mp hb).2
  have sub : (layer R (k+1)).shadow ⊆ layer R k := by
    intro A ha
    obtain ⟨B,hB,AB,eq⟩ := mem_shadow_iff_exists_mem_card_add_one.mp ha
    obtain ⟨inR,sz⟩ := mem_filter.mp hB
    exact mem_filter.mpr ⟨down AB inR,by omega⟩
  have h := local_lubell_yamamoto_meshalkin_inequality_div (𝕜:=ℝ) (Nat.succ_ne_zero k) sized
  exact h.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (Nat.cast_nonneg _))

theorem size_mixture (R : Finset (Finset V)) (p : ℝ) :
    mass p R=∑ k∈range (Fintype.card V+1), Green51SliceThreshold.mass (Fintype.card V) k p*density R k := by
  have fibre := sum_fiberwise_of_maps_to (s:=R) (t:=range (Fintype.card V+1)) (g:=Finset.card)
    (fun B _ => mem_range.mpr (Nat.lt_succ_of_le B.card_le_univ)) (rowWeight p)
  rw [mass,←fibre]
  apply sum_congr rfl
  intro k hk
  have c : 0<((Fintype.card V).choose k:ℝ) := by
    exact_mod_cast Nat.choose_pos (show k≤Fintype.card V by simpa using hk)
  calc
    _ = ∑ _B∈layer R k, p^k*(1-p)^(Fintype.card V-k) := by
      apply sum_congr rfl
      intro B hB
      rw [rowWeight,(mem_filter.mp hB).2]
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,density,Green51SliceThreshold.mass]
      field_simp

end Green51PoissonRows

#print axioms Green51PoissonRows.layer
#print axioms Green51PoissonRows.density
#print axioms Green51PoissonRows.layer_upper
#print axioms Green51PoissonRows.density_bounds
#print axioms Green51PoissonRows.hereditary_density
#print axioms Green51PoissonRows.size_mixture
