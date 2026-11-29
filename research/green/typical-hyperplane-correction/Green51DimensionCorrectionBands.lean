import Green51HyperplaneDeficitTails

/-! # Every fourteen-unit band contains the predicted order of dimensions -/

open scoped Pointwise

open Finset Green51CircuitQuantization
open scoped Classical
namespace Green51CorrectionDistribution

noncomputable def correctionBand (d r : ℕ) :=
  lowDimensions d (2*(d:ℝ)-r-1) \ lowDimensions d (2*(d:ℝ)-r-15)

theorem band_count {d r : ℕ} (hd : 16≤ d) (hr : r+18≤ d) :
    (1:ℝ)/(32*2^r)≤ ((correctionBand d r).card:ℝ)/2^d ∧
      ((correctionBand d r).card:ℝ)/2^d≤ 360/2^r := by
  let A := lowDimensions d (2*(d:ℝ)-r-1)
  let B := lowDimensions d (2*(d:ℝ)-r-15)
  have sub : B⊆A := by
    intro n hn
    obtain ⟨range,lo⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨range,by linarith only [lo]⟩
  have nat := card_sdiff_add_card_eq_card sub
  change (correctionBand d r).card+B.card=A.card at nat
  have re : ((correctionBand d r).card:ℝ)+B.card=A.card := by exact_mod_cast nat
  have a := deficit_tail hd (show r+4≤ d by omega)
  have b := (deficit_tail hd (show r+14+4≤ d by omega)).2
  have z : 2*(d:ℝ)-((r+14:ℕ):ℝ)-1=2*d-r-15 := by push_cast;ring
  rw [z,pow_add] at b
  change (B.card:ℝ)/2^d≤ 360/(2^r*(2:ℝ)^14) at b
  change (1:ℝ)/(16*2^r)≤ (A.card:ℝ)/2^d ∧ (A.card:ℝ)/2^d≤ 360/2^r at a
  have eq : ((correctionBand d r).card:ℝ)/2^d+B.card/(2:ℝ)^d=A.card/(2:ℝ)^d := by rw [←add_div,re]
  have loss : (1:ℝ)/(32*2^r)+360/(2^r*(2:ℝ)^14)≤ 1/(16*2^r) := by
    field_simp
    norm_num
  constructor
  · linarith only [eq,loss,a.1,b]
  · linarith only [eq,a.2,(show 0≤ (B.card:ℝ)/(2:ℝ)^d by positivity)]

end Green51CorrectionDistribution

#print axioms Green51CorrectionDistribution.correctionBand
#print axioms Green51CorrectionDistribution.band_count
