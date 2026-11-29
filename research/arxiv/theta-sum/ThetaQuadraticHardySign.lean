import ThetaHardyPowerTail

/-! The positive unit row dominates the signed quadratic moment at every sufficiently large prime. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaQuadraticHardySign
open ThetaSignedHardyPower ThetaHardyExtremeCutoff ThetaSignedExtremeSpectrum ThetaPrimitiveHardyInjection
open ThetaHardyPowerTail ThetaExtremeHardyLabels
open ThetaDiagonal (sign)

def oddIdx (H : ℕ) := (Icc 1 H).filter (fun n => n%2=1)
def invSquare (n : ℕ) : ℝ := 1/(n : ℝ)^2

lemma telescopes (N : ℕ) : ∑ k ∈ range (N+1), invSquare (2*k+1) ≤ 5/4-1/(4*((N : ℝ)+1)) := by
  induction N with
  | zero => norm_num [invSquare]
  | succ N ih =>
    rw [sum_range_succ,Nat.cast_succ]
    apply (add_le_add ih (le_refl _)).trans
    unfold invSquare
    push_cast
    have h₁ : 0 < (N : ℝ)+1 := by positivity
    have h₂ : 0 < (N : ℝ)+1+1 := by positivity
    have h₃ : 0 < 2*((N : ℝ)+1)+1 := by positivity
    field_simp
    nlinarith only [Nat.cast_nonneg (α:=ℝ) N,sq_nonneg (N : ℝ),pow_nonneg (Nat.cast_nonneg (α:=ℝ) N) 3]

lemma odd_bound (H : ℕ) : ∑ n ∈ oddIdx H, invSquare n ≤ 5/4 := by
  let s := (range (H+1)).image (fun k : ℕ => 2*k+1)
  have hi : oddIdx H ⊆ s := by
    intro n hn
    obtain ⟨hb,ho⟩ := mem_filter.mp hn
    obtain ⟨_,hH⟩ := mem_Icc.mp hb
    exact mem_image.mpr ⟨n/2,mem_range.mpr (by omega),by omega⟩
  have hs := sum_le_sum_of_subset_of_nonneg (f:=invSquare) hi (fun n _ _ => by unfold invSquare;positivity)
  have he : (∑ n ∈ s, invSquare n) = ∑ k ∈ range (H+1), invSquare (2*k+1) := by
    apply sum_image
    intro x _ y _ h
    dsimp at h
    omega
  rw [he] at hs
  have h := telescopes H
  have hh : 0 ≤ 1/(4*((H : ℝ)+1)) := by positivity
  linarith only [hs,h,hh]

lemma all_squares (H : ℕ) : ∑ z ∈ labels H, (weight z)^2 ≤ 25/16 := by
  let O := oddIdx H
  have incl : labels H ⊆ O ×ˢ O := by
    rintro ⟨u,b⟩ hz
    obtain ⟨hu,hb,ho,hb',_⟩ := spec.mp hz
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr hu,ho⟩,mem_filter.mpr ⟨mem_Icc.mpr hb,hb'⟩⟩
  apply (sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => sq_nonneg _)).trans
  have hsep (u b : ℕ) : weight (u,b)^2 = invSquare u*invSquare b := by
    unfold weight invSquare
    dsimp
    push_cast
    ring
  rw [sum_product]
  simp_rw [hsep,← mul_sum]
  rw [← sum_mul]
  have hn : 0 ≤ ∑ u ∈ O, invSquare u := sum_nonneg (fun _ _ => by unfold invSquare;positivity)
  nlinarith only [pow_le_pow_left₀ hn (odd_bound H) 2]

lemma anchor_one {p : ℕ} [Fact p.Prime] : (sign (slope p 1 1) : ℝ)=1 := by
  have hp := (Fact.out : p.Prime).one_lt
  simp [ThetaExtremeHardyLabels.slope,ThetaDiagonal.sign,ThetaDiagonal.rep,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hp]

theorem model_lower {p H : ℕ} [Fact p.Prime] (hH : 0<H) {d : ℝ} (hd : 1≤d) :
    7/16 ≤ model p H d := by
  let z₀ : ℕ × ℕ := (1,1)
  have hz : z₀ ∈ labels H := by
    apply spec.mpr
    simp
    exact hH
  let A := (labels H).erase z₀
  let g (z : ℕ × ℕ) : ℝ := (sign (slope p z.1 z.2) : ℝ)*weight z^(1+d)
  have hfirst : g z₀=1 := by simp [g,z₀,weight,anchor_one]
  have hweight : weight z₀=1 := by norm_num [z₀,weight]
  have hm : model p H d=(∑ z ∈ A,g z)+1 := by
    rw [← hfirst]
    exact (sum_erase_add _ _ hz).symm
  have hrest : (∑ z ∈ A, -(weight z)^2) ≤ ∑ z ∈ A, g z := by
    apply sum_le_sum
    intro z h
    have hw := ThetaHardyMellinApproximation.weight_le_one (mem_erase.mp h).2
    have ha : weight z^(1+d) ≤ weight z^2 := by
      rw [← rpow_two]
      exact rpow_le_rpow_of_exponent_ge_of_imp (weight_nonneg _) hw (by linarith) (by intros;linarith)
    have hn := rpow_nonneg (weight_nonneg z) (1+d)
    unfold g ThetaDiagonal.sign
    split_ifs <;> norm_num <;> linarith only [ha,hn,sq_nonneg (weight z)]
  have hsum := all_squares H
  rw [← sum_erase_add (labels H) _ hz,hweight] at hsum
  rw [sum_neg_distrib] at hrest
  rw [hm]
  change (∑ z ∈ A,weight z^2)+1^2 ≤ _ at hsum
  linarith only [hsum,hrest]

theorem terminal {d : ℝ} (hd : 1≤d) {c : ℝ} (hc : c<7/16) :
    ∀ᶠ p : ℕ in atTop, p.Prime → p%2=1 → c < moment p d := by
  have hε : 0<(7/16:ℝ)-c := by linarith
  obtain ⟨K,hK⟩ := approximation (by linarith : 0<d) hε
  filter_upwards [hK (K+1) (by omega)] with p hh hp ho
  let : Fact p.Prime := ⟨hp⟩
  have he := hh hp ho
  linarith only [(abs_lt.mp he).1,model_lower (p:=p) (H:=K+1) (by omega) hd]

#print axioms all_squares
#print axioms model_lower
#print axioms terminal
end Arxiv.«2501.03234».ThetaQuadraticHardySign
