import ThetaLocalConductorFactor

/-! Absolute convergence and positivity of the candidate odd-prime product. -/
namespace Arxiv.«2501.03234».ThetaConductorFactorProduct
open ThetaLocalConductorFactor Filter
noncomputable section

private theorem rational {t : ℝ} (ht : 1<t) :
    factor t = ((t^6+3*t^4+t^2)*(t-1)^2+t^2*(t^2-1)) / ((t-1)^2*(t^2-1)^3) := by
  have ht₀ : 0<t := by linarith
  have ht₂ : 0<t^2-1 := by nlinarith
  rw [factor,show 1-1/t^2=(t^2-1)/t^2 by field_simp]
  field_simp [ht₀.ne',(sub_pos.mpr ht).ne',ht₂.ne']

theorem bounds {t : ℝ} (ht : 3≤t) : 1 ≤ factor t ∧ factor t-1 ≤ 12/t^2 := by
  rw [rational (by linarith)]
  have hd : 0<(t-1)^2*(t^2-1)^3 := by
    have : 0<t^2-1 := by nlinarith
    have : 0<t-1 := by linarith
    positivity
  have ht₂ : 0<t^2 := by positivity
  constructor
  · rw [le_div_iff₀ hd,←sub_nonneg]
    obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le ht
    ring_nf
    positivity
  · rw [sub_le_iff_le_add,div_le_iff₀ hd,div_add_one (ne_of_gt ht₂),
        div_mul_eq_mul_div,le_div_iff₀ ht₂,←sub_nonneg]
    obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le ht
    ring_nf
    positivity

abbrev OddPrime := {p : ℕ // p.Prime ∧ 3≤p}

theorem summable : Summable (fun p : OddPrime => factor p.val-1) := by
  have h : Summable (fun p : OddPrime => 1/(p.val:ℝ)^2) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).subtype _
  refine (h.mul_left 12).of_nonneg_of_le (fun p => sub_nonneg.mpr (bounds (by exact_mod_cast p.property.2)).1) fun p => ?_
  simpa only [div_eq_mul_inv,one_mul] using (bounds (show 3≤(p.val:ℝ) by exact_mod_cast p.property.2)).2

theorem product : Multipliable (fun p : OddPrime => factor p.val) := by
  simpa only [add_sub_cancel] using Real.multipliable_one_add_of_summable summable

theorem positive : 1 ≤ ∏' p : OddPrime, factor p.val := by
  apply ge_of_tendsto' product.hasProd
  intro s
  exact Finset.one_le_prod (fun p _ => (bounds (show 3≤(p.val:ℝ) by exact_mod_cast p.property.2)).1)

#print axioms bounds
#print axioms summable
#print axioms product
#print axioms positive
end
end Arxiv.«2501.03234».ThetaConductorFactorProduct
