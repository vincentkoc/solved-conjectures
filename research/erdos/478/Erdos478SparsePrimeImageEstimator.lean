import Erdos478SimultaneousMaskGuarantee
import Mathlib.Analysis.SpecialFunctions.PolynomialExp

/-! One mask on the positive indices through T^4 simultaneously
estimates factorial images on all long intervals and at every modulus. -/
namespace Erdos478.ThinnedImages
open Finset Filter Polynomial
open scoped Classical Topology

def queries (T : ℕ) : Finset (ℕ×ℕ×ℕ) :=
  let X := T^4
  ((Finset.range (X+1)) ×ˢ ((Finset.range (X+1)) ×ˢ (Finset.range (X+1)))).filter
    fun z ↦ 2≤z.1 ∧ 1≤z.2.1 ∧ z.2.1+z.2.2≤X+1 ∧ T^2≤z.2.2

def indices (z : ℕ×ℕ×ℕ) := Ico z.2.1 (z.2.1+z.2.2)
def residue (z : ℕ×ℕ×ℕ) (i : ℕ) := i.factorial%z.1

theorem query_mem {p a h T : ℕ} (pl : 2≤p) (pu : p≤T^4) (al : 1≤a) (au : a+h≤T^4+1)
    (hl : T^2≤h) (hp : 0<h) : (p,a,h)∈queries T := by
  simp only [queries,mem_filter,mem_product,mem_range]
  exact ⟨⟨by omega,by omega,by omega⟩,pl,al,au,hl⟩

theorem query_card (T : ℕ) : (queries T).card≤(T^4+1)^3 := by
  unfold queries
  apply card_filter_le .. |>.trans_eq
  simp only [card_product,card_range]
  ring

noncomputable def risk (T : ℕ) : ℝ := ((T:ℝ)^4+1)^3*(3*Real.exp (-(T:ℝ)))

theorem risk_vanishes : Tendsto risk atTop (𝓝 0) := by
  let P : ℝ[X] := (X^4+1)^3*3
  have lim := P.tendsto_div_exp_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply lim.congr
  intro T
  simp only [Function.comp_apply,P,eval_mul,eval_pow,eval_add,eval_one,eval_X,eval_ofNat,risk,Real.exp_neg,div_eq_mul_inv,mul_assoc]

def goodMask (T m : ℕ) (J : Finset ℕ) : Prop :=
  ∀ z∈queries T,
    |sparseScore m (residue z) (J∩indices z)-((indices z).image (residue z)).card|<(indices z).card*tolerance m ∧
    ((J∩indices z).card:ℝ)<2*(indices z).card*sampleRate m

theorem common_mask_mass {m T : ℕ} (pos : 0<m) (large : noiseScale m≤T) :
    chance (Ico 1 (T^4+1)) (sampleRate m) (fun J ↦ ¬goodMask T m J)≤risk T := by
  have sub (z) (hz : z∈queries T) : indices z⊆Ico 1 (T^4+1) := by
    obtain ⟨_,_,hl,hu,_⟩ := mem_filter.mp hz
    exact Ico_subset_Ico hl hu
  have long (z) (hz : z∈queries T) : T^2≤(indices z).card := by
    simpa only [indices,Nat.card_Ico,Nat.add_sub_cancel_left] using (mem_filter.mp hz).2.2.2.2
  have s0 : 0≤sampleRate m := inv_nonneg.mpr (by positivity)
  have s1 : sampleRate m≤1 := (inv_le_one₀ (by exact_mod_cast pos)).mpr (by exact_mod_cast pos)
  have bound := uniform_queries _ _ indices residue pos large sub long
  apply (chance_mono _ s0 s1 ?_).trans (bound.trans ?_)
  · intro J _ bad
    simp only [goodMask,not_forall,not_and_or,not_lt] at bad
    obtain ⟨z,hz,v⟩ := bad
    exact ⟨z,hz,v⟩
  · unfold risk
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast query_card T

theorem common_mask {m T : ℕ} (pos : 0<m) (large : noiseScale m≤T) (small : risk T<1) :
    ∃ J⊆Ico 1 (T^4+1),goodMask T m J := by
  obtain ⟨J,h,good⟩ := exists_outside _ _ _ ((common_mask_mass pos large).trans_lt small)
  exact ⟨J,h,Classical.not_not.mp good⟩

end Erdos478.ThinnedImages

#print axioms Erdos478.ThinnedImages.queries
#print axioms Erdos478.ThinnedImages.indices
#print axioms Erdos478.ThinnedImages.residue
#print axioms Erdos478.ThinnedImages.query_mem
#print axioms Erdos478.ThinnedImages.query_card
#print axioms Erdos478.ThinnedImages.risk
#print axioms Erdos478.ThinnedImages.risk_vanishes
#print axioms Erdos478.ThinnedImages.goodMask
#print axioms Erdos478.ThinnedImages.common_mask_mass
#print axioms Erdos478.ThinnedImages.common_mask
