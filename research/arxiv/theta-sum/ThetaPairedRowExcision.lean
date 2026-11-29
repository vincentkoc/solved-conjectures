import ThetaPairedBandSaving
import ThetaEvenRowTransfer

/-! Transfer paired-band cancellation to a fixed set of original even Hardy rows. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaPairedRowExcision
open ThetaRowLabelPacking ThetaSignedRowRemainder ThetaPairedRowBand ThetaPairedRowMass
open ThetaPairedBandScale ThetaPairedBandSaving ThetaEvenRowTransfer

def rows (p K M s : ℕ) := (band K M s).image (number p)
def sector (p : ℕ) := rows p (outer p) (inner p) 0 ∪ rows p (outer p) (inner p) 1
def outside (p : ℕ) := evenRows p \ sector p
def subtotal (p : ℕ) (F : ℕ → ℝ) (A : Finset ℕ) :=
  ∑ h ∈ A, ((S' h p : ℝ)-F h)

theorem row_sign {p K M s t : ℕ} [Fact p.Prime] (hp : p%2=1) (hK : 16*(cap K)^2 ≤ p)
    (ht : t*t ≤ p) (F : ℕ → ℝ) (hF : ∀ h ∈ evenRows p, |F h| ≤ t)
    {h : ℕ} (hh : h ∈ rows p K M s) : h ∈ evenRows p ∧ 0<signedRow p s F h := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
  have hk := (in_keys hz).1
  obtain ⟨hm,hw⟩ := sampled hp hK ht F hF hk
  obtain ⟨b,j,n⟩ := z
  have hb := (spec.mp hk).1
  have hb' : (0 : ℝ)<b := Nat.cast_pos.mpr (by omega)
  have hp' : (0 : ℝ)<p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hw' : (0 : ℝ) < p*weight b n := by unfold weight; positivity
  change _ ≤ max (signedRow p s F _) 0 at hw
  exact ⟨hm,(lt_max_iff.mp (hw'.trans_le hw)).resolve_right (lt_irrefl _)⟩

lemma signed_total {p K M s : ℕ} [Fact p.Prime] (hK : 16*(cap K)^2 ≤ p) (F : ℕ → ℝ) :
    ∑ h ∈ rows p K M s, signedRow p s F h = total p K M s F := by
  unfold rows total
  rw [sum_image]
  exact (distinct Fact.out hK).mono (fun _ hz => (in_keys hz).1)

theorem decomposition {p K M t : ℕ} [Fact p.Prime] (hp : p%2=1) (hK : 16*(cap K)^2 ≤ p)
    (ht : t*t ≤ p) (F : ℕ → ℝ) (hF : ∀ h ∈ evenRows p, |F h| ≤ t) :
    subtotal p F (rows p K M 0 ∪ rows p K M 1) = total p K M 0 F-total p K M 1 F := by
  have hd : Disjoint (rows p K M 0) (rows p K M 1) := by
    refine disjoint_left.mpr ?_
    intro h h₁ h₂
    have ha := (row_sign hp hK ht F hF h₁).2
    have hb := (row_sign hp hK ht F hF h₂).2
    simp [signedRow] at ha hb
    linarith
  have h₀ := signed_total (s:=0) (M:=M) hK F
  have h₁ := signed_total (s:=1) (M:=M) hK F
  simp [signedRow] at h₀ h₁
  unfold subtotal
  rw [sum_union hd,← h₀,← h₁]
  simp only [sum_sub_distrib]
  ring

theorem removed {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → Odd p → ∀ t : ℕ, t*t ≤ p → ∀ F : ℕ → ℝ,
      (∀ h ∈ evenRows p, |F h| ≤ t) →
      |(S p : ℝ)-(∑ h ∈ evenRows p, F h)-subtotal p F (outside p)| ≤
        164*(p : ℝ)^(15/16+δ) := by
  filter_upwards [admissible,log_budget hδ] with p ha hB hprime ho t ht F hF
  let : Fact p.Prime := ⟨hprime⟩
  have hp := Nat.odd_iff.mp ho
  have hsub : sector p ⊆ evenRows p := by
    intro h hh
    rcases mem_union.mp hh with h | h <;> exact (row_sign hp ha.2 ht F hF h).1
  have he := decomposition (M:=inner p) hp ha.2 ht F hF
  have hh := sum_sdiff hsub (f:=fun h => (S' h p : ℝ)-F h)
  change subtotal p F (outside p)+subtotal p F (sector p) = subtotal p F (evenRows p) at hh
  change subtotal p F (sector p)=_ at he
  have hall : (S p : ℝ)-(∑ h ∈ evenRows p, F h) = subtotal p F (evenRows p) := by
    rw [original hp,Int.cast_sum,subtotal,sum_sub_distrib]
  rw [hall,← hh,add_sub_cancel_left,he]
  exact (signed_balance hp ha.2 ha.1 ht F hF).trans (by linarith only [hB t ht])

theorem variations : ∀ᶠ p : ℕ in atTop, p.Prime → Odd p → ∀ s ≤ 1, ∀ t : ℕ,
    t*t ≤ p → ∀ F : ℕ → ℝ, (∀ h ∈ evenRows p, |F h| ≤ t) →
      (p : ℝ)*(log p)^2/16384 ≤ ∑ h ∈ rows p (outer p) (inner p) s, excess p s F h := by
  have hlo := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [admissible,common_lower,log_budget (δ:=1/32) (by norm_num),
    hlo.eventually_ge_atTop 2048,eventually_ge_atTop 1] with p ha hl hB hL hpos hprime ho s hs t ht F hF
  let : Fact p.Prime := ⟨hprime⟩
  have hp := Nat.odd_iff.mp ho
  change 2048 ≤ log p at hL
  have h₁ := approximation hp ha.2 ha.1 hs ht F hF
  have h₂ := hB t ht
  have he : (p : ℝ)^(15/16+1/32 : ℝ) ≤ p := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos : (1 : ℝ) ≤ p)
      (show (15/16+1/32 : ℝ) ≤ 1 by norm_num)
  have hz : (2048 : ℝ)^2 ≤ (log p)^2 := pow_le_pow_left₀ (by norm_num) hL 2
  have h₃ := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) p)
  have h₄ := (abs_le.mp h₁).1
  have hsum : (∑ h ∈ rows p (outer p) (inner p) s, excess p s F h)=total p (outer p) (inner p) s F := by
    rw [← signed_total ha.2 F]
    apply sum_congr rfl
    intro h hh
    exact max_eq_left (row_sign hp ha.2 ht F hF hh).2.le
  rw [hsum]
  linarith only [hl,h₂,he,h₃,h₄]

#print axioms decomposition
#print axioms removed
#print axioms variations
end Arxiv.«2501.03234».ThetaPairedRowExcision
