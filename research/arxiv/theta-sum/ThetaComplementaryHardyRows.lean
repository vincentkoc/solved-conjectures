import ThetaShortHardySubtotal

/-! Remove a square-root short block and a balanced family of large original rows. -/
noncomputable section
open Filter Finset Real Topology
namespace Arxiv.«2501.03234».ThetaComplementaryHardyRows
open ThetaPairedRowExcision ThetaShortHardySubtotal ThetaPairedRowBand ThetaPairedBandScale
open ThetaRowLabelPacking ThetaSignedRowRemainder ThetaPairedRowMass ThetaRationalRowLabels

def core (p : ℕ) := outside p \ short p

private lemma distant {p K M s h : ℕ} (hK : 16*(cap K)^2 ≤ p)
    (hh : h ∈ rows p K M s) : p.sqrt < h ∧ p.sqrt < p-h := by
  obtain ⟨⟨b,j,n⟩,hz,rfl⟩ := mem_image.mp hh
  obtain ⟨hb₃,hbK,_,hj,hc,_,hn⟩ := spec.mp (in_keys hz).1
  have hb : 0<b := by omega
  have hj₀ : 0<j := by
    by_contra! he
    obtain rfl : j=0 := by omega
    simp at hc
    omega
  let x := raw p b j n
  let u := num p b j n
  have he := (coordinates (p:=p) (j:=j) (n:=n) hb).1
  change b*x=j*p+u at he
  have huv : u*b ≤ cap K := cross hb hbK hbK hn.le
  have hu := (Nat.le_mul_of_pos_right u hb).trans huv
  have hcK : K ≤ cap K := by
    unfold cap
    nlinarith [Nat.le_mul_self K,Nat.zero_le (K*K*K)]
  have hbr := hbK.trans hcK
  have hr : 4*cap K ≤ p.sqrt := Nat.le_sqrt.mpr (by nlinarith only [hK])
  have hqq := Nat.sqrt_le p
  have hlarge : p.sqrt ≤ p := Nat.sqrt_le_self p
  have hgap : b*p.sqrt+u<p := by
    have hm := Nat.mul_le_mul_right p.sqrt (show 4*b ≤ p.sqrt by omega)
    have hs : p.sqrt ≤ p.sqrt*p.sqrt := Nat.le_mul_self _
    nlinarith only [hm,hqq,hs,hu,hr,hbr,hb,Nat.zero_le p.sqrt]
  have hx₁ : p.sqrt < x := by
    by_contra! hx
    have hy := Nat.mul_le_mul_left b hx
    have hjp := Nat.mul_le_mul_right p hj₀
    nlinarith only [he,hy,hjp,hgap]
  have hx₂ : p.sqrt+x < p := by
    by_contra! hx
    have hh := Nat.mul_le_mul_left b hx
    have hhi := Nat.mul_le_mul_right p (show j+1 ≤ b by omega)
    nlinarith only [he,hh,hhi,hgap]
  change p.sqrt < index p b j n ∧ p.sqrt < p-index p b j n
  by_cases hh : j%2=1
  · simp only [index,if_pos hh]
    change p.sqrt < x ∧ p.sqrt < p-x
    omega
  · simp only [index,if_neg hh]
    change p.sqrt < p-x ∧ p.sqrt < p-(p-x)
    omega

theorem disjoint_short {p : ℕ} (hA : 16*(cap (outer p))^2 ≤ p) :
    Disjoint (short p) (sector p) := by
  refine disjoint_left.mpr ?_
  intro h hs hb
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
  have ha := ThetaShortHardySubtotal.small (mem_range.mp hj)
  have hl := Nat.sqrt_le_self p
  rcases mem_union.mp hb with h | h <;> have hh := (distant hA h).2 <;> omega

lemma short_correction {p t : ℕ} (hp : p%2=1) (F : ℕ → ℝ)
    (hF : ∀ h ∈ evenRows p, |F h| ≤ t) :
    |subtotal p F (short p)-subtotal p (fun _ => 0) (short p)| ≤ (count p : ℝ)*t := by
  unfold subtotal
  simp only [sub_zero,sum_sub_distrib,sub_sub_cancel_left,abs_neg]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _h ∈ short p, (t : ℝ) := sum_le_sum (fun h hh => hF h (ThetaShortHardySubtotal.subset hp hh))
    _ ≤ _ := by
      have hc : (short p).card ≤ count p := (card_image_le.trans (by simp))
      simpa only [sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right
        (by exact_mod_cast hc : ((short p).card : ℝ) ≤ count p) (Nat.cast_nonneg (α:=ℝ) t)

theorem core_error {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → Odd p → ∀ t : ℕ, t*t ≤ p → ∀ F : ℕ → ℝ,
    (∀ h ∈ evenRows p, |F h| ≤ t) →
      |(S p : ℝ)-(∑ h ∈ evenRows p, F h)-subtotal p F (core p)-(p : ℝ)*log p/4|
        ≤ 3*p+(count p : ℝ)*t+164*(p : ℝ)^(15/16+δ) := by
  filter_upwards [admissible,removed hδ] with p ha hrem hprime ho t ht F hF
  let : Fact p.Prime := ⟨hprime⟩
  have hp := Nat.odd_iff.mp ho
  have hd := Finset.disjoint_left.mp (disjoint_short ha.2)
  have hs : short p ⊆ outside p := by
    intro h hh
    exact mem_sdiff.mpr ⟨ThetaShortHardySubtotal.subset hp hh,hd hh⟩
  have he := sum_sdiff hs (f:=fun h => (S' h p : ℝ)-F h)
  change subtotal p F (core p)+subtotal p F (short p)=subtotal p F (outside p) at he
  have h₁ := abs_le.mp (hrem hprime ho t ht F hF)
  have h₂ := abs_le.mp (short_correction hp F hF)
  have h₃ := abs_le.mp (quarter hp)
  apply abs_le.mpr
  constructor <;> linarith only [he,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

theorem unit_error : ∀ᶠ p : ℕ in atTop, p.Prime → Odd p → ∀ t : ℕ,
    t*t ≤ p → ∀ F : ℕ → ℝ, (∀ h ∈ evenRows p, |F h| ≤ t) →
      |(S p : ℝ)-(∑ h ∈ evenRows p, F h)-subtotal p F (core p)-(p : ℝ)*log p/4| ≤ 5*p := by
  have hT := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ)<1/32)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 164
  filter_upwards [core_error (δ:=1/32) (by norm_num),hT] with p h hbig hp ho t ht F hF
  have hh := h hp ho t ht F hF
  have hpos : (0 : ℝ)<p := Nat.cast_pos.mpr hp.pos
  change 164 ≤ (p : ℝ)^(1/32 : ℝ) at hbig
  have hsmall := mul_le_mul_of_nonneg_right hbig (rpow_nonneg hpos.le (15/16+1/32))
  rw [← rpow_add hpos] at hsmall
  norm_num at hsmall
  have ht' := Nat.le_sqrt.mpr ht
  have hC : count p ≤ p.sqrt := Nat.div_le_self _ _
  have hprod : count p*t ≤ p := (Nat.mul_le_mul hC ht').trans (Nat.sqrt_le p)
  have hR : (count p : ℝ)*t ≤ p := by exact_mod_cast hprod
  linarith only [hh,hsmall,hR]

#print axioms disjoint_short
#print axioms core_error
#print axioms unit_error
end Arxiv.«2501.03234».ThetaComplementaryHardyRows
