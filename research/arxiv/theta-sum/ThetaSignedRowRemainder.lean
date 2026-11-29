import ThetaRowLabelPacking

/-! Separate lower bounds for the positive and negative errors of bounded row approximations. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaSignedRowRemainder
open ThetaRowLabelPacking ThetaRationalRowLabels

def evenRows (p : ℕ) := (Ico 1 p).filter Even
def excess (p s : ℕ) (F : ℕ → ℝ) (h : ℕ) : ℝ :=
  max (if s=1 then F h - (S' h p : ℝ) else (S' h p : ℝ) - F h) 0
def variation (p s : ℕ) (F : ℕ → ℝ) := ∑ h ∈ evenRows p, excess p s F h
def weight (b n : ℕ) : ℝ := 1/(4*(2*(n : ℝ)+3)*(b : ℝ)^2)

theorem sampled {p K s t : ℕ} [Fact p.Prime] (hp : p%2=1) (hK : 16*(cap K)^2 ≤ p)
    (ht : t*t ≤ p) (F : ℕ → ℝ) (hF : ∀ h ∈ evenRows p, |F h| ≤ t) {z : Key} (hz : z ∈ keys K s) :
    number p z ∈ evenRows p ∧
      (p : ℝ)*weight z.1 z.2.2 ≤ excess p s F (number p z) := by
  obtain ⟨b,j,n⟩ := z
  obtain ⟨h₃,hb,hb₂,hj,hc,hjs,hn⟩ := spec.mp hz
  have hb0 : 0<b := by omega
  let u := num p b j n
  let h := index p b j n
  have hq := cross (p:=p) (j:=j) hb0 hb hb hn.le
  have hq₂ : 16*(u*b)^2 ≤ p :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 2)).trans hK
  obtain ⟨hpos,hlt,he,hs⟩ := actual hp hb₂ hj hc (denom_lt hb0 hb hK) hq₂
  have hmem : h ∈ evenRows p := mem_filter.mpr ⟨mem_Ico.mpr ⟨hpos,hlt⟩,he⟩
  refine ⟨hmem,?_⟩
  change (p : ℝ)*weight b n ≤ excess p s F h
  have hsign : (p : ℝ) ≤ 2*((u : ℝ)*b)*(if s=1 then -(S' h p : ℝ) else (S' h p : ℝ)) := by
    change (p : ℤ) ≤ 2*(u*b : ℕ)*(if j%2=1 then -S' h p else S' h p) at hs
    rw [hjs] at hs
    split_ifs at hs ⊢ <;> exact_mod_cast hs
  have hqpos := Nat.mul_pos (coordinates (p:=p) (j:=j) (n:=n) hb0).2.1 hb0
  have hqr : 0<(u : ℝ)*b := by exact_mod_cast hqpos
  have htr : 4*((u : ℝ)*b)*t ≤ p := by
    have a : 16*((u : ℝ)*b)^2 ≤ p := by exact_mod_cast hq₂
    have d : (t : ℝ)*t ≤ p := by exact_mod_cast ht
    by_cases htq : (t : ℝ) ≤ 4*((u : ℝ)*b)
    · nlinarith only [a,mul_le_mul_of_nonneg_left htq hqr.le]
    · nlinarith only [d,mul_le_mul_of_nonneg_right (le_of_not_ge htq) (Nat.cast_nonneg (α := ℝ) t)]
  have hfe := abs_le.mp (hF h hmem)
  have hmass : (p : ℝ) ≤ 4*((u : ℝ)*b)*excess p s F h := by
    unfold excess
    have hmax := mul_le_mul_of_nonneg_left (le_max_left (if s=1 then F h-(S' h p : ℝ) else (S' h p : ℝ)-F h) (0 : ℝ)) hqr.le
    split_ifs at hsign hmax ⊢ <;>
      nlinarith only [hsign,htr,hmax,mul_le_mul_of_nonneg_left hfe.1 hqr.le,
        mul_le_mul_of_nonneg_left hfe.2 hqr.le]
  have huv : (u : ℝ) ≤ (2*(n : ℝ)+3)*b := by exact_mod_cast (coordinates (p:=p) (j:=j) (n:=n) hb0).2.2
  have hmul := mul_le_mul_of_nonneg_right huv (Nat.cast_nonneg (α := ℝ) b)
  have hnon : 0 ≤ excess p s F h := le_max_right _ _
  have hnum := hmass.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 4)) hnon)
  unfold weight
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  nlinarith only [hnum]

theorem finite_lower {p K s t : ℕ} [Fact p.Prime] (hp : p%2=1) (hK : 16*(cap K)^2 ≤ p)
    (ht : t*t ≤ p) (F : ℕ → ℝ) (hF : ∀ h ∈ evenRows p, |F h| ≤ t) :
    (p : ℝ)*(∑ z ∈ keys K s, weight z.1 z.2.2) ≤ variation p s F := by
  rw [mul_sum]
  have h := fun z (hz : z ∈ keys K s) => sampled hp hK ht F hF hz
  calc
    _ ≤ ∑ z ∈ keys K s, excess p s F (number p z) := sum_le_sum fun z hz => (h z hz).2
    _ = ∑ x ∈ (keys K s).image (number p), excess p s F x := (sum_image (distinct Fact.out hK)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact (h z hz).1) (fun _ _ _ => le_max_right _ _)

#print axioms sampled
#print axioms finite_lower
end Arxiv.«2501.03234».ThetaSignedRowRemainder
