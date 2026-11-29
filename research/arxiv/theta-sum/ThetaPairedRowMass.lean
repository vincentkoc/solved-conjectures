import ThetaPairedRowBand

/-! Each side of the paired band has the same main term for every bounded row approximation. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaPairedRowMass
open ThetaPairedHardyApproximation ThetaPairedRowBand ThetaSignedRowRemainder ThetaRowLabelPacking

def signedRow (p s : ℕ) (F : ℕ → ℝ) (h : ℕ) : ℝ :=
  if s=1 then F h-(S' h p : ℝ) else (S' h p : ℝ)-F h

def total (p K M s : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ z ∈ band K M s, signedRow p s F (number p z)

def allowance (p K M t : ℕ) : ℝ :=
  (K : ℝ)^3*((cap K : ℝ)+1+t)+(2/(M : ℝ))*mainTerm p K M

private lemma relative_error {p M n b : ℕ} (hb : 0<b) (hM : 0<M) (hn : M ≤ n) :
    (p : ℝ)/((n : ℝ)^2*b^2) ≤ (2/(M : ℝ))*model p b n := by
  have hb' : (0 : ℝ)<b := Nat.cast_pos.mpr hb
  have hM' : (0 : ℝ)<M := Nat.cast_pos.mpr hM
  have hn' : (0 : ℝ)<n := Nat.cast_pos.mpr (hM.trans_le hn)
  have hh : (M : ℝ) ≤ n := by exact_mod_cast hn
  unfold model
  field_simp
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (sub_nonneg.mpr hh)]

theorem approximation {p K M s t : ℕ} [Fact p.Prime] (hp : p%2=1)
    (hK : 16*(cap K)^2 ≤ p) (hM : 0<M) (hs : s ≤ 1) (ht : t*t ≤ p)
    (F : ℕ → ℝ) (hF : ∀ h ∈ evenRows p, |F h| ≤ t) :
    |total p K M s F-mainTerm p K M| ≤ allowance p K M t := by
  have point (z : Key) (hz : z ∈ band K M s) :
      |signedRow p s F (number p z)-model p z.1 z.2.2| ≤
        ((cap K : ℝ)+1+t)+(2/(M : ℝ))*model p z.1 z.2.2 := by
    obtain ⟨b,j,n⟩ := z
    obtain ⟨hk,hn⟩ := in_keys hz
    obtain ⟨hb,_,_,_,_,hj,_⟩ := spec.mp hk
    have hmem := (sampled hp hK ht F hF hk).1
    have h₁ := common_model hp hK hk (hM.trans_le hn)
    have h₂ := relative_error (p:=p) (b:=b) (by omega) hM hn
    have hf : |signedRow p s F (number p ⟨b,(j,n)⟩)-oriented p b j n| ≤ t := by
      unfold signedRow oriented
      rw [hj]
      split_ifs <;> simp only [number] at * <;> ring_nf <;> simpa using (hF _ hmem)
    have h := abs_sub_le (signedRow p s F (number p ⟨b,(j,n)⟩)) (oriented p b j n) (model p b n)
    change (M ≤ n) at hn
    dsimp only at h₁ h₂ ⊢
    linarith only [h,hf,h₁,h₂]
  unfold total allowance
  rw [← model_sum (p:=p) (K:=K) (M:=M) hs,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum point).trans ?_)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have hc : ((band K M s).card : ℝ) ≤ (K : ℝ)^3 := by exact_mod_cast card_bound K M s
  gcongr
  nlinarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (cap K : ℝ)+1+t)]

theorem signed_balance {p K M t : ℕ} [Fact p.Prime] (hp : p%2=1)
    (hK : 16*(cap K)^2 ≤ p) (hM : 0<M) (ht : t*t ≤ p)
    (F : ℕ → ℝ) (hF : ∀ h ∈ evenRows p, |F h| ≤ t) :
    |total p K M 0 F-total p K M 1 F| ≤ 2*allowance p K M t := by
  have h₁ := approximation hp hK hM (s:=0) (by decide) ht F hF
  have h₂ := approximation hp hK hM (s:=1) (by decide) ht F hF
  have h := abs_sub_le (total p K M 0 F) (mainTerm p K M) (total p K M 1 F)
  rw [abs_sub_comm (mainTerm ..)] at h
  linarith

#print axioms approximation
#print axioms signed_balance
end Arxiv.«2501.03234».ThetaPairedRowMass
