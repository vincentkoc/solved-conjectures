import ThetaMarkedSubfamilyPacking
import ThetaBoundedResidualTriples

/-! Every sufficiently large odd target admits many disjoint ternary prime
representations with one mark in an arbitrary prescribed interval and all
three marks bounded on the absolute scale. -/
namespace Arxiv.«2501.03234».ThetaEveryTargetMarkedTriples
open Real Filter Finset ThetaTernaryErrorBudget ThetaTernaryWindows ThetaTernaryPacking
open ThetaTernaryDeletion ThetaTernaryIncidence ThetaTernaryTransfer ThetaCharacterPrimeMeans
open ThetaAlmostEqualPrimeTriples ThetaFivePrimeMoment ThetaCentralResidualBudget
open ThetaBoundedResidualTriples ThetaNaturalPrimeMeans ThetaTernaryMarginalSupport
noncomputable section
open scoped Classical

def Packed (θ b C y d : ℝ) := ∃ B : ℝ, 0<B ∧ ∀ᶠ n : ℕ in atTop, Odd n →
  ∃ D : Finset Triple, b^2*(n:ℝ)^θ/(108*C*(1+log n))≤D.card ∧ separated D ∧
    ∀ t∈D, |(S t.1:ℝ)/t.1-log t.1/2-y|<d ∧ t.1+t.2.1+t.2.2=n ∧ t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2 ∧
      ∀ p∈vertices t, p.Prime ∧ |(p:ℝ)-(n:ℝ)/3|≤(n:ℝ)^θ ∧
        |(S p:ℝ)/p-log p/2|<B

theorem from_second {θ b C y d : ℝ} (hb : 0<b) (hC : 0<C)
    (ctrl : Control θ) (hs : Second θ) (ho : ∀ᶠ n : ℕ in atTop, Odd n →
      b*((n:ℝ)^θ)^2≤((hits (window n θ) n y d).card:ℝ)*(width n)^3) (hf : FivePrimeUpper θ C) :
    Packed θ b C y d := by
  obtain ⟨K,hK,hk⟩ := hs
  let δ := b^2/(144*C)
  let B := 1+K/δ
  have hδ : 0<δ := by dsimp [δ];positivity
  have hB₁ : 1≤B := by dsimp [B];linarith only [div_pos hK hδ]
  have hB : 0<B := zero_lt_one.trans_le hB₁
  have hKB : K≤B*δ := by dsimp [B];field_simp;linarith
  refine ⟨B,hB,?_⟩
  filter_upwards [ho,hf,hk,diagonal_budget ctrl hb]
    with n hn hm hk hctl hodd
  let A := window n θ
  let E := outliers A B
  let R := (n:ℝ)^θ
  let L := width n
  have hR : 0<R := hctl.1.2
  have hL : 0<L := hctl.1.1
  have ht := mul_le_mul_of_nonneg_right (tail A hB₁) hL.le
  have hE' : B*((E.card:ℝ)*L)≤B*(δ*R) := by
    change (E.card:ℝ)*B*L≤_ at ht
    change (∑ p∈A,(residual p)^2)*L≤K*R at hk
    linarith only [ht,hk,mul_le_mul_of_nonneg_right hKB hR.le]
  have hE := (mul_le_mul_iff_right₀ hB).mp hE'
  have hdiag := hctl.2
  obtain ⟨D,hD,hsep,hlo⟩ := ThetaMarkedSubfamilyPacking.pack A E n (hits A n y d) (filter_subset ..) hR hL hb hC
    (hn hodd) (hm hodd) (by simpa only [δ,div_mul_eq_mul_div] using hE) hdiag
  refine ⟨D,hlo,hsep,?_⟩
  intro t ht
  obtain ⟨hhit,hgood⟩ := mem_inter.mp (hD ht)
  obtain ⟨hh,hd⟩ := mem_filter.mp hgood
  obtain ⟨h₁,h₂,h₃,hn'⟩ := mem.mp hh
  refine ⟨(mem_filter.mp hhit).2,hn',hd.1,hd.2.1,hd.2.2,?_⟩
  intro p hp
  have hmem : p∈A\E := by
    simp only [vertices,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl;exact h₁;exact h₂;exact h₃
  obtain ⟨ha,hnot⟩ := mem_sdiff.mp hmem
  exact ⟨(Nat.mem_primesLE.mp (mem_filter.mp ha).1).2,(mem_filter.mp ha).2,
    lt_of_not_ge (fun hh => hnot (mem_filter.mpr ⟨ha,hh⟩))⟩

theorem original {e : ℕ} (he : 32≤e) (ht : e≤48) (hk : ThetaCalibratedCone.Kernel e)
    {β θ b C : ℝ} (hβ : (e:ℝ)/64<β) (hθ : β<θ) (htop : θ<1)
    (ord : ThetaLocalPrimeCounts.Ordinary β) (hb : 0<b) (hC : 0<C)
    (ho : Ordinary θ 3 b) (hf : FivePrimeUpper θ C) (hr : ThetaTernaryResidualProfile.OrdinaryResidues θ)
    (hAP : ProgressionMangoldt) (y : ℝ) {d : ℝ} (hd : 0<d) :
    ∃ b' : ℝ, 0<b' ∧ Packed θ b' C y d := by
  obtain ⟨α,hα,hall⟩ := interval he ht hk hβ hθ htop ord hb hC ho hf hr hAP y hd
  refine ⟨α*b,mul_pos hα hb,from_second (mul_pos hα hb) hC
    (of_power (by positivity) (hβ.trans hθ) htop (ThetaShortPrimeInterval.exceptional_for he ht hk))
    (centered he ht hk hβ hθ htop ord) ?_ hf⟩
  filter_upwards [ho,hall] with n hc hh hn
  have hR := mul_le_mul_of_nonneg_left (hc hn) hα.le
  have hL : 0≤width n := add_nonneg zero_le_one (log_natCast_nonneg _)
  have hS := mul_le_mul_of_nonneg_right (hh hn) (pow_nonneg hL 3)
  linarith only [hR,hS]

#print axioms from_second
#print axioms original
end
end Arxiv.«2501.03234».ThetaEveryTargetMarkedTriples
