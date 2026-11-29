import ThetaPairedRowExcision
import ThetaDivisibleDiagonal

/-! The short original rows supply one quarter of p log p to within a linear error. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaShortHardySubtotal
open ThetaPairedRowExcision ThetaRationalRows ThetaDivisibleDiagonal ThetaSignedRowRemainder
open ThetaDiagonal (U rep)

def count (p : ℕ) := p.sqrt/2
def short (p : ℕ) := (range (count p)).image fun j => p-(2*j+1)

lemma small {p j : ℕ} (hj : j<count p) : 2*j+1<p.sqrt := by unfold count at hj;omega

lemma subset {p : ℕ} (hp : p%2=1) : short p ⊆ evenRows p := by
  intro h hh
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
  have h := (small (mem_range.mp hj)).trans_le (Nat.sqrt_le_self p)
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,Nat.even_iff.mpr (by omega)⟩

theorem single {p a : ℕ} [Fact p.Prime] (hp : p%2=1) (ha : a%2=1) (hl : a<p) :
    |(S' (p-a) p : ℝ)-(p : ℝ)/a| ≤ a+1 := by
  have hz : 0<a := by omega
  let A := ZMod.unitOfCoprime a (ThetaRationalRowLabels.small_coprime Fact.out hz hl)
  have he : rep A=a := ZMod.val_natCast_of_lt hl
  have ht := row_eq_S' (a:=A) hp (mem_filter.mpr ⟨mem_univ _,by rwa [he]⟩)
  rw [he] at ht
  have h := ThetaRationalRowApproximation.row_error ha (v:=1) (by decide) (by simp) hp A 1
    (ZMod.coe_unitOfCoprime _ _) (by simp)
  simpa [ht] using h

theorem approximation {p : ℕ} [Fact p.Prime] (hp : p%2=1) :
    |subtotal p (fun _ => 0) (short p)-(p : ℝ)*oddHarmonic (count p)| ≤ p := by
  have hi : Set.InjOn (fun j => p-(2*j+1)) (range (count p)) := by
    intro i hi j hj he
    change p-(2*i+1)=p-(2*j+1) at he
    have h₁ := (small (mem_range.mp hi)).trans_le (Nat.sqrt_le_self p)
    have h₂ := (small (mem_range.mp hj)).trans_le (Nat.sqrt_le_self p)
    omega
  unfold subtotal short oddHarmonic
  rw [sum_image hi,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ range (count p), (2*(count p : ℝ)) := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      have h := single hp (a:=2*j+1) (by omega) ((small hj').trans_le (Nat.sqrt_le_self p))
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,sub_zero,div_eq_mul_inv] at h ⊢
      have hj'' : (j : ℝ)+1 ≤ count p := by exact_mod_cast hj'
      linarith only [h,hj'']
    _ ≤ _ := by
      simp only [sum_const,card_range,nsmul_eq_mul]
      have hq := Nat.sqrt_le' p
      have hc : 2*count p ≤ p.sqrt := by unfold count; omega
      have he := (Nat.pow_le_pow_left hc 2).trans hq
      exact_mod_cast (by nlinarith only [he,Nat.zero_le (count p^2)] : count p*(2*count p) ≤ p)

theorem harmonic_center {p : ℕ} (hp : 0<p) :
    |oddHarmonic (count p)-log p/4| ≤ 2 := by
  have hpos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hs : (0 : ℝ)<sqrt p := sqrt_pos.mpr hpos
  have hh := oddHarmonic_log (count p)
  have h₁ : (p.sqrt : ℝ) ≤ sqrt p := le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' p)
  have h₂ : sqrt (p : ℝ) ≤ (p.sqrt : ℝ)+1 := by
    have h : (p : ℝ) ≤ ((p.sqrt : ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' p).le
    exact (sqrt_le_iff.mpr ⟨by positivity,h⟩)
  have hLow : sqrt (p : ℝ) ≤ 2*((count p : ℝ)+1) := by
    have h : p.sqrt+1 ≤ 2*(count p+1) := by unfold count;omega
    exact h₂.trans (by exact_mod_cast h)
  have hHigh : (count p : ℝ)+1 ≤ 2*sqrt p := by
    have h : (count p : ℝ) ≤ p.sqrt := by exact_mod_cast Nat.div_le_self p.sqrt 2
    have hP : 1 ≤ sqrt (p : ℝ) := by simpa using sqrt_le_sqrt (show (1 : ℝ) ≤ p by exact_mod_cast hp)
    linarith
  have a := log_le_log hs hLow
  have b := log_le_log (by positivity : 0<(count p : ℝ)+1) hHigh
  have hc : (count p : ℝ)+1 ≠ 0 := by positivity
  rw [log_mul (by norm_num : (2 : ℝ)≠0) hc,log_sqrt hpos.le] at a
  rw [log_mul (by norm_num : (2 : ℝ)≠0) hs.ne',log_sqrt hpos.le] at b
  have hl := log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
  apply abs_le.mpr
  constructor <;> linarith only [a,b,hl,hh.1,hh.2]

theorem quarter {p : ℕ} [Fact p.Prime] (hp : p%2=1) :
    |subtotal p (fun _ => 0) (short p)-(p : ℝ)*log p/4| ≤ 3*p := by
  have h := harmonic_center (Fact.out : p.Prime).pos
  have he := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) p)
  have hh := abs_sub_le (subtotal p (fun _ => 0) (short p)) ((p : ℝ)*oddHarmonic (count p)) ((p : ℝ)*log p/4)
  have he' : |(p : ℝ)*oddHarmonic (count p)-(p : ℝ)*log p/4| ≤ 2*p := by
    rw [show (p : ℝ)*oddHarmonic (count p)-(p : ℝ)*log p/4 = p*(oddHarmonic (count p)-log p/4) by ring,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p)]
    linarith only [he]
  linarith only [hh,approximation hp,he']

#print axioms single
#print axioms quarter
end Arxiv.«2501.03234».ThetaShortHardySubtotal
