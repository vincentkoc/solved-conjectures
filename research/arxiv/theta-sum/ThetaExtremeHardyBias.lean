import ThetaSignedExtremeSpectrum
import ThetaRowVariationLower

/-! Positive paired bias at the +1 unit class and a square-logarithmic lower bound. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaExtremeHardyBias
open ThetaHardyExtremeCutoff ThetaSignedExtremeSpectrum ThetaPrimitiveHardyInjection
open ThetaRowLabelPacking (Key keys cap)

def bias (H : ℕ) : ℝ := ∑ z ∈ labels H, plus z*weight z
def paired (z : ℕ × ℕ) : ℝ := ((plus z+plus z.swap)/2)*weight z

lemma swap_mem {H : ℕ} {z : ℕ × ℕ} (hz : z ∈ labels H) : z.swap ∈ labels H := by
  obtain ⟨u,b⟩ := z
  obtain ⟨hu,hb,ou,ob,hc,hq⟩ := spec.mp hz
  exact spec.mpr ⟨hb,hu,ob,ou,hc.symm,by simpa [mul_comm] using hq⟩

lemma plus_lower (z : ℕ × ℕ) : -1 ≤ plus z := by
  unfold plus parity
  split_ifs <;> norm_num

lemma plus_small {u b : ℕ} (h : u<b) (hu : u%2=1) : plus (u,b)=1 := by
  unfold plus parity
  simp [Nat.mod_eq_of_lt h,hu]

theorem nonneg {H : ℕ} {z : ℕ × ℕ} (hz : z ∈ labels H) : 0 ≤ paired z := by
  obtain ⟨u,b⟩ := z
  obtain ⟨_,_,ou,ob,hc,_⟩ := spec.mp hz
  have h : 0 ≤ plus (u,b)+plus (b,u) := by
    rcases lt_trichotomy u b with h | h | h
    · rw [plus_small h ou]
      linarith only [plus_lower (b,u)]
    · subst b
      have hu : u=1 := by simpa using hc
      simp [hu,plus]
    · rw [plus_small h ob]
      linarith only [plus_lower (u,b)]
  exact mul_nonneg (div_nonneg h (by norm_num)) (weight_nonneg _)

theorem sum_paired (H : ℕ) : bias H = ∑ z ∈ labels H, paired z := by
  have he : (∑ z ∈ labels H, plus z.swap*weight z) = ∑ z ∈ labels H, plus z*weight z := by
    apply sum_nbij' Prod.swap Prod.swap (fun _ h => swap_mem h) (fun _ h => swap_mem h)
      (by simp) (by simp)
    rintro ⟨u,b⟩ _
    simp [weight,mul_comm]
  unfold paired bias
  simp_rw [show ∀ z : ℕ × ℕ, (plus z+plus z.swap)/2*weight z=(plus z*weight z+plus z.swap*weight z)/2 by intros;ring]
  rw [← sum_div,sum_add_distrib,he]
  ring

def select (z : Key) : ℕ × ℕ := (z.1,2*(z.2.2+1)*z.1+z.2.1)

lemma pick {K : ℕ} {z : Key} (hz : z ∈ keys K 1) :
    select z ∈ labels (cap K) ∧ 4*ThetaSignedRowRemainder.weight z.1 z.2.2 ≤ paired (select z) := by
  obtain ⟨b,j,n⟩ := z
  obtain ⟨hb₃,hbK,ob,hj,hc,oj,hn⟩ := ThetaRowLabelPacking.spec.mp hz
  let v := 2*(n+1)*b+j
  have h₁ : b<v := by dsimp [v];nlinarith only [Nat.zero_le (n*b),Nat.zero_le j,hb₃]
  have hv : v ≤ (2*n+3)*b := by dsimp [v];nlinarith only [hj]
  have hprod : b*v ≤ cap K := by
    unfold cap
    calc
      _ ≤ ((2*n+3)*b)*b := by simpa [mul_comm] using Nat.mul_le_mul_right b hv
      _ ≤ ((2*K+3)*K)*K := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hbK) hbK
      _ = _ := by ring
  have hmod : v%b=j := by simp [v,Nat.add_mod,Nat.mod_eq_of_lt hj]
  have hvc : b.Coprime v := by simpa [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec b v,hmod] using hc
  have ov : v%2=1 := by
    rw [show v=2*((n+1)*b)+j by dsimp [v];ring]
    omega
  have hvH := (Nat.le_mul_of_pos_left v (by omega : 0<b)).trans hprod
  have hbH := (Nat.le_mul_of_pos_right b (by omega : 0<v)).trans hprod
  constructor
  · change (b,v) ∈ labels (cap K)
    exact spec.mpr ⟨⟨by omega,hbH⟩,⟨by omega,hvH⟩,ob,ov,hvc,hprod⟩
  · change 4*ThetaSignedRowRemainder.weight b n ≤ paired (b,v)
    have hsign : plus (v,b)=1 := by simp [plus,parity,hmod,oj,show b≠1 by omega]
    unfold paired
    simp only [Prod.swap_prod_mk,plus_small h₁ ob,hsign]
    norm_num
    unfold weight ThetaSignedRowRemainder.weight
    dsimp only
    push_cast
    have hbR : (0 : ℝ)<b := Nat.cast_pos.mpr (by omega)
    have hvR : (0 : ℝ)<v := Nat.cast_pos.mpr (by omega)
    have he : (v : ℝ) ≤ (2*(n : ℝ)+3)*b := by exact_mod_cast hv
    field_simp
    exact he

lemma inject {K : ℕ} : Set.InjOn select (keys K 1) := by
  rintro ⟨b,j,n⟩ hx ⟨d,i,m⟩ hy hh
  obtain ⟨hb,_,_,hj,_,_,_⟩ := ThetaRowLabelPacking.spec.mp hx
  obtain ⟨_,_,_,hi,_,_,_⟩ := ThetaRowLabelPacking.spec.mp hy
  obtain rfl : b=d := congrArg Prod.fst hh
  have he : 2*(n+1)*b+j=2*(m+1)*b+i := congrArg Prod.snd hh
  have hmod := congrArg (·%b) he
  simp [Nat.add_mod,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hi] at hmod
  subst i
  have he' : 2*(n+1)=2*(m+1) := Nat.eq_of_mul_eq_mul_right (by omega : 0<b) (by omega)
  obtain rfl : n=m := by omega
  rfl

theorem lower {L : ℕ} (hL : 8 ≤ (harmonic L : ℝ)) :
    (harmonic L : ℝ)^2/48 ≤ bias (cap (2*L+1)) := by
  let K := 2*L+1
  have hm := ThetaRowVariationLower.key_mass (s:=1) (by decide) hL
  have hs : (keys K 1).image select ⊆ labels (cap K) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (pick hz).1
  change _ ≤ bias (cap K)
  rw [sum_paired]
  calc
    _ ≤ 4*∑ z ∈ keys K 1, ThetaSignedRowRemainder.weight z.1 z.2.2 := by
      change _ ≤ 4*∑ z ∈ keys (2*L+1) 1, _
      linarith only [hm]
    _ ≤ ∑ z ∈ keys K 1, paired (select z) := by rw [mul_sum];exact sum_le_sum fun _ hz => (pick hz).2
    _ = ∑ z ∈ (keys K 1).image select, paired z := (sum_image inject).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ hz _ => nonneg hz)

#print axioms sum_paired
#print axioms lower
end Arxiv.«2501.03234».ThetaExtremeHardyBias
