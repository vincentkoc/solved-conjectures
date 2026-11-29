import ThetaHorizontalPositiveKernel
import ThetaPrimorialPrimeRows

/-! Aligned short divisors contribute positive mass to the horizontal frequency kernel. -/
namespace Arxiv.«2501.03234».ThetaAlignedKernelMass
open Finset Complex Real ThetaAdditiveReciprocity ThetaHorizontalPositiveKernel
open ThetaPrimorialPrimeRows ThetaShortDivisorEuler
noncomputable section

theorem close {p d i M : ℕ} (hd : 0<d) (h : p ≡ 1 [MOD 4*d]) (hi : i<M) (hM : 4*M≤d) :
    ‖row p (d-1) (i:ℤ)-1‖≤1/2 := by
  have hd' : d-1+1=d := by omega
  let L := 4*(d-1+1)
  let : NeZero L := ⟨by dsimp [L];omega⟩
  have hc : (p:ZMod L)=1 := by
    apply (show (p:ZMod L)=(1:ℕ) from (ZMod.natCast_eq_natCast_iff ..).mpr (by simpa only [L,hd'] using h)).trans
    simp
  let x := -(2*Real.pi*(i:ℝ)/(L:ℝ))
  have hr : row p (d-1) (i:ℤ)=Complex.exp (Complex.I*(x:ℂ)) := by
    change ZMod.stdAddChar (-((i:ℤ):ZMod L)*(p:ZMod L)⁻¹)=_
    simp only [hc,ZMod.inv_one,mul_one]
    rw [← Int.cast_neg,ZMod.stdAddChar_coe]
    congr 1
    dsimp only [x]
    push_cast
    ring
  rw [hr]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  have hL : 0<(L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hL' : (L:ℝ)=4*(d:ℝ) := by simp [L,hd']
  rw [Real.norm_eq_abs,show |x|=2*Real.pi*i/L by dsimp [x];rw [abs_neg,abs_of_nonneg (by positivity)]]
  apply (div_le_iff₀ hL).mpr
  rw [hL']
  have hi' : (i:ℝ)≤M := by exact_mod_cast hi.le
  have hM' : 4*(M:ℝ)≤d := by exact_mod_cast hM
  nlinarith only [hM',hi',mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg (α:=ℝ) i)]

theorem lower {p d M : ℕ} (hd : 0<d) (h : p ≡ 1 [MOD 4*d]) (hM : 4*M≤d) :
    (M:ℝ)/2≤‖packet p (d-1) M‖ := by
  have he (i : ℕ) (hi : i∈range M) : 1/2≤(row p (d-1) (i:ℤ)).re := by
    have H := close hd h (mem_range.mp hi) hM
    have R := Complex.abs_re_le_norm (row p (d-1) (i:ℤ)-1)
    rw [Complex.sub_re,Complex.one_re] at R
    have := (abs_le.mp (R.trans H)).1
    linarith
  apply le_trans _ (Complex.re_le_norm _)
  simp only [packet,Complex.re_sum]
  calc
    _ = ∑ _i∈range M,(1/2:ℝ) := by simp;ring
    _ ≤ _ := sum_le_sum he

def good (n N M : ℕ) := (divisorsTo n N).filter (fun d => 4*M≤d)

theorem many (n N M : ℕ) : (divisorsTo n N).card≤(good n N M).card+4*M := by
  let s := divisorsTo n N
  have hs : s.filter (fun d => ¬4*M≤d) ⊆ range (4*M) :=
    fun d hd => mem_range.mpr (lt_of_not_ge (mem_filter.mp hd).2)
  have hh := card_le_card hs
  rw [card_range] at hh
  have eq := card_filter_add_card_filter_not (s:=s) (fun d => 4*M≤d)
  change s.card≤(s.filter (fun d => 4*M≤d)).card+4*M
  omega

theorem mass {p n N M : ℕ} (h : p ≡ 1 [MOD modulus n N]) :
    (good n N M).card*((M:ℝ)/2)^2 ≤ ∑ i∈range N,‖packet p i M‖^2 := by
  let g := good n N M
  let f (d : ℕ) := d-1
  have hp {d : ℕ} (hd : d∈g) : 0<d := Nat.pos_of_mem_divisors (mem_filter.mp (mem_filter.mp hd).1).1
  have hm {d : ℕ} (hd : d∈g) : f d∈range N := by
    have hd' := (mem_filter.mp (mem_filter.mp hd).1).2
    dsimp [f];rw [mem_range];have := hp hd;omega
  have hsub : g.image f⊆range N := by
    intro i hi;obtain ⟨d,hd,rfl⟩ := mem_image.mp hi;exact hm hd
  have hinj : Set.InjOn f g := by
    intro d hd e he h'
    have := hp hd;have := hp he;dsimp [f] at h';omega
  calc
    _ = ∑ _d∈g,((M:ℝ)/2)^2 := by simp [g]
    _ ≤ ∑ d∈g,‖packet p (f d) M‖^2 := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd',hM⟩ := mem_filter.mp hd
      have hdn := Nat.dvd_of_mem_divisors (mem_filter.mp hd').1
      have h₄ : 4*d∣modulus n N := (Nat.mul_dvd_mul_left 4 hdn).trans ⟨2*N^2,by unfold modulus;ring⟩
      exact pow_le_pow_left₀ (by positivity) (lower (hp hd) (Nat.ModEq.of_dvd h₄ h) hM) 2
    _ = ∑ i∈g.image f,‖packet p i M‖^2 := by rw [sum_image (fun a ha b hb he => hinj ha hb he)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (by intros;positivity)

#print axioms close
#print axioms lower
#print axioms mass
end
end Arxiv.«2501.03234».ThetaAlignedKernelMass
