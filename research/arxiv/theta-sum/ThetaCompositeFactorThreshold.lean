import ThetaCompositePowers

/-! Large sets of distinct prime factors force quantitative negative values
of the original signed theta sum at odd integer denominators. -/
namespace Arxiv.«2501.03234».ThetaCompositeFactorThreshold
open Finset Real ThetaCompositeFourier ThetaCompositePowers
noncomputable section

theorem factor_lower {n P : ℕ} (hn : 0<n) (hP : 2≤P) (s : Finset ℕ)
    (hs : ∀ p∈s,p.Prime ∧ p∣n ∧ P≤p) :
    (2-1/(P:ℝ))^s.card ≤ (gcdMass n:ℝ)/n := by
  classical
  let g (p : ℕ) := 1+(n.factorization p:ℝ)*(1-1/(p:ℝ))
  have he : (gcdMass n:ℝ)/n=∏ p∈n.primeFactors,g p := by
    simpa only [pow_one,Nat.cast_one,one_mul,g] using gcdMass_power_product hn.ne' 1
  have sub : s⊆n.primeFactors := fun p hp => Nat.mem_primeFactors.mpr ⟨(hs p hp).1,(hs p hp).2.1,hn.ne'⟩
  have lower (p : ℕ) (hp : p∈n.primeFactors) : 1-1/(p:ℝ)≤(n.factorization p:ℝ)*(1-1/(p:ℝ)) := by
    have h₁ : 1≤(n.factorization p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have h₂ : (1:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) h₂ |>.trans_eq (by norm_num)))
  have hP' : (1:ℝ)≤P := by exact_mod_cast (show 1≤P by omega)
  rw [he,← Finset.prod_const (s:=s) (b:=2-1/(P:ℝ))]
  calc _ ≤ ∏ p∈s,g p := by
          apply prod_le_prod (fun _ _ => by have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hP';rw [div_one] at h;linarith)
          intro p hp
          have h := one_div_le_one_div_of_le (by positivity : 0<(P:ℝ)) (show (P:ℝ)≤p by exact_mod_cast (hs p hp).2.2)
          dsimp only [g];linarith only [h,lower p (sub hp)]
       _ ≤ _ := by
          apply prod_le_prod_of_subset_of_one_le sub
          · intro p hp
            have hh := (hs p hp).1.one_le
            have hrec := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (show (1:ℝ)≤p by exact_mod_cast hh)
            rw [div_one] at hrec
            dsimp only [g]; exact add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hrec))
          intro p hp _
          have hh : (1:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
          have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hh
          rw [div_one] at h
          dsimp [g];nlinarith only [h,lower p hp]

theorem below {n P : ℕ} (hn : 1<n) (ho : Odd n) (hP : 2≤P) (s : Finset ℕ)
    (hs : ∀ p∈s,p.Prime ∧ p∣n ∧ P≤p) {B : ℝ} (hB : 0≤B)
    (hbig : 1+16*(1+log n)^2+4*B≤(2-1/(P:ℝ))^s.card) :
    (S n:ℝ)/n≤ -B := by
  have hm := hbig.trans (factor_lower (by omega) hP s hs)
  have herr := (le_abs_self _).trans (log_error hn ho)
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hn'
  have hg : 0≤(gcdMass n:ℝ)/n-1 := by linarith only [hm,hB,sq_nonneg (1+log n)]
  have hprod := mul_le_mul_of_nonneg_right (show (1:ℝ)/4≤(1-1/(n:ℝ))/2 by linarith only [hi]) hg
  linarith only [herr,hprod,hm]

theorem negative {n P : ℕ} (hn : 1<n) (ho : Odd n) (hP : 2≤P) (s : Finset ℕ)
    (hs : ∀ p∈s,p.Prime ∧ p∣n ∧ P≤p) {A : ℝ} (hA : 0≤A)
    (hbig : 1+4*(4+A)*(1+log n)^2≤(2-1/(P:ℝ))^s.card) :
    (S n:ℝ)/n≤ -A*(1+log n)^2 := by
  rw [neg_mul]
  apply below hn ho hP s hs (mul_nonneg hA (sq_nonneg _))
  linarith only [hbig]

#print axioms negative
end
end Arxiv.«2501.03234».ThetaCompositeFactorThreshold
