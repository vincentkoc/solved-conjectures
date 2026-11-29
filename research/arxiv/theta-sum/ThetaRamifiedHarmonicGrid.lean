import ThetaShortPrimeDiagonal
import ThetaExactPrimitivePopulation

/-! An upper Gram bound for any subset of the harmonic product grid at a composite conductor. -/
namespace Arxiv.«2501.03234».ThetaRamifiedHarmonicGrid
open Finset Real DirichletCharacter ThetaHarmonicProductGrid ThetaShortPrimeDiagonal
open ThetaPrimitiveMomentLower ThetaCharacterPolynomialEnergy ThetaConductorHarmonicTail
noncomputable section

def cost (q N : ℕ) : ℝ := 2*q.divisors.card*(N:ℝ)^2*(harmonic N:ℝ)^4
def poly {q : ℕ} (u : Finset ℕ) (χ : DirichletCharacter ℂ q) := ∑ n∈u,χ (n:ZMod q)/(n:ℂ)
def gridSum {q : ℕ} (s : Finset (ℕ×ℕ)) (χ : DirichletCharacter ℂ q) :=
    ∑ u∈s,(w u:ℂ)*χ (label u:ZMod q)

theorem expand {q : ℕ} (u : Finset ℕ) (χ : DirichletCharacter ℂ q) : poly u χ^2=gridSum (u×ˢu) χ := by
  rw [poly,pow_two]
  simp [gridSum,sum_product,w,label,ThetaHarmonicCollisions.coeff,Nat.cast_mul,map_mul,div_eq_mul_inv,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring

variable {q : ℕ} [NeZero q]

theorem estimate {N : ℕ} (s : Finset (ℕ×ℕ)) (hs : s⊆grid N) :
    ∑ χ∈good q,‖gridSum s χ‖^2 ≤ (good q).card*ThetaShortPrimeDiagonal.diag s+cost q N := by
  let K := 2*(q.divisors.card:ℝ)*(N:ℝ)^2
  have hK : 0≤K := by dsimp [K];positivity
  have wn (i) : 0≤w i := by unfold w ThetaHarmonicCollisions.coeff;positivity
  have small (i) (hi : i∈s) : label i≤N^2 := by
    obtain ⟨a,b⟩ := mem_product.mp (hs hi)
    exact (Nat.mul_le_mul (mem_Ico.mp a).2.le (mem_Ico.mp b).2.le).trans_eq (sq N).symm
  have pt (i) (hi : i∈s) (j) (hj : j∈s) :
      (w i*w j)*(corr (good q) (label i) (label j)).re ≤
      (good q).card*term i j+K*(w i*w j) := by
    have hw := mul_nonneg (wn i) (wn j)
    by_cases e : label i=label j
    · rw [term,if_pos e,e]
      have h := mul_le_mul_of_nonneg_left (ThetaShortPrimitiveKernel.diagonal (good q) (label j)) hw
      linarith only [h,mul_nonneg hK hw]
    · rw [term,if_neg e,mul_zero,zero_add,mul_comm K]
      apply mul_le_mul_of_nonneg_left _ hw
      apply (Complex.re_le_norm _).trans ((ThetaShortPrimitiveKernel.off_diagonal e (pos (hs hj))).trans _)
      have h : (label i:ℝ)+label j≤2*(N:ℝ)^2 := by
        exact_mod_cast (show label i+label j≤2*N^2 by linarith only [small i hi,small j hj])
      exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by dsimp [K];ring)
  rw [show (∑ χ∈good q,‖gridSum s χ‖^2)=_ from identity (good q) s label w]
  have a := sum_le_sum (fun i hi => sum_le_sum (pt i hi))
  simp only [sum_add_distrib,←mul_sum] at a
  rw [←sum_mul,←sq] at a
  have U := (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => wn j)).trans (ThetaHarmonicProductGrid.total N)
  have P := (pow_le_pow_left₀ (sum_nonneg (fun i _ => wn i)) U 2).trans_eq (by ring : ((harmonic N:ℝ)^2)^2=(harmonic N:ℝ)^4)
  exact a.trans (add_le_add_right (mul_le_mul_of_nonneg_left P hK) _)

theorem gap {M N : ℕ} (hN : 0<N) {s : Finset ℕ} (hm : Ico 1 M⊆s) (hn : s⊆Ico 1 N) :
    ∑ χ∈good q,‖shortSum N χ^2-poly s χ^2‖^2 ≤ (good q).card*(diagonal N-diagonal M)+cost q N := by
  have hl : grid M⊆s×ˢs := product_subset_product hm hm
  have hu : s×ˢs⊆grid N := product_subset_product hn hn
  have eq (χ : DirichletCharacter ℂ q) : shortSum N χ^2-poly s χ^2=gridSum (grid N\(s×ˢs)) χ := by
    rw [expand,ThetaShortPrimitiveFourth.product_expansion χ hN]
    exact (eq_sub_of_add_eq (sum_sdiff (f:=fun u => (w u:ℂ)*χ (label u:ZMod q)) hu)).symm
  simp_rw [eq]
  apply (estimate _ sdiff_subset).trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_sub_iff_add_le.mpr
  have H : diagonal M≤ThetaShortPrimeDiagonal.diag (s×ˢs) :=
    (le_add_of_nonneg_left (sum_nonneg (fun i _ => sum_nonneg (fun j _ => term_nonneg i j)) :
      0≤ThetaShortPrimeDiagonal.diag ((s×ˢs)\grid M))).trans (remainder hl)
  exact (add_le_add_right H _).trans (remainder hu)

#print axioms expand
#print axioms estimate
#print axioms gap
end
end Arxiv.«2501.03234».ThetaRamifiedHarmonicGrid
