import Erdos478SimultaneousWindowMoments
import Erdos478WindowPowerTolerance
import Erdos478PrimeFractionTransfer

/-! # The worst positive factorial window below the cube-root scale -/
namespace Erdos478.PrimeSpacing
open Finset Filter Real Topology LocalSpacing WindowAverage
open scoped Classical
noncomputable section

private theorem excess_sq (n : ℕ) : ((n-1:ℕ):ℝ)^2≤2*(n.choose 2:ℝ) := by
  cases n with
  | zero => norm_num
  | succ n =>
    rw [Nat.cast_choose_two]
    simp only [Nat.succ_sub_one,Nat.cast_succ]
    nlinarith only [Nat.cast_nonneg (α:=ℝ) n]

private theorem deficit_square {p a H : ℕ} {c : ℝ} (good : AllWindowMoments c p)
    (ha : 1≤a) (endpt : a+H<p) :
    ((pairEnergy p a H-1:ℕ):ℝ)^2*p ≤ 2*(H:ℝ)^5*(log p)^c := by
  have left := mul_le_mul_of_nonneg_right (excess_sq (pairEnergy p a H)) (Nat.cast_nonneg (α:=ℝ) p)
  have right := good a H ha endpt
  linarith only [left,right]

/-- All missing values in a window are bounded by an explicit square root,
including a single exceptional pair at short fixed spans. -/
theorem window_loss_bound {p a H : ℕ} {c : ℝ} (hp : p.Prime) (good : AllWindowMoments c p)
    (ha : 1≤a) (endpt : a+H<p) :
    (loss p a H:ℝ)≤1+sqrt (2*(H:ℝ)^5*(log p)^c/p) := by
  have bound := le_sqrt_of_sq_le ((le_div_iff₀ (Nat.cast_pos.mpr hp.pos : (0:ℝ)<p)).mpr (deficit_square good ha endpt))
  have hh : loss p a H≤1+(pairEnergy p a H-1) := by have := loss_le_energy p a H;omega
  have cast : (loss p a H:ℝ)≤1+((pairEnergy p a H-1:ℕ):ℝ) := by exact_mod_cast hh
  linarith only [cast,bound]

theorem window_image_tolerance {p a H : ℕ} {c δ : ℝ} (hp : p.Prime) (good : AllWindowMoments c p)
    (ha : 1≤a) (endpt : a+H<p) (hδ : 0≤δ) (cost : 2*(H:ℝ)^3*(log p)^c ≤ p*δ^2) :
    (H:ℝ)≤(windowValues p a H).card+H*δ := by
  have big := mul_le_mul_of_nonneg_left cost (show 0≤(H:ℝ)^2 by positivity)
  have prod := deficit_square good ha endpt
  have sq : ((pairEnergy p a H-1:ℕ):ℝ)^2≤((H:ℝ)*δ)^2 := by
    apply (mul_le_mul_iff_of_pos_right (Nat.cast_pos.mpr hp.pos : (0:ℝ)<p)).mp
    linarith only [big,prod]
  have h := (sq_le_sq₀ (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hδ)).mp sq
  have num := loss_le_energy p a H
  unfold loss at num
  have size : H≤(windowValues p a H).card+(pairEnergy p a H-1) := by omega
  have cast : (H:ℝ)≤(windowValues p a H).card+((pairEnergy p a H-1:ℕ):ℝ) := by exact_mod_cast size
  linarith only [cast,h]

/-- The image contains at least H(1-p⁻ᵞ) residues at every start and every
span H at most pᵘ. -/
def AccurateWindows (u γ : ℝ) (p : ℕ) : Prop :=
  ∀ a H : ℕ, 1≤a → a+H<p → (H:ℝ)≤(p:ℝ)^u →
    (H:ℝ)*(1-(p:ℝ)^(-γ))≤(windowValues p a H).card

theorem subcritical_windows_density {u γ : ℝ} (small : 3*u+2*γ<1) :
    Tendsto (fun X => primeFraction X (AccurateWindows u γ)) atTop (𝓝 1) := by
  apply eventual_prime_fraction (all_window_moments_density (by norm_num : (2:ℝ)<3))
  filter_upwards [uniform_power_scale small 3] with p rate
  intro prime ok a H ha endpt hH
  have h := window_image_tolerance prime ok ha endpt (Real.rpow_nonneg (Nat.cast_nonneg p) (-γ)) (rate H hH)
  linarith only [h]

#print axioms window_loss_bound
#print axioms window_image_tolerance
#print axioms AccurateWindows
#print axioms subcritical_windows_density
end
end Erdos478.PrimeSpacing
