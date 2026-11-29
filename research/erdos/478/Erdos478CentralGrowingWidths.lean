import Erdos478CentralOneLossCounts
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! # Explicit growing depths with exponents approaching one third -/
namespace Erdos478.CentralWindows
open Finset
open scoped Classical
noncomputable section
open Filter Topology Real

def scale (r p : ℕ) := Nat.nthRoot (3*r+4) p
def width (r p : ℕ) := (scale r p)^r

theorem scale_grows (r : ℕ) : Tendsto (scale r) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (k^(3*r+4))] with p h
  exact (Nat.le_nthRoot_iff (by omega : 3*r+4≠0)).mpr h

theorem width_grows {r : ℕ} (hr : 0<r) : Tendsto (width r) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [(scale_grows r).eventually_ge_atTop k] with p h
  exact h.trans (Nat.le_self_pow (by omega : r≠0) _)

theorem width_eligible {r : ℕ} (hr : 0<r) : ∀ᶠ p : ℕ in atTop,
    2≤width r p ∧ 2*width r p<middle p ∧ admissible 1 (scale r) p (width r p) := by
  filter_upwards [(scale_grows r).eventually_ge_atTop (r+4)] with p large
  let z := scale r p
  let h := width r p
  have big : r+4≤z := large
  have hz : 2≤z := by omega
  have hh : 2≤h := hz.trans (Nat.le_self_pow (by omega : r≠0) z)
  have budget : h^3*z^4≤p := by
    have n : z^(3*r+4)≤p := Nat.pow_nthRoot_le (Or.inl (by omega : 3*r+4≠0))
    simpa only [Nat.mul_comm 3 r,pow_add,pow_mul,h,width,z] using n
  have mul := Nat.mul_le_mul (Nat.le_self_pow (by decide : 3≠0) h) (Nat.pow_le_pow_left hz 4)
  have sep : 2*h<middle p := by unfold middle; norm_num at mul;omega
  refine ⟨hh,sep,?_⟩
  have zr : (0:ℝ)<z := by exact_mod_cast (by omega : 0<z)
  have hr' : (1:ℝ)≤h := by exact_mod_cast (by omega : 1≤h)
  have eq : (h:ℝ)=(z:ℝ)^r := by simp [h,width,z]
  have logb : EndWindows.logDepth h≤(z:ℝ)^2 := by
    unfold EndWindows.logDepth
    calc
      _ ≤ log (4*(h:ℝ)) := log_le_log (by positivity) (by linarith)
      _ = log 4+(r:ℝ)*log z := by rw [eq,log_mul (by norm_num) (by positivity),log_pow]
      _ ≤ 4+(r:ℝ)*(z:ℝ) := by
        have lhs := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
        have rhs := log_le_sub_one_of_pos zr
        linarith only [lhs,mul_le_mul_of_nonneg_left rhs ((Nat.cast_nonneg r : (0:ℝ)≤r)),(Nat.cast_nonneg r : (0:ℝ)≤r)]
      _ ≤ _ := by
        have large' : (r:ℝ)+4≤z := by exact_mod_cast big
        nlinarith only [mul_le_mul_of_nonneg_right large' zr.le,zr,show (2:ℝ)≤z by exact_mod_cast hz]
  change (z:ℝ)^2*(h:ℝ)^3*EndWindows.logDepth h≤p
  calc
    _ ≤ (z:ℝ)^2*(h:ℝ)^3*(z:ℝ)^2 := mul_le_mul_of_nonneg_left logb (by positivity)
    _ = (h:ℝ)^3*(z:ℝ)^4 := by ring
    _ ≤ _ := by exact_mod_cast budget

theorem growing_one_loss_transfer {r : ℕ} (hr : 0<r)
    (classes : Tendsto (fun X : ℕ => ((selected (fun p => p%4=1) X).card:ℝ)/X.primeCounting)
      atTop (𝓝 (1/2:ℝ))) :
    Tendsto (fun X : ℕ => ((selected (fun p => deficit p (width r p)=1) X).card:ℝ)/X.primeCounting)
      atTop (𝓝 (1/2:ℝ)) :=
  one_loss_transfer (scale_grows r) ((width_eligible hr).mono fun _ h _ => h) classes

#print axioms width_eligible
#print axioms growing_one_loss_transfer
end
end Erdos478.CentralWindows
