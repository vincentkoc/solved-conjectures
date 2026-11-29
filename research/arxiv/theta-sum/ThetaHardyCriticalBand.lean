import ThetaHardyBandTransfer
import ThetaHardyAllHeightBalance

/-! Layer-cake transfer on the canonical even grid in the original p log p normalization. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyCriticalBand
open ThetaSignedRowRemainder (evenRows)
open ThetaHardyBandLayers ThetaHardyThresholdSandwich
open ThetaHardySignedTailCounts ThetaHardyQuarterLabels ThetaHardyPrimeExceptionFilter

def band (p : ℕ) (V : ℕ → ℝ) (a b : ℝ) : ℝ :=
  ∑ h∈evenRows p,if a*√(p:ℝ)<V h ∧ V h≤b*√(p:ℝ) then V h else 0

lemma scale {p : ℕ} (pos : 0<p) (V : ℕ → ℝ) (a b : ℝ) :
    weight (evenRows p) (fun h => V h/√(p:ℝ)) a b/(√(p:ℝ)*log p)=band p V a b/((p:ℝ)*log p) := by
  have rt : 0<√(p:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr pos)
  have eq : weight (evenRows p) (fun h => V h/√(p:ℝ)) a b=band p V a b/√(p:ℝ) := by
    unfold weight band
    rw [sum_div]
    apply sum_congr rfl
    intro h _
    simp only [lt_div_iff₀ rt,div_le_iff₀ rt]
    split_ifs <;> simp
  rw [eq,div_div,←mul_assoc,mul_self_sqrt (Nat.cast_nonneg p)]

lemma finite_counts {p : ℕ} (pos : 0<p) (V : ℕ → ℝ) (x : ℝ) :
    tally (evenRows p) (fun h => V h/√(p:ℝ)) x=((evenRows p).filter fun h => x*√(p:ℝ)<V h).card := by
  rw [count]
  simp only [lt_div_iff₀ (sqrt_pos.mpr (Nat.cast_pos.mpr pos) : 0<√(p:ℝ))]

theorem unsigned {ι : Type*} {l : Filter ι} {p : ι → ℕ}
    (pr : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (P : Tendsto p l atTop) {a b : ℝ} (ha : 0<a) (ab : a≤b) :
    Tendsto (fun i => band (p i) (fun h => |(S' h (p i):ℝ)|) a b/((p i:ℝ)*log (p i:ℝ)))
      l (𝓝 (1/π^2*log (b/a))) := by
  let V i h := |(S' h (p i):ℝ)|
  have profile (x : ℝ) (hx : 0<x) :
      Tendsto (fun i => tally (evenRows (p i)) (fun h => V i h/√(p i:ℝ)) x/(√(p i:ℝ)*log (p i:ℝ)))
        l (𝓝 ((1/π^2)/x)) := by
    rw [div_div]
    apply (ThetaHardyAllHeightTails.original pr P hx).congr'
    filter_upwards [pr] with i pi
    rw [finite_counts pi.1.pos]
    rfl
  have D : ∀ᶠ i in l,0≤√(p i:ℝ)*log (p i:ℝ) := by
    filter_upwards [P.eventually_ge_atTop 1] with i hi
    exact mul_nonneg (sqrt_nonneg _) (log_nonneg (by exact_mod_cast hi))
  have L := ThetaHardyBandTransfer.original _ _ _ D profile ha ab
  apply L.congr'
  filter_upwards [pr] with i pi
  exact scale pi.1.pos _ _ _

theorem each_sign {a b : ℝ} (ha : 0<a) (ab : a≤b) (neg : Bool) :
    Tendsto (fun p : ℕ => band p (fun h => signValue neg*(S' h p:ℝ)) a b/((p:ℝ)*log p))
      primes (𝓝 (1/(2*π^2)*log (b/a))) := by
  let V (p h : ℕ) := signValue neg*(S' h p:ℝ)
  have profile (x : ℝ) (hx : 0<x) :
      Tendsto (fun p : ℕ => tally (evenRows p) (fun h => V p h/√(p:ℝ)) x/(√(p:ℝ)*log p))
        primes (𝓝 ((1/(2*π^2))/x)) := by
    rw [div_div]
    apply (ThetaHardyAllHeightBalance.counts hx neg).congr'
    filter_upwards [odd] with p pr
    rw [finite_counts pr.1.pos]
    rfl
  have D : ∀ᶠ p : ℕ in primes,0≤√(p:ℝ)*log p := by
    filter_upwards [odd] with p pr
    exact mul_nonneg (sqrt_nonneg _) (log_nonneg (by exact_mod_cast pr.1.one_lt.le))
  have L := ThetaHardyBandTransfer.original _ _ _ D profile ha ab
  apply L.congr'
  filter_upwards [odd] with p pr
  exact scale pr.1.pos _ _ _

end Arxiv.«2501.03234».ThetaHardyCriticalBand
#print axioms Arxiv.«2501.03234».ThetaHardyCriticalBand.unsigned
#print axioms Arxiv.«2501.03234».ThetaHardyCriticalBand.each_sign
