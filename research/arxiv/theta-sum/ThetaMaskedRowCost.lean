import ThetaCoordinateRestriction

/-! Absolute row cost for any subset of numerators inside a contracted triangle. -/
namespace Arxiv.«2501.03234».ThetaMaskedRowCost
open Finset Real ThetaCoordinateRestriction ThetaCotangentTriangle ThetaReciprocalCutoff
open ThetaContractedThetaRows (start)
open ThetaDivisorLogMean (log_nonneg_nat)
open ThetaRemainingNegativeRows (inside)
open ThetaPrimeSupportEnvelope (envelope)
noncomputable section

theorem envelope_sum (p : ℕ) {P : Finset ℕ} (hP : ∀ q∈P,q.Prime) (f : ℕ → ℝ) (hf : ∀ d,0≤f d) :
    ∑ j∈inside p P,f (2*j+1)≤∑ d∈(envelope P p).divisors,f d := by
  let I := inside p P
  let u := fun j : ℕ => 2*j+1
  have hi : Set.InjOn u I := by intro i _ j _ h;dsimp [u] at h;omega
  have hmap : I.image u⊆(envelope P p).divisors := by
    intro d hd;obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (show j∈inside p P from hj)
    have hj' := mem_range.mp h₁
    exact Nat.mem_divisors.mpr ⟨ThetaPrimeSupportEnvelope.captures (by dsimp [u];omega)
      (by dsimp [u];omega) h₂,(ThetaPrimeSupportEnvelope.positive hP p).ne'⟩
  have h := sum_le_sum_of_subset_of_nonneg (f:=f) hmap (fun d _ _ => hf d)
  rwa [sum_image hi] at h

theorem pointwise {p Y j : ℕ} (hY : 0<Y) (hj : j<p/2) (C : Finset ℕ) :
    |row p Y C j|≤2*(p:ℝ)*((1+log (2*(j:ℝ)+1))/(2*(j:ℝ)+1)) := by
  let u := 2*j+1
  have hu : 0<u := by dsimp [u];omega
  have hul : u<p := by dsimp [u];omega
  have hp : 0<(p:ℝ) := Nat.cast_pos.mpr (hu.trans hul)
  have hw := (weight_pos hu hul).le
  have hK : start j Y≤j := (ThetaContractedOddIndices.edges hY j).2.1
  let f := fun k => if k∈C then weight p (2*k+1)*(reciprocalSign p u (2*k+1):ℝ) else 0
  have he : row p Y C j=2/(p:ℝ)*weight p u*∑ k∈range (start j Y),f k := by
    unfold row cell;rw [mul_sum];apply sum_congr rfl;intro k _;dsimp [f,u];split_ifs <;> simp
  have H : |∑ k∈range (start j Y),f k|≤(p:ℝ)*harmonic j := by
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans _ (weight_mass (p:=p) hj.le)
    apply (sum_le_sum (g:=fun k => weight p (2*k+1)) _).trans
    · exact sum_le_sum_of_subset_of_nonneg (range_mono hK) (fun k hk _ => by
        have := mem_range.mp hk;exact (weight_pos (by omega) (by omega)).le)
    · intro k hk
      have h := (mem_range.mp hk).trans_le hK
      have h₀ := (weight_pos (p:=p) (by omega : 0<2*k+1) (by omega)).le
      dsimp [f];split_ifs
      · rw [abs_mul,abs_of_nonneg h₀];unfold reciprocalSign;split_ifs <;> norm_num
      · simpa using h₀
  have hh : (harmonic j:ℝ)≤1+log (u:ℝ) := by
    rcases j with _|j
    · norm_num [u,harmonic]
    · apply (harmonic_le_one_add_log _).trans
      apply add_le_add_right
      exact log_le_log (by positivity) (by dsimp [u];push_cast;linarith)
  rw [he,abs_mul,abs_of_nonneg (mul_nonneg (by positivity) hw)]
  apply (mul_le_mul_of_nonneg_left H (mul_nonneg (by positivity) hw)).trans
  calc 2/(p:ℝ)*weight p u*(p*harmonic j) ≤ 2/p*(p/u)*(p*(1+log (u:ℝ))) := by
         have hhar : 0≤(harmonic j:ℝ) := by unfold harmonic;positivity
         exact mul_le_mul (mul_le_mul_of_nonneg_left (weight_le hu hul) (by positivity))
           (mul_le_mul_of_nonneg_left hh hp.le) (mul_nonneg hp.le hhar) (by positivity)
       _ = _ := by dsimp [u];push_cast;field_simp

theorem aggregate {p Y : ℕ} (hY : 0<Y) (C : Finset ℕ) {P : Finset ℕ} (hP : ∀ q∈P,q.Prime) :
    |mass p Y (inside p P) C|≤2*(p:ℝ)*ThetaDivisorLogMean.logMass (envelope P p) := by
  let f := fun d : ℕ => (1+log (d:ℝ))/d
  have hf (d : ℕ) : 0≤f d := div_nonneg (by linarith only [log_nonneg_nat d]) (by positivity)
  unfold mass
  apply (abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ j∈inside p P,2*(p:ℝ)*f (2*j+1) := by
           apply sum_le_sum;intro j hj
           simpa only [f,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
             pointwise hY (mem_range.mp (mem_filter.mp hj).1) C
       _ = 2*(p:ℝ)*∑ j∈inside p P,f (2*j+1) := (mul_sum ..).symm
       _ ≤ _ := mul_le_mul_of_nonneg_left (envelope_sum p hP f hf) (by positivity)

#print axioms envelope_sum
#print axioms pointwise
#print axioms aggregate
end
end Arxiv.«2501.03234».ThetaMaskedRowCost
