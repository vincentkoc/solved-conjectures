import CunninghamJonesBoundedOrderCount
import Mathlib.Data.Nat.Log

/-! Almost every coefficient forces two growing common divisors for every reducible degree. -/
namespace CunninghamChain.JonesOrderSparsity
open ArithmeticFunction Finset Filter Topology
open scoped Classical

private theorem le_loglog {a N : ℕ} (h : 2^(2^a) ≤ N) : a ≤ Nat.log 2 (Nat.log 2 N) :=
  Nat.le_log_of_pow_le (by decide : 1 < 2) (Nat.le_log_of_pow_le (by decide : 1 < 2) h)

/-- A growing integral cutoff, with both logarithms to base two. -/
def cutoff (m : ℕ) : ℕ := Nat.log 2 (Nat.log 2 m) / 24 - 1

theorem cutoff_tendsto : Tendsto cutoff atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (2^(2^(24*(b+1))))] with m hm
  have h := le_loglog (a:=24*(b+1)) hm
  unfold cutoff
  omega

noncomputable def growingExceptions (N : ℕ) :=
  (range (N+1)).filter (fun m => exceptional (cutoff m) m)

private theorem cutoff_mono : Monotone cutoff := by
  intro a b hab
  have h := Nat.log_mono_right (b:=2) (Nat.log_mono_right (b:=2) hab)
  unfold cutoff
  omega

private theorem height_bound {N : ℕ} (hN : 2^(2^(24:ℕ)) ≤ N) :
    2^(2^(24*(cutoff N+1))) ≤ N := by
  have h := le_loglog (a:=24) hN
  apply Nat.pow_le_of_le_log ((Nat.pow_pos (by decide : 0<2)).trans_le hN).ne'
  apply Nat.pow_le_of_le_log (by
    have := Nat.le_log_of_pow_le (x:=2^24) (by decide : 1<2) hN
    have := Nat.pow_pos (by decide : 0<2) (n:=24)
    omega)
  unfold cutoff
  omega

private theorem count_at_cutoff (N : ℕ) :
    (growingExceptions N).card ≤ (exceptionsThrough (cutoff N) N).card := by
  apply card_le_card
  intro m hm
  obtain ⟨range,lo,j,hj,red,small⟩ := mem_filter.mp hm
  have bound := cutoff_mono (Nat.le_of_lt_succ (mem_range.mp range))
  exact mem_filter.mpr ⟨range,lo,j,hj,red,small.imp (·.trans bound) (·.trans bound)⟩

/-- A fourth-power bound for the union of all degrees at the growing coefficient cutoff. -/
theorem growing_count {N : ℕ} (hN : 2^(2^(24:ℕ)) ≤ N) :
    (growingExceptions N).card^4 ≤ 16*N^3 := by
  let B := cutoff N
  have height : 2^(2^(24*(B+1))) ≤ N := height_bound hN
  have hK : 2^(2^(3*(8*(B+1)))) ≤ N := by simpa only [←Nat.mul_assoc] using height
  have base := (count_at_cutoff N).trans (coefficient_count (K:=8) (by decide) hK)
  have blog : B^8 ≤ N := by
    calc
      B^8 ≤ (2^B)^8 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 8
      _ = 2^(B*8) := (pow_mul ..).symm
      _ ≤ 2^(2^(24*(B+1))) := by
        apply Nat.pow_le_pow_right (by decide)
        exact (show B*8 ≤ 24*(B+1) by omega).trans Nat.lt_two_pow_self.le
      _ ≤ N := height
  have rt : Nat.nthRoot 8 N ^ 8 ≤ N := Nat.pow_nthRoot_le (Or.inl (by decide))
  have ss : N.sqrt^8 ≤ N^4 := by
    simpa only [show (8:ℕ)=2*4 by decide,pow_mul, sq] using Nat.pow_le_pow_left (Nat.sqrt_le N) 4
  apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
  calc
    ((growingExceptions N).card^4)^2 = (growingExceptions N).card^8 := by rw [←pow_mul]
    _ ≤ (2*B*N.sqrt*Nat.nthRoot 8 N)^8 := Nat.pow_le_pow_left base 8
    _ = 2^8*B^8*N.sqrt^8*(Nat.nthRoot 8 N)^8 := by simp only [mul_pow]
    _ ≤ 2^8*N*N^4*N := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ blog) ss) rt
    _ = (16*N^3)^2 := by ring

/-- Natural density zero for coefficients admitting any reducible degree
with either common divisor below the growing cutoff. -/
theorem growing_density_zero :
    Tendsto (fun N : ℕ => ((growingExceptions N).card:ℝ)/N) atTop (𝓝 0) := by
  have roots : Tendsto (Nat.nthRoot 4) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b^4)] with N hN
    exact (Nat.le_nthRoot_iff (by decide : 4≠0)).mpr hN
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp roots)
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) _ (by simpa using inv.const_mul 2)
  filter_upwards [eventually_ge_atTop (2^(2^(24:ℕ))), roots.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with N hN hroot hpos
  have rc : (Nat.nthRoot 4 N)^4 ≤ N := Nat.pow_nthRoot_le (Or.inl (by decide))
  have bound : (growingExceptions N).card * Nat.nthRoot 4 N ≤ 2*N := by
    apply (Nat.pow_le_pow_iff_left (n:=4) (by decide)).mp
    rw [mul_pow]
    exact (Nat.mul_le_mul (growing_count hN) rc).trans_eq (by ring)
  change _ ≤ 2*(Nat.nthRoot 4 N:ℝ)⁻¹
  rw [←div_eq_mul_inv,div_le_div_iff₀ (by exact_mod_cast hpos : (0:ℝ)<N)
    (by exact_mod_cast hroot : (0:ℝ)<Nat.nthRoot 4 N)]
  exact_mod_cast bound

#print axioms cutoff_tendsto
#print axioms growing_count
#print axioms growing_density_zero
end CunninghamChain.JonesOrderSparsity
