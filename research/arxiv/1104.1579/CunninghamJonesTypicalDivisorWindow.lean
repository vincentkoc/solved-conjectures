import CunninghamJonesTypicalDivisorDensity
import CunninghamJonesTypicalDivisorCost
import CunninghamJonesCompositePowerWindow

/-! A density-one set of odd degrees works simultaneously under a growing subpower enlargement. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Nat Real Filter
open scoped Classical Topology
noncomputable section

def divisorWindow (H : ℕ→ℕ) (j t : ℕ) : Prop :=
  let L := Nat.log 2 t
  4096*j≤L*2^(H (Nat.log 2 L))

def divisorStable (H : ℕ→ℕ) (t : ℕ) : Prop := ∀ j : ℕ, Odd j →
  hasOrderDivisor (H (Nat.log 2 j)) j → divisorWindow H j t →
    Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ))

theorem typical_odd_divisors (H : ℕ→ℕ) (mon : Monotone H) (grow : Tendsto H atTop atTop)
    (slow : Tendsto (fun n : ℕ => (H n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (((oddParameters X).filter (fun j => hasOrderDivisor (H (Nat.log 2 j)) j)).card:ℝ)/
      (oddParameters X).card) atTop (𝓝 1) := by
  apply complement_density
  have zero := (degree_failure_density H mon grow slow).const_mul (4:ℝ)
  rw [mul_zero] at zero
  apply squeeze_zero' (Eventually.of_forall fun X => by positivity) _ zero
  filter_upwards [eventually_ge_atTop (8:ℕ)] with X big
  have sub : (oddParameters X).filter (fun j => ¬hasOrderDivisor (H (Nat.log 2 j)) j)⊆lowOrderDegrees H X :=
    fun j h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have denom : X≤4*(oddParameters X).card := by rw [odd_parameter_count];omega
  have op : 0<((oddParameters X).card:ℝ) := by exact_mod_cast (by omega : 0<(oddParameters X).card)
  have xp : 0<(X:ℝ) := by exact_mod_cast (by omega : 0<X)
  change _ ≤ 4*(_/(X:ℝ))
  rw [mul_div_assoc',div_le_div_iff₀ op xp]
  have count := (by exact_mod_cast card_le_card sub :
    (((oddParameters X).filter (fun j => ¬hasOrderDivisor (H (Nat.log 2 j)) j)).card:ℝ)≤(lowOrderDegrees H X).card)
  have den : (X:ℝ)≤4*(oddParameters X).card := by exact_mod_cast denom
  exact (mul_le_mul_of_nonneg_right count xp.le).trans (by
    nlinarith only [mul_le_mul_of_nonneg_left den (Nat.cast_nonneg (α:=ℝ) (lowOrderDegrees H X).card)])

theorem typical_divisor_window (H : ℕ→ℕ) (mon : Monotone H) (grow : Tendsto H atTop atTop)
    (slow : Tendsto (fun n : ℕ => (H n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ => (((oddParameters T).filter (divisorStable H)).card:ℝ)/(oddParameters T).card)
      atTop (𝓝 1) := by
  apply promote_parameter_density typical_layer_window
  have small : ∀ᶠ n : ℕ in atTop, H n≤n := by
    filter_upwards [slow.eventually_lt_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop (1:ℕ)] with n h np
    have pos : 0<(n:ℝ) := by exact_mod_cast np
    have lt := (div_lt_iff₀ pos).mp h
    rw [one_mul] at lt
    exact_mod_cast lt.le
  have dg := grow.comp log_two_tendsto
  obtain ⟨J,th⟩ := eventually_atTop.mp (dg.eventually_ge_atTop 6)
  filter_upwards [(log_two_tendsto.comp log_two_tendsto).eventually small,
    log_two_tendsto.eventually_ge_atTop (max (64*J) 84),eventually_ge_atTop (1:ℕ)] with t enough sz tp
  let L := Nat.log 2 t
  have large : 84≤L := (le_max_right _ _).trans sz
  intro stable j odd good cut
  change 4096*j≤L*2^(H (Nat.log 2 L)) at cut
  have powcap : 2^(H (Nat.log 2 L))≤L := (Nat.pow_le_pow_right (by decide) enough).trans
    (Nat.pow_log_le_self 2 (by omega : L≠0))
  have square : 4096*j≤L^2 := by simpa [sq] using cut.trans (Nat.mul_le_mul_left L powcap)
  have factor : 64*j≤L*2^(H (Nat.log 2 j)) := by
    by_cases lj : L≤j
    · have power : 2^(H (Nat.log 2 L))≤2^(H (Nat.log 2 j)) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (mon (Nat.log_mono_right lj))
      exact (by omega : 64*j≤4096*j).trans (cut.trans (Nat.mul_le_mul_left L power))
    · by_cases tiny : j<J
      · have s : 64*J≤L := (le_max_left _ _).trans sz
        exact (by omega : 64*j≤L).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      · have z : 6≤H (Nat.log 2 j) := th j (by omega)
        have power := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) z
        simpa [Nat.mul_comm] using Nat.mul_le_mul (by omega : j≤L) power
  exact stable j odd.pos (layer_height_from_divisor odd good large factor square
    (Nat.pow_log_le_self 2 (by omega : t≠0)))

#print axioms typical_odd_divisors
#print axioms typical_divisor_window
end
end CunninghamChain.JonesFactorCounting
