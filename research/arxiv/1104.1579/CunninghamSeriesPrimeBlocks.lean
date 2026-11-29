import CunninghamSeriesExceptionalMass
import CunninghamSeriesNearPrimes

/-! Uniformly weighted errors on the four ranges cut at k, 2k and Lk. -/
namespace CunninghamChain.SeriesDeficit
open Finset Real BatemanHornConjecture

noncomputable def remainder (k p : ℕ) : ℝ :=
  localLog k p - if p≤k then (k:ℝ)*primeLog p-artinLog p else linear k p

private lemma card_cap {Q : Finset ℕ} {x : ℕ} (h : ∀ p∈Q,p.Prime ∧ p≤x) :
    (Q.card:ℝ)≤Nat.primeCounting x := by
  exact_mod_cast (card_le_card (show Q⊆x.primesLE from
    fun p hp => Nat.mem_primesLE.mpr ⟨(h p hp).2,(h p hp).1⟩)).trans_eq (Nat.primesLE_card_eq_primeCounting x)

theorem small_block {k x : ℕ} (hk : 2≤k) (hx : k≤x) :
    (∑ p∈k.primesLE,|remainder k p|) ≤ Nat.primeCounting x * log 2 := by
  have h := sum_le_sum (s:=k.primesLE) (g:=fun _ => log 2) (f:=fun p => |remainder k p|) (by
    intro p hp
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hp
    simpa [remainder,le] using small_error hk prime le)
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (card_cap (fun p hp =>
    ⟨Nat.prime_of_mem_primesLE hp,(Nat.le_of_mem_primesLE hp).trans hx⟩)) (log_nonneg (by norm_num)))

theorem near_block {k x : ℕ} (hk : 2≤k) (hx : 2*k≤x) (Q : Finset ℕ)
    (h : ∀ p∈Q,p.Prime ∧ k<p ∧ p≤2*k) :
    (∑ p∈Q,|remainder k p|) ≤ 3*Nat.primeCounting x +
      6*Real.sqrt (2*(k:ℝ))*Real.sqrt (Nat.primeCounting x) := by
  have cnt := card_cap (fun p hp => ⟨(h p hp).1,(h p hp).2.2.trans hx⟩)
  have pt := sum_le_sum (s:=Q) (f:=fun p => |remainder k p|) (g:=fun p => 3+-log (1-(k:ℝ)/p)) (by
    intro p hp
    simpa [remainder,not_le.mpr (h p hp).2.1,sub_eq_add_neg] using near_error hk (h p hp).1 (h p hp).2.1)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at pt
  have logsum := near_log_sum Q (fun p hp => (h p hp).2)
  have rt := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt cnt)
    (by positivity : 0≤6*Real.sqrt (2*(k:ℝ)))
  linarith

theorem middle_block {k x : ℕ} (hk : 2≤k) (Q : Finset ℕ)
    (h : ∀ p∈Q,p.Prime ∧ 2*k<p ∧ p≤x) :
    (∑ p∈Q,|remainder k p|)≤4*Nat.primeCounting x := by
  have cnt := card_cap (fun p hp => ⟨(h p hp).1,(h p hp).2.2⟩)
  have pt := sum_le_sum (s:=Q) (f:=fun p => |remainder k p|) (g:=fun _ => (4:ℝ)) (by
    intro p hp
    obtain ⟨prime,lo,_⟩ := h p hp
    have pp : 0<(p:ℝ) := by exact_mod_cast prime.pos
    have cap : (k:ℝ)/p≤1 := (div_le_one pp).mpr (by exact_mod_cast (by omega : k≤p))
    have sq := sq_le_sq₀ (by positivity : 0≤(k:ℝ)/p) zero_le_one
    simp only [remainder,if_neg (show ¬p≤k by omega)]
    exact (large_error hk prime lo.le).trans (by nlinarith [sq.mpr cap]))
  rw [sum_const,nsmul_eq_mul] at pt
  linarith

theorem far_block {k L N : ℕ} (hk : 2≤k) (hL : 2≤L) (hN : L*k<N) (Q : Finset ℕ)
    (h : ∀ p∈Q,p.Prime ∧ L*k<p ∧ p<N) :
    (∑ p∈Q,|remainder k p|)≤4*(k:ℝ)/L := by
  have lk := Nat.mul_le_mul_right k hL
  have cap := tail_square_sum (by positivity : 0<L*k) hN Q (fun p hp => (h p hp).2)
  have pt := sum_le_sum (s:=Q) (f:=fun p => |remainder k p|) (g:=fun p => 4*(k:ℝ)^2*((p:ℝ)^2)⁻¹) (by
    intro p hp
    obtain ⟨prime,lo,_⟩ := h p hp
    simp only [remainder,if_neg (show ¬p≤k by omega)]
    exact (large_error hk prime (by omega)).trans_eq (by ring))
  rw [←mul_sum] at pt
  apply pt.trans ((mul_le_mul_of_nonneg_left cap (by positivity)).trans_eq ?_)
  push_cast
  field_simp

#print axioms small_block
#print axioms near_block
#print axioms middle_block
#print axioms far_block
end CunninghamChain.SeriesDeficit
