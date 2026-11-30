import CunninghamJonesLocalFactorGrowth
import CunninghamJonesConjugateMaskPacking

/-! Uniform dyadic factor counts up to a degree of order log-height times log-log-height. -/
namespace CunninghamChain.JonesFactorCounting
open Filter Finset
open scoped Classical

theorem local_card_degree {j : ℕ} (hj : 0<j) : (localFactors j).card≤j+1 :=
  card_image_le.trans ((Multiset.toFinset_card_le ..).trans
    ((Polynomial.card_roots' _).trans (model_shape hj).1.le))

theorem uniform_local_budget {n : ℕ} (hn : 0<n) : ∀ᶠ L : ℕ in atTop, ∀ j : ℕ, 0<j →
    4096*n*j≤L*(Nat.log 2 (L+2)+1) → 2*n*(localFactors j).card≤L := by
  obtain ⟨M,cut⟩ := eventually_atTop.mp eventual_local_factors
  filter_upwards [eventually_ge_atTop (4*n*(M+4*n+10))] with L high
  intro j hj budget
  by_cases small : 4*n*(j+1)≤L
  · exact (Nat.mul_le_mul_left (2*n) (local_card_degree hj)).trans (by nlinarith only [small])
  have jl : M+4*n+10≤j+1 := by
    by_contra! lt
    exact small ((Nat.mul_le_mul_left (4*n) lt.le).trans high)
  have count := cut j (by omega)
  let m := Nat.log 2 (j+2)+1
  let D := Nat.log 2 (L+2)+1
  have square : L+2≤(j+2)^2 := by
    have le : 4*n≤j+2 := by omega
    nlinarith only [Nat.mul_le_mul_right (j+1) le,show L<4*n*(j+1) from by omega]
  have low : j+2≤2^m := (Nat.lt_pow_succ_log_self (by decide) _).le
  have dlog := Nat.log_mono_right (b:=2) (square.trans (Nat.pow_le_pow_left low 2))
  rw [←pow_mul,Nat.log_pow (by decide : 1<2)] at dlog
  have dm : D≤3*m := by
    have positive : 1 ≤ m := Nat.le_add_left 1 _
    dsimp [D]
    omega
  change m*(localFactors j).card≤32*(j+2) at count
  have twice : 2*n*(localFactors j).card*m≤192*n*j := by
    have cp := Nat.mul_le_mul_left (2*n) count
    have pos := Nat.mul_le_mul_left n (show 1≤j by omega)
    nlinarith only [cp,pos]
  have three : 3*(192*n*j)≤3*(L*m) := by
    have cap := budget.trans (Nat.mul_le_mul_left L dm)
    nlinarith only [cap]
  exact Nat.le_of_mul_le_mul_right (twice.trans (Nat.le_of_mul_le_mul_left three (by decide)))
    (by dsimp [m];omega)

#print axioms local_card_degree
#print axioms uniform_local_budget
end CunninghamChain.JonesFactorCounting
