import HosoyaQuinticClassification
import HosoyaIndexMapLocalLimits

/-! Quintic prime-parameter congruence tests for actual upper Hosoya values. -/
namespace Arxiv.«2211.10788».QuinticIndex
open CongruenceClosure ProgressionClosure AlmostPrimeClosure QuadraticIndex

def index (a n : ℕ) := (n^3+a)*(n^2+n+1)

theorem index_grows (a n : ℕ) : n ≤ index a n := by
  have cube : n≤n^3 := Nat.le_self_pow (by decide) _
  unfold index
  exact (cube.trans (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem index_cast (a n : ℕ) : (index a n:ℤ)=fibre a n := by
  simp [index,fibre]

theorem limit_zero_iff (a : ℕ) : LocalLimit (index a) Nat.Prime 0 ↔ Admissible a := by
  rw [←prime_roots_iff]
  unfold LocalLimit PrimeRoots
  simp only [index_cast,Int.modEq_zero_iff_dvd]

def PrimeTests (a r d E : ℕ) : Prop :=
  ∀ M : ℕ, 0<M → M.Coprime E → ∀ B : ℕ, ∃ p : ℕ, B<p ∧ p.Prime ∧
    Hit d r M (lucasFibonacciSum r) (index a p)

/-- Any upper value can pass all prime-parameter tests on the quintic
subsequence, even with arbitrary affine step and forbidden testing primes. -/
theorem tests_of_admissible {a r d E : ℕ} (ha : Admissible a) (hd : 0<d) (he : 0<E) :
    PrimeTests a r d E := by
  apply (cofinal_index_map_iff _ (index_grows a) Nat.Prime hd he _).mpr
  exact ⟨0,by simp only [mul_zero,add_zero,signed_nat],(limit_zero_iff a).mpr ha⟩

private theorem isolate {r d : ℕ} (large : lucasFibonacciSum r+r+2<d) {w : ℤ}
    (hit : signed (r+d*w)=(lucasFibonacciSum r:ℤ)) : w=0 := by
  have bd := signed_index_bound ((r:ℤ)+d*w)
  rw [hit,Int.natAbs_natCast] at bd
  have tr := Int.natAbs_add_le ((r:ℤ)+d*w) (-(r:ℤ))
  rw [show (r:ℤ)+d*w+ -r=d*w by ring,Int.natAbs_mul] at tr
  simp only [Int.natAbs_neg,Int.natAbs_natCast] at tr
  by_contra nz
  have le : d≤d*w.natAbs := Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr nz)
  omega

/-- With an isolating step the local criterion is also necessary, even
after deleting all moduli sharing a prime with any fixed positive E. -/
theorem tests_iff {r d E : ℕ} (large : lucasFibonacciSum r+r+2<d) (he : 0<E) (a : ℕ) :
    PrimeTests a r d E ↔ Admissible a := by
  constructor
  · intro tests
    obtain ⟨w,hit,localHit⟩ := (cofinal_index_map_iff _ (index_grows a) Nat.Prime (by omega : 0<d) he _).mp tests
    cases isolate large hit
    exact (limit_zero_iff a).mp localHit
  · exact fun h => tests_of_admissible h (by omega) he

private theorem quadratic_pos (x : ℤ) : 0<x^2+x+1 := by nlinarith [sq_nonneg (2*x+1)]

/-- Integer roots are controlled by a different condition, including for
negative parameters of the bilateral extension. -/
theorem signed_preimage_iff {r d : ℕ} (large : lucasFibonacciSum r+r+2<d) (a : ℕ) :
    (∃ x : ℤ, signed ((r:ℤ)+d*fibre a x)=lucasFibonacciSum r) ↔ ∃ u : ℤ, u^3=a := by
  constructor
  · rintro ⟨x,hit⟩
    have zero := isolate large hit
    have h := (mul_eq_zero.mp zero).resolve_right (quadratic_pos x).ne'
    exact ⟨-x,by linarith only [h]⟩
  · rintro ⟨u,hu⟩
    have eq : fibre a (-u)=0 := by unfold fibre; rw [show (-u)^3+(a:ℤ)=0 by linarith only [hu],zero_mul]
    exact ⟨-u,by simp only [eq,mul_zero,add_zero,signed_nat]⟩

/-- A positive constant places all actual nonnegative parameters strictly
beyond the chosen upper value. -/
theorem no_natural_preimage {a d : ℕ} (ha : 0<a) (hd : 0<d) (r n : ℕ) :
    lucasFibonacciSum r < lucasFibonacciSum (r+d*index a n) := by
  have pos : 0 < index a n := by unfold index; positivity
  have inc : r<r+d*index a n := Nat.lt_add_of_pos_right (Nat.mul_pos hd pos)
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.fib_mono inc.le)) (Nat.fib_add_two_strictMono inc)

#print axioms tests_of_admissible
#print axioms tests_iff
#print axioms signed_preimage_iff
#print axioms no_natural_preimage
end Arxiv.«2211.10788».QuinticIndex
