import HosoyaBoundedPellPrime
import LucasFibonacciPellPrimeMass
import LucasFibonacciPrimeModulusClosure

/-! Exact recovery from primes bounded polynomially in the candidate height. -/
namespace Arxiv.«2211.10788».PrimeObstruction
open HosoyaQuadraticWitness

/-- A common prime cutoff for all candidate values up to the given height. -/
def detectorCutoff (X : ℕ) : ℕ :=
  let D := (5*X^2+44)^2
  11+normBound D (8*D)

theorem detectorCutoff_mono : Monotone detectorCutoff := by
  intro x y h
  unfold detectorCutoff normBound
  dsimp
  gcongr

/-- Outside the two unsigned Pell diagonals, the detecting prime can avoid any given modulus. -/
theorem bounded_pell_detector {y H : ℕ} (large : 3≤y) (hh : 0<H)
    (outside : ¬((∃ n, y=lucasFibonacciSum n) ∨ IsLowerNeighborValue y)) :
    ∃ p ∈ pellDetectingPrimes y, ¬p∣H ∧
      p≤normBound ((5*y^2+44)*(5*y^2-44)) (8*((5*y^2+44)*(5*y^2-44))*H) := by
  let A := 5*y^2+44
  let B := 5*y^2-44
  have h44 : 44≤5*y^2 := by nlinarith [Nat.mul_self_le_mul_self large]
  have eqB : B+44=5*y^2 := Nat.sub_add_cancel h44
  have hA : ¬IsSquare A := by
    rintro ⟨x,hx⟩
    exact outside ((either_diagonal_iff_pell y).mpr ⟨x,Or.inl (by simpa [A,pow_two] using hx.symm)⟩)
  have hB : ¬IsSquare B := by
    rintro ⟨x,hx⟩
    exact outside ((either_diagonal_iff_pell y).mpr ⟨x,Or.inr (by simpa [hx,pow_two] using eqB)⟩)
  have hD : ¬IsSquare (A*B) := by
    rintro ⟨z,hz⟩
    have hBz : (B:ℤ) = 5*(y:ℤ)^2-44 := by dsimp [B]; rw [Nat.cast_sub h44];push_cast;rfl
    have hz' : (A:ℤ)*B=(z:ℤ)*z := by exact_mod_cast hz
    rw [hBz] at hz'
    have he := (pell_product_square_iff y).mp ⟨(z:ℤ),by simpa [A] using hz'⟩
    subst y
    exact outside (Or.inl ⟨2,rfl⟩)
  obtain ⟨p,hp,bound,cop,na,nb⟩ := bounded_double_nonresidue hA hB hD hh
  refine ⟨p,⟨hp,by simpa [A] using na,?_⟩,fun h => cop (h.trans (dvd_mul_left H _)),bound⟩
  simpa [B,Nat.cast_sub h44] using nb

/-- Testing the canonical upper orbit at primes through a polynomial cutoff is exact on [0,X]. -/
theorem bounded_prime_moduli_iff {X y : ℕ} (hy : y≤X) :
    (∀ p : ℕ, p.Prime → p≤detectorCutoff X → ∃ n, lucasFibonacciSum n ≡ y [MOD p]) ↔
      (∃ n, y=lucasFibonacciSum n) ∨ CongruenceClosure.OddLowerValue y := by
  constructor
  · intro hit
    let : Fact (Nat.Prime 11) := ⟨by decide⟩
    have h11 := hit 11 (by decide) (by simp [detectorCutoff])
    by_cases hs : y<3
    · obtain ⟨n,hn⟩ := h11
      have he := (ZMod.natCast_eq_natCast_iff ..).mpr hn
      rw [CongruenceClosure.upper_mod_eleven] at he
      interval_cases y
      · exact (pow_ne_zero _ (by decide : (4:ZMod 11)≠0) (by simpa using he)).elim
      · exact Or.inl ⟨0,rfl⟩
      · have bad : ∀ w : ZMod 11, w^2≠2 := by decide
        exact (bad (2^n) (by rwa [←pow_mul,mul_comm,pow_mul,show (2:ZMod 11)^2=4 by decide])).elim
    apply (CongruenceClosure.upper_modular_closure y).mp
    apply CongruenceClosure.closure_of_eleven_and_diagonal h11
    by_contra outside
    obtain ⟨p,hp,_,hb⟩ := bounded_pell_detector (H:=1) (by omega) (by decide) outside
    have leD : (5*y^2+44)*(5*y^2-44)≤(5*y^2+44)^2 := by
      rw [pow_two (5*y^2+44)]
      exact Nat.mul_le_mul_left _ (by omega)
    have bp : p≤detectorCutoff y := by
      apply hb.trans
      unfold detectorCutoff
      apply Nat.le_add_left_of_le
      simp only [mul_one]
      unfold normBound
      gcongr
    obtain ⟨n,hn⟩ := hit p hp.1 (bp.trans (detectorCutoff_mono hy))
    exact detecting_excludes hp n hn
  · intro h p hp _
    exact (prime_moduli_iff_upper_or_odd_lower y).mpr h p hp

#print axioms detectorCutoff_mono
#print axioms bounded_pell_detector
#print axioms bounded_prime_moduli_iff
end Arxiv.«2211.10788».PrimeObstruction
