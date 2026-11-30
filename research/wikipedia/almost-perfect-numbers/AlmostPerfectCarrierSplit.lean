import AlmostPerfectDenseScales
import AlmostPerfectCofactorClasses

/-! # Separating the supported factor at a chosen divisor scale -/

namespace AlmostPerfectNumbers.NegativeShift
open Nat Finset
open scoped ArithmeticFunction.sigma

private theorem split_supported (D m : ℕ) (mp : 0 < m) :
    ∃ e f : ℕ, m=e*f ∧ (∀ p : ℕ, p.Prime → p∣e → p∣D) ∧ D.Coprime f := by
  let F (p : ℕ) := p^(m.factorization p)
  let S := m.primeFactors
  let e := ∏ p ∈ S with p∣D, F p
  let f := ∏ p ∈ S with ¬p∣D, F p
  refine ⟨e,f,?_,?_,?_⟩
  · calc
      m = ∏ p ∈ S, F p := Nat.prod_primeFactors_pow_factorization mp.ne'
      _ = e*f := (prod_filter_mul_prod_filter_not S (·∣D) F).symm
  · intro p pp he
    obtain ⟨q,mem,pow⟩ := (Nat.prime_iff.mp pp).dvd_finsetProd_iff F |>.mp he
    obtain ⟨qmem,dv⟩ := mem_filter.mp mem
    have id := (Nat.prime_dvd_prime_iff_eq pp (Nat.prime_of_mem_primeFactors qmem)).mp
      (pp.dvd_of_dvd_pow pow)
    exact id ▸ dv
  · by_contra! bad
    obtain ⟨p,pp,pd,pf⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    obtain ⟨q,mem,pow⟩ := (Nat.prime_iff.mp pp).dvd_finsetProd_iff F |>.mp pf
    obtain ⟨qmem,no⟩ := mem_filter.mp mem
    have id := (Nat.prime_dvd_prime_iff_eq pp (Nat.prime_of_mem_primeFactors qmem)).mp
      (pp.dvd_of_dvd_pow pow)
    exact no (id ▸ pd)

theorem scale_factorization {n : ℕ} (hn : 0<n) (h : OddSigmaMinusOne n)
    {y : ℝ} (hy : 1≤y) (hyn : y≤n) :
    ∃ d r e f k : ℕ, (r=1 ∨ r=2) ∧ n=r*(e*f)^2 ∧
      d∣r*e^2 ∧ d≤y ∧ y≤((2*n.divisors.card^2:ℕ):ℝ)*d ∧
      e.primeFactors ⊆ (2*d).primeFactors ∧ k≤n.divisors.card+1 ∧
      Odd (σ 1 (r*e^2)) ∧ (k*(r*e^2) : ZMod (σ 1 (r*e^2)))*(f:ZMod (σ 1 (r*e^2)))^2=1 := by
  obtain ⟨d,hd,ds,scale⟩ := negative_shift_divisor hn h.2 hy hyn
  obtain ⟨r,m,kind,mp,shape⟩ := square_shape h.1
  obtain ⟨e,f,ef,supp,rest⟩ := split_supported (2*d) m mp
  have full : n=(r*e^2)*f^2 := by rw [shape,ef];ring
  have pair : e.Coprime f := by
    by_contra! bad
    obtain ⟨p,pr,pe,pf⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pr,supp p pr pe,pf⟩) rest
  have small : r.Coprime f := by
    rcases kind with one|two
    · simp [one]
    · rw [two]; exact rest.coprime_dvd_left (dvd_mul_right ..)
  have dcp := rest.coprime_dvd_left (dvd_mul_left d 2)
  have carrier : d∣r*e^2 := (dcp.pow_right 2).dvd_mul_right.mp (full ▸ hd)
  obtain ⟨k,quot⟩ := h.2
  rw [Nat.mul_comm n k] at quot
  have cond := cofactor_class full (small.mul_left (pair.pow_left 2)) h.1 quot
  refine ⟨d,r,e,f,k,kind,by rw [shape,ef],carrier,ds,scale,?_,quotient_bound hn quot,by simpa only [Nat.cast_mul,Nat.cast_pow] using cond⟩
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  have dp : d≠0 := by rintro rfl; simp [hn.ne'] at hd
  exact Nat.mem_primeFactors.mpr ⟨pr,supp p pr (Nat.dvd_of_mem_primeFactors hp),by positivity⟩

end AlmostPerfectNumbers.NegativeShift

#print axioms AlmostPerfectNumbers.NegativeShift.scale_factorization
