import CunninghamJonesSmoothDegreePopulation

/-! A first-moment bound for the part of an arbitrary degree supported on small primes. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Nat
open scoped Classical
noncomputable section

def smallPrimePart (Y j : ℕ) := ∏ p∈j.primeFactors.filter (·≤Y),p^(j.factorization p)

theorem small_large_product {j : ℕ} (nz : j≠0) (Y : ℕ) :
    smallPrimePart Y j*(∏ p∈j.primeFactors.filter (Y<·),p^(j.factorization p))=j := by
  simpa only [smallPrimePart,not_le] using
    (prod_filter_mul_prod_filter_not j.primeFactors (·≤Y) (fun p => p^j.factorization p)).trans
      (Nat.prod_primeFactors_pow_factorization nz).symm

theorem small_part_divides {j : ℕ} (nz : j≠0) (Y : ℕ) : smallPrimePart Y j∣j :=
  ⟨_,(small_large_product nz Y).symm⟩

theorem small_part_primes {p Y j : ℕ} (hp : p.Prime) (dv : p∣smallPrimePart Y j) : p≤Y := by
  obtain ⟨q,hq,d⟩ := (hp.prime.dvd_finsetProd_iff _).mp dv
  have qual := mem_filter.mp hq
  have eq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors qual.1)).mp (hp.dvd_of_dvd_pow d)
  exact eq ▸ qual.2

theorem large_small_part_count {b y X : ℕ} (S : Finset ℕ) (range : S⊆Ico 1 (X+1))
    (high : ∀ j∈S,2^b≤smallPrimePart (2^y) j) : b*S.card≤4*X*y := by
  let Y := 2^y
  let f := smallPrimePart Y
  let P := ∏ j∈S,f j
  have yp : 0<Y := by dsimp [Y];positivity
  have pos {j : ℕ} (h : j∈S) : 0<j := (mem_Ico.mp (range h)).1
  have dv : P∣X.factorial := by
    apply dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ (fun j hj => small_part_divides (pos hj).ne' Y))
    rw [←Finset.prod_Ico_id_eq_factorial]
    exact prod_dvd_prod_of_subset S _ id range
  have pn : P≠0 := fun e => Nat.factorial_ne_zero X (zero_dvd_iff.mp (e ▸ dv))
  have power : P^Y∣Y.factorial^(4*X) := by
    apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ pn) (pow_ne_zero _ (Nat.factorial_ne_zero _))).mp
    intro p
    simp only [Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul]
    by_cases hp : p.Prime
    · by_cases py : p≤Y
      · have le := (Nat.factorization_le_iff_dvd pn (Nat.factorial_ne_zero X)).mpr dv p
        exact (Nat.mul_le_mul_left Y le).trans (factorial_scale hp py X)
      · have no : ¬p∣P := by
          intro big
          obtain ⟨j,_,hit⟩ := (hp.prime.dvd_finsetProd_iff f).mp big
          exact py (small_part_primes hp hit)
        simp [Nat.factorization_eq_zero_of_not_dvd no]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have prod : (2^b)^S.card≤P := by
    simpa [P] using prod_le_prod' (s:=S) (f:=fun _ => 2^b) (g:=f) high
  have e : 2^(b*S.card*Y)≤2^((4*X*y)*Y) := by
    calc
      _ = ((2^b)^S.card)^Y := by rw [pow_mul,pow_mul]
      _ ≤ P^Y := Nat.pow_le_pow_left prod _
      _ ≤ Y.factorial^(4*X) := Nat.le_of_dvd (Nat.pow_pos (Nat.factorial_pos Y)) power
      _ ≤ (Y^Y)^(4*X) := Nat.pow_le_pow_left (Nat.factorial_le_pow Y) _
      _ = _ := by change (((2:ℕ)^y)^Y)^(4*X)=_;rw [←pow_mul,←pow_mul];congr 1;ring
  exact Nat.le_of_mul_le_mul_right ((Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp e) yp

#print axioms small_large_product
#print axioms large_small_part_count
end
end CunninghamChain.JonesFactorCounting
