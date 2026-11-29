import HosoyaPrimeInputMean
import CunninghamOrbitSampleSize

/-! Uniform shared-factor bounds for every selected affine Cunningham term.
Both signs and every positive site use the same degree, height and content
bounds, independent of the offset. -/
namespace Arxiv.«2211.10788».PolynomialEscape.PrimeInputs
open Finset Polynomial Filter Asymptotics CunninghamChain CunninghamChain.PrivateFactors

noncomputable def orbitPolynomial (b : Bool) (j : ℕ) : ℤ[X] := C (2^j)*X+C (intercept b (2^j))

private theorem orbit_value (b : Bool) (j p : ℕ) (pp : p.Prime) :
    ((orbitPolynomial b j).eval (p:ℤ)).natAbs=site b p j := by
  have h := term_affine b pp.pos j
  change ((site b p j:ℕ):ℤ)=_ at h
  simp only [orbitPolynomial,eval_add,eval_mul,eval_C,eval_X,←h,Int.natAbs_natCast]

private theorem orbit_degree (b : Bool) (j : ℕ) : (orbitPolynomial b j).natDegree≤1 := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · simpa only [pow_one] using natDegree_C_mul_X_pow_le ((2:ℤ)^j) 1
  · simp

private theorem orbit_nonzero (b : Bool) (j : ℕ) {q : ℕ} (qp : q.Prime) (lo : 3≤q) :
    (orbitPolynomial b j).map (Int.castRingHom (ZMod q))≠0 := by
  let _ : Fact q.Prime := ⟨qp⟩
  have nz : (2:ZMod q)≠0 := by
    have hh : ¬q∣2 := Nat.not_dvd_of_pos_of_lt (by decide) lo
    simpa only [←ZMod.natCast_eq_zero_iff, Nat.cast_ofNat] using hh
  intro z
  have eq := congrArg (fun h : (ZMod q)[X] => h.coeff 1) z
  change ((orbitPolynomial b j).map _).coeff 1=(0:(ZMod q)[X]).coeff 1 at eq
  rw [coeff_map] at eq
  simp only [orbitPolynomial,coeff_add,coeff_C_mul_X,coeff_C,one_ne_zero,if_false,add_zero,coeff_zero] at eq
  apply pow_ne_zero j nz
  simpa only [if_true,map_pow,map_ofNat] using eq

theorem orbit_mean_of_bv (bv : PrimeSeedSieve.BombieriVinogradov) (d : ℕ) (dp : 0<d)
    (H : ℕ→ℕ) (slow : (fun x => (H x:ℝ)) =o[atTop] loglogN) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ x : ℕ in atTop, ∀ (b : Bool) (i r : ℕ), i≤H x →
      ∑ p∈x.primesLE,((sharedPrimes (orbitPolynomial b i) r d p).card:ℝ) ≤ C*x.primeCounting := by
  obtain ⟨C,cp,all⟩ := uniform_mean_of_bv bv 48 1 3 d dp
  refine ⟨C,cp,?_⟩
  filter_upwards [all,sample_size H slow] with x bound ht b i r ih
  apply bound _ r (orbit_degree ..) (fun _ => orbit_nonzero b i)
  intro p hp
  rw [orbit_value _ _ _ (Nat.prime_of_mem_primesLE hp)]
  exact ht.2 p hp b i ih

noncomputable def surviving (p H : ℕ) (b : Bool) (i r d : ℕ) :=
  (privatePrimes p H b i).filter fun q => ¬q∣lucasFibonacciSum (r+d*p)

theorem private_le_surviving_add_shared {p : ℕ} (pp : p.Prime) (H : ℕ) (b : Bool) (i r d : ℕ) :
    (privatePrimes p H b i).card ≤ (surviving p H b i r d).card+
      (sharedPrimes (orbitPolynomial b i) r d p).card := by
  classical
  let P := privatePrimes p H b i
  have sub : P.filter (fun q => q∣lucasFibonacciSum (r+d*p))⊆sharedPrimes (orbitPolynomial b i) r d p := by
    intro q hq
    obtain ⟨mem,dvd⟩ := mem_filter.mp hq
    unfold sharedPrimes
    rw [orbit_value _ _ _ pp]
    simp only [P,privatePrimes,mem_filter] at mem
    exact mem_filter.mpr ⟨mem.1,dvd⟩
  have eq := P.card_filter_add_card_filter_not (fun q => q∣lucasFibonacciSum (r+d*p))
  change P.card ≤ _+_
  rw [←eq]
  rw [Nat.add_comm]
  exact Nat.add_le_add_left (card_le_card sub) _

#print axioms orbit_mean_of_bv
#print axioms private_le_surviving_add_shared
end Arxiv.«2211.10788».PolynomialEscape.PrimeInputs
