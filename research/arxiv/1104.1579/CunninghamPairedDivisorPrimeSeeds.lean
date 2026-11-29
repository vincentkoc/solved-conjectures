import CunninghamPairedLocalExponent

/-! Any finite set of local minima occurs simultaneously on a progression of prime seeds. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset

theorem prime_seed_minima (k : ℕ) (T : Finset ℕ) (pr : ∀ q∈T,q.Prime) :
    {p : ℕ | p.Prime ∧ ∀ q∈T,(prefixProduct k p).factorization q=exponent k q}.Infinite := by
  classical
  choose! a pos cop val lower using (fun q h => local_minimum k (pr q h))
  let m (q : ℕ) := q^(exponent k q+1)
  let W := ∏ q∈T,m q
  have nz (q : ℕ) (h : q∈T) : m q≠0 := pow_ne_zero _ (pr q h).ne_zero
  let u := Nat.chineseRemainderOfFinset a m T nz (fun q h r g ne =>
    (((Nat.coprime_primes (pr q h) (pr r g)).mpr ne).pow_left _).pow_right _)
  have units : u.val.Coprime W := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q h
    rw [Nat.coprime_iff_gcd_eq_one,(u.property q h).gcd_eq]
    exact (cop q h).pow_right _
  have wp : W≠0 := (prod_pos (fun q h => Nat.pos_of_ne_zero (nz q h))).ne'
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p,gt,pp,eq⟩ := Nat.forall_exists_prime_gt_and_modEq N wp units
  refine ⟨p,⟨pp,fun q h => ?_⟩,gt⟩
  have cls := (eq.of_dvd (dvd_prod_of_mem m h)).trans (u.property q h)
  exact valuation_congr (pr q h) pp.pos (pos q h) cls k (val q h)

#print axioms prime_seed_minima
end CunninghamChain.PairedFixedDivisor
