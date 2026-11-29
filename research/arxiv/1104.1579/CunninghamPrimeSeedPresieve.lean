import Mathlib

/-! Prime divisors certifying composite affine masks for Cunningham prime seeds. -/
namespace CunninghamChain.PrimeSeedPresieve

/-- A nonconstant affine form which is composite throughout a progression has
a fixed prime divisor. Dirichlet's theorem supplies the converse obstruction. -/
theorem fixed_prime_of_prime_free {a b : ℕ} (ha : 0<a) (avoid : ∀ t, ¬(a*t+b).Prime) :
    ∃ p : ℕ, p.Prime ∧ p∣a ∧ p∣b := by
  apply Nat.Prime.not_coprime_iff_dvd.mp
  intro hab
  obtain ⟨p,hp,hpr,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq b ha.ne' hab.symm
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hp.le).mp hmod.symm
  exact avoid t (by rwa [show a*t+b=p by omega])

/-- Agreement modulo each prime divisor of the progression step preserves
every prime-free affine mask beyond an explicit threshold. -/
theorem composite_of_primewise_congruence {Q B a c x : ℕ} (hQ : 0<Q) (ha : 0<a)
    (mask : ∀ t : ℕ, ¬(a*(Q*t+B)+c).Prime)
    (same : ∀ p : ℕ, p.Prime → p∣Q → x ≡ B [MOD p])
    (large : a*Q < a*x+c) : ¬(a*x+c).Prime := by
  obtain ⟨p,hp,pstep,pc⟩ := fixed_prime_of_prime_free (Nat.mul_pos ha hQ)
    (b:=a*B+c) (fun t => by simpa only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using mask t)
  have hit : p∣a*x+c := by
    rcases hp.dvd_mul.mp pstep with pa|pQ
    · exact dvd_add (dvd_mul_of_dvd_left pa _) ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left pa B)).mpr pc)
    · exact ((((same p hp pQ).mul_left a).add_right c).dvd_iff (dvd_refl p)).mpr pc
  intro prime
  have eq := (Nat.prime_dvd_prime_iff_eq hp prime).mp hit
  have bound := Nat.le_of_dvd (Nat.mul_pos ha hQ) pstep
  omega

/-- A parameter on the original progression can avoid all members of an
admissible tuple simultaneously at every prime dividing the sieve modulus. -/
theorem simultaneous_seed_residue {ι : Type*} (h : ι → ℕ) (Q B W : ℕ) (z : W≠0)
    (allowed : ∀ p : ℕ, p.Prime → ∃ t, ∀ i, ¬p∣Q*t+B+h i) :
    ∃ v, v ≡ B [MOD Q] ∧ ∀ i, (v+h i).Coprime W := by
  classical
  choose! t ht using allowed
  let S := W.primeFactors
  let y := Nat.chineseRemainderOfFinset t id S (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun p hp q hq ne => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr ne)
  refine ⟨Q*y.val+B,?_,?_⟩
  · exact Nat.modEq_iff_dvd.mpr ⟨-(y.val:ℤ),by push_cast;ring⟩
  intro i
  by_contra bad
  obtain ⟨p,hp,pv,pw⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have pS : p∈S := Nat.mem_primeFactors.mpr ⟨hp,pw,z⟩
  exact ht p hp i ((((((y.property p pS).mul_left Q).add_right B).add_right (h i)).dvd_iff (dvd_refl p)).mp pv)

#print axioms composite_of_primewise_congruence
#print axioms simultaneous_seed_residue
end CunninghamChain.PrimeSeedPresieve
