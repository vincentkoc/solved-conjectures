import CunninghamJonesCarmichaelPrimeLinks
import CunninghamJonesFourthExceptionalClass

/-! Local obstructions to reducibility without a smoothness hypothesis on the
successor of the degree. -/

namespace CunninghamChain.CyclicJones

/-- For any odd prime in the degree successor, excess exponent forces a single
different prime in the same successor congruent to one modulo the excess power. -/
theorem successor_prime_link {j q : ℕ} [Fact q.Prime] (odd : Odd q) (hj : 0<j)
    (c₁ : Nat.Coprime 11 (j+1)) (c₂ : Nat.Coprime 31 (j+1))
    (red : ¬Irreducible ((jonesSumPolynomial 342 j).map (Int.castRingHom ℚ))) :
    let a := (j+1).factorization q
    a≤fermatHeight q+Nat.log q 402 ∨
      ∃ l∈(j+1).primeFactors, q<l ∧ q^(a-fermatHeight q-Nat.log q 402)∣l-1 := by
  let N := j+1
  let a := N.factorization q
  let M := N / q^a
  have hp : q.Prime := Fact.out
  have nz : N≠0 := Nat.succ_ne_zero j
  have eq : j+1=M*q^a := by simpa [M,a,N,Nat.mul_comm] using (Nat.ordProj_mul_ordCompl_eq_self N q).symm
  have cop : M.Coprime q := (Nat.coprime_ordCompl hp nz).symm
  change a≤_ ∨ ∃ l∈N.primeFactors,q<l ∧ q^(a-fermatHeight q-Nat.log q 402)∣l-1
  by_cases small : a≤fermatHeight q+Nat.log q 402
  · exact Or.inl small
  have big : 0<a-fermatHeight q-Nat.log q 402 := by omega
  rcases jones_fourth_reducible_degree hj red with nine|cls
  · have bound : q^a≤402 := (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) (Nat.ordProj_dvd N q)).trans (by dsimp [N];omega)
    exact Or.inl ((Nat.le_log_of_pow_le hp.one_lt bound).trans (Nat.le_add_left ..))
  · rcases cofactor_prime_link odd hj cls eq cop c₁ c₂ red with fit|⟨l,hl,link⟩
    · exact Or.inl fit
    have lp := Nat.prime_of_mem_primeFactors hl
    have lt : q<l := by
      have div := (dvd_pow_self q big.ne').trans link
      have le := Nat.le_of_dvd (Nat.sub_pos_of_lt lp.one_lt) div
      have := lp.one_lt
      omega
    exact Or.inr ⟨l,Nat.mem_primeFactors.mpr ⟨lp,(Nat.dvd_of_mem_primeFactors hl).trans (Nat.ordCompl_dvd N q),nz⟩,lt,link⟩

private theorem low_height {b q : ℕ} [Fact q.Prime] (hb : 1<b) (no : ¬q^2∣b^(q-1)-1) :
    padicValNat q (b^(q-1)-1)≤1 := by
  have hp : q.Prime := Fact.out
  have big := Nat.one_lt_pow (Nat.sub_pos_of_lt hp.one_lt).ne' hb
  have high : ¬2≤padicValNat q (b^(q-1)-1) := fun h => no ((padicValNat_dvd_iff_le (by omega : b^(q-1)-1≠0)).mpr h)
  omega

/-- A large repeated prime is either exceptional at one of two explicit bases
or has a larger prime divisor of the successor supplying the whole excess exponent. -/
theorem repeated_prime_alternative {j q : ℕ} [Fact q.Prime] (large : 402<q) (hj : 0<j)
    (c₁ : Nat.Coprime 11 (j+1)) (c₂ : Nat.Coprime 31 (j+1)) (square : q^2∣j+1)
    (red : ¬Irreducible ((jonesSumPolynomial 342 j).map (Int.castRingHom ℚ))) :
    q^2∣11^(q-1)-1 ∨ q^2∣31^(q-1)-1 ∨
      ∃ l∈(j+1).primeFactors, q<l ∧ q^((j+1).factorization q-1)∣l-1 := by
  have hp : q.Prime := Fact.out
  by_cases h₁ : q^2∣11^(q-1)-1
  · exact Or.inl h₁
  by_cases h₂ : q^2∣31^(q-1)-1
  · exact Or.inr (Or.inl h₂)
  have low : fermatHeight q≤1 := max_le (low_height (by decide : 1<11) h₁) (low_height (by decide : 1<31) h₂)
  have two : 2≤(j+1).factorization q := (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero j)).mp square
  have logzero := Nat.log_of_lt large
  have data := successor_prime_link (hp.odd_of_ne_two (by omega)) hj c₁ c₂ red
  simp only [logzero,Nat.add_zero,Nat.sub_zero] at data
  rcases data with fit|⟨l,mem,more,dv⟩
  · omega
  · exact Or.inr (Or.inr ⟨l,mem,more,(pow_dvd_pow q (by omega)).trans dv⟩)

/-- If the largest prime is ordinary at both bases and occurs twice,
no factorization of the fourth-parameter polynomial is possible. -/
theorem largest_prime_square_irreducible {j q : ℕ} [Fact q.Prime] (large : 402<q) (hj : 0<j)
    (c₁ : Nat.Coprime 11 (j+1)) (c₂ : Nat.Coprime 31 (j+1)) (square : q^2∣j+1)
    (largest : ∀ l∈(j+1).primeFactors,l≤q)
    (h₁ : ¬q^2∣11^(q-1)-1) (h₂ : ¬q^2∣31^(q-1)-1) :
    Irreducible ((jonesSumPolynomial 342 j).map (Int.castRingHom ℚ)) := by
  by_contra red
  rcases repeated_prime_alternative large hj c₁ c₂ square red with h|h|⟨l,mem,lt,_⟩
  · exact h₁ h
  · exact h₂ h
  · exact (largest l mem).not_gt lt

/-- Without either ordinary-prime condition, the largest prime-power part is
still bounded by the larger Fermat numerator. -/
theorem largest_prime_power_bound {j q : ℕ} [Fact q.Prime] (large : 402<q) (hj : 0<j)
    (c₁ : Nat.Coprime 11 (j+1)) (c₂ : Nat.Coprime 31 (j+1))
    (largest : ∀ l∈(j+1).primeFactors,l≤q)
    (red : ¬Irreducible ((jonesSumPolynomial 342 j).map (Int.castRingHom ℚ))) :
    q^((j+1).factorization q) ≤ 31^(q-1)-1 := by
  have hp : q.Prime := Fact.out
  have qp : 0<q-1 := Nat.sub_pos_of_lt hp.one_lt
  have bound : (j+1).factorization q≤fermatHeight q := by
    rcases successor_prime_link (hp.odd_of_ne_two (by omega)) hj c₁ c₂ red with ok|⟨l,mem,lt,_⟩
    · simpa [Nat.log_of_lt large] using ok
    · exact False.elim ((largest l mem).not_gt lt)
  have val (b : ℕ) (big : 1<b) : q^(padicValNat q (b^(q-1)-1))≤b^(q-1)-1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow qp.ne' big)) pow_padicValNat_dvd
  apply (Nat.pow_le_pow_right hp.pos bound).trans
  rcases le_total (padicValNat q (11^(q-1)-1)) (padicValNat q (31^(q-1)-1)) with right|left
  · simpa [fermatHeight,max_eq_right right] using val 31 (by decide)
  · rw [fermatHeight,max_eq_left left]
    exact (val 11 (by decide)).trans (Nat.sub_le_sub_right (Nat.pow_le_pow_left (by decide : 11≤31) _) 1)

/-- An entire nonsmooth extension of the degree families at constant 342. -/
theorem family_409 {a : ℕ} (ha : 2≤a) :
    Irreducible ((jonesSumPolynomial 342 (30*409^a-1)).map (Int.castRingHom ℚ)) := by
  let : Fact (Nat.Prime 409) := ⟨by norm_num⟩
  let j := 30*409^a-1
  have pos := pow_pos (by decide : 0<409) a
  have eq : j+1=30*409^a := by dsimp [j];omega
  have jp : 0<j := by dsimp [j];omega
  have cls : 30∣j+1 := eq ▸ dvd_mul_right ..
  have c₁ : Nat.Coprime 11 (j+1) := eq ▸ (by decide : Nat.Coprime 11 30).mul_right ((by decide : Nat.Coprime 11 409).pow_right a)
  have c₂ : Nat.Coprime 31 (j+1) := eq ▸ (by decide : Nat.Coprime 31 30).mul_right ((by decide : Nat.Coprime 31 409).pow_right a)
  have h₁ : ¬409^2∣11^(409-1)-1 := by decide +kernel
  have h₂ : ¬409^2∣31^(409-1)-1 := by decide +kernel
  have height : fermatHeight 409≤1 := max_le (low_height (by decide : 1<11) h₁) (low_height (by decide : 1<31) h₂)
  by_contra red
  have bound := cofactor_totient_bound (by decide : Odd 409) jp cls eq (by decide) c₁ c₂ red
  have zero : padicValNat 409 (Nat.totient 30)=0 := padicValNat.eq_zero_of_not_dvd (by decide)
  rw [zero,Nat.add_zero] at bound
  have one : 1≤a-fermatHeight 409 := by omega
  have big := Nat.pow_le_pow_right (by decide : 0<409) one
  omega

#print axioms largest_prime_power_bound
#print axioms family_409

#print axioms successor_prime_link
#print axioms repeated_prime_alternative
#print axioms largest_prime_square_irreducible

end CunninghamChain.CyclicJones
