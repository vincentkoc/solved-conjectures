import CunninghamSuccessorProgressionCount

/-! Removing primes below a fifth root leaves at most four factors
counted with multiplicity. Five already divides the following term. -/
namespace CunninghamChain.LinearPrefix
open Finset
open scoped Classical
noncomputable section

def smallPrimes (y : ℕ) := y.primesLE.filter fun q => 2<q ∧ q≠5
def modulus (y : ℕ) := ∏ q∈smallPrimes y,q

theorem modulus_coprime (y : ℕ) : Nat.Coprime 2 (modulus y) ∧ Nat.Coprime 5 (modulus y) := by
  have aux (q : ℕ) (hq : q∈smallPrimes y) : q.Prime ∧ 2<q ∧ q≠5 :=
    ⟨(Nat.mem_primesLE.mp (mem_filter.mp hq).1).2,(mem_filter.mp hq).2⟩
  constructor
  · exact Nat.Coprime.prod_right (fun q hq => (Nat.coprime_primes Nat.prime_two (aux q hq).1).mpr (aux q hq).2.1.ne)
  · exact Nat.Coprime.prod_right (fun q hq => (Nat.coprime_primes (by decide : Nat.Prime 5) (aux q hq).1).mpr (aux q hq).2.2.symm)

theorem rough (first : Bool) {x y p : ℕ} (prime : p.Prime) (seed : p∈seeds first x)
    (pass : (modulus y).Coprime (next first p)) : ∀ q : ℕ,q.Prime → q∣next first p → y<q := by
  intro q pr dv
  by_contra! le
  have hp := prime.two_le
  have res := (mem_filter.mp seed).2.2
  have two : q≠2 := by rintro rfl;cases first <;> simp [next] at dv <;> omega
  have fiveFree : q≠5 := by
    rintro rfl
    by_cases three : 3≤p
    · exact (terminal_five first three res).1 dv
    · have eq : p=2 := by omega
      subst p
      cases first
      · exact (by decide : ¬5∣next false 2) dv
      · exact (by decide : (2:ZMod 5)≠five true) res
  have mem : q∈smallPrimes y := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le,pr⟩,by have := pr.two_le;omega,fiveFree⟩
  exact pr.not_dvd_one (pass ▸ Nat.dvd_gcd (dvd_prod_of_mem id mem) dv)

theorem four_factor_bound {h n : ℕ} (hh : 3≤h) (np : 0<n) (size : n≤2*h^24+1)
    (least : ∀ q : ℕ,q.Prime → q∣n → h^5≤q) : n.primeFactorsList.length≤4 := by
  have prod (L : List ℕ) (allbig : ∀ q∈L,h^5≤q) : (h^5)^L.length≤L.prod := by
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.length_cons,pow_succ' (h^5) L.length,List.prod_cons]
      exact Nat.mul_le_mul (allbig a (by simp)) (ih (fun q hq => allbig _ (by simp [hq])))
  have high := prod n.primeFactorsList (fun q hq => least q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq))
  rw [Nat.prod_primeFactorsList np.ne'] at high
  by_contra! many
  have lo := (Nat.pow_le_pow_right (by positivity : 0<h^5) many).trans high
  rw [←pow_mul] at lo
  change h^25≤n at lo
  have factor : h^25=h^24*h := pow_succ ..
  have h2 : 2≤h^24 := (Nat.le_self_pow (by decide : 24≠0) h).trans' (by omega)
  nlinarith [Nat.mul_le_mul_left (h^24) hh]

#print axioms four_factor_bound
end
end CunninghamChain.LinearPrefix
