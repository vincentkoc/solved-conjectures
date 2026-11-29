import ThetaTernaryPrimeDensity
import ThetaTernaryPrimeFactors

/-! Uniform minorization of the first-summand density at arbitrary modulus
and every odd natural target. -/
namespace Arxiv.«2501.03234».ThetaTernaryMarginalDensity
open Finset ThetaFiniteSummandDensity ThetaTernaryMarginalProduct UniqueFactorizationMonoid
noncomputable section

private theorem factorize {p b : ℕ} [NeZero p] [NeZero b] (hc : p.Coprime b) (n a : ℕ) :
    density (ZMod (p*b)) (n:ZMod (p*b)) (a:ZMod (p*b))=
      density (ZMod p) (n:ZMod p) (a:ZMod p)*density (ZMod b) (n:ZMod b) (a:ZMod b) := by
  let e := ZMod.chineseRemainder hc
  rw [ThetaFiniteSummandDensity.equiv e,ThetaFiniteSummandDensity.prod]
  simp only [map_natCast,Prod.fst_natCast,Prod.snd_natCast]

private theorem squarefree (M : ℕ) : ∀ [NeZero M],Squarefree M → ∀ n a : ℕ,Odd n → a.Coprime M →
    (∏ p∈M.primeFactors,lowerWeight p)≤density (ZMod M) (n:ZMod M) (a:ZMod M) := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro inst hs n a hn ha
    by_cases hM : M=1
    · subst M
      have hu (x : ZMod 1) : IsUnit x := by rw [Subsingleton.elim x 1];exact isUnit_one
      have hi (x : ZMod 1) : unitIndicator (ZMod 1) x=1 := if_pos (hu x)
      simp [density,unitCount,completions,total,hi]
    · let p := M.minFac
      have hp : p.Prime := Nat.minFac_prime hM
      let : Fact p.Prime := ⟨hp⟩
      obtain ⟨b,hb⟩ := Nat.minFac_dvd M
      change M=p*b at hb
      have hbpos : 0 < b := by by_contra! he;have hh : b=0 := Nat.eq_zero_of_le_zero he;simp [hh] at hb;exact NeZero.ne M hb
      let : NeZero b := ⟨hbpos.ne'⟩
      have hbn : b<M := by rw [hb];nlinarith only [hp.one_lt,hbpos,Nat.mul_le_mul_right b hp.two_le]
      have hpb := Nat.coprime_of_squarefree_mul (hb ▸ hs)
      have hbs : Squarefree b := hs.squarefree_of_dvd (by rw [hb];exact dvd_mul_left b p)
      have hpa : a.Coprime p := ha.coprime_dvd_right (by rw [hb];exact dvd_mul_right p b)
      have hba : a.Coprime b := ha.coprime_dvd_right (by rw [hb];exact dvd_mul_left b p)
      have hdt := @ih b hbn ‹NeZero b› hbs n a hn hba
      have hpt := ThetaTernaryPrimeDensity.prime p (n:ZMod p) (a:ZMod p) ((ZMod.isUnit_iff_coprime _ _).mpr hpa) (by
        intro h₂ he
        rw [ZMod.natCast_eq_zero_iff] at he
        exact hn.not_two_dvd_nat (h₂ ▸ he))
      have hp0 : (0:ℝ)≤lowerWeight p := by
        have hh := primes {p} (by simp [hp]);simp only [prod_singleton] at hh;linarith
      have hb0 : 0≤∏ q∈b.primeFactors,lowerWeight q :=
        (by norm_num : (0:ℝ)≤1/2).trans (primes _ (fun _ h => (Nat.mem_primeFactors.mp h).1))
      have step (N : ℕ) [NeZero N] (hN : N=p*b) : (∏ q∈N.primeFactors,lowerWeight q)≤
          density (ZMod N) (n:ZMod N) (a:ZMod N) := by
        subst N
        rw [factorize hpb,hpb.primeFactors_mul,hp.primeFactors,prod_union]
        · rw [prod_singleton]
          exact mul_le_mul hpt hdt hb0 (hp0.trans hpt)
        · simpa only [Finset.disjoint_singleton_left] using
            (show p∉b.primeFactors from fun hh => hp.coprime_iff_not_dvd.mp hpb (Nat.dvd_of_mem_primeFactors hh))
      exact step M hb

theorem uniform {M : ℕ} [NeZero M] (n a : ℕ) (hn : Odd n) (ha : a.Coprime M) :
    1/2≤density (ZMod M) (n:ZMod M) (a:ZMod M) := by
  let r := radical M
  let : NeZero r := ⟨(Nat.radical_pos M).ne'⟩
  have hr : r∣M := radical_dvd_self
  let φ := ZMod.castHom hr (ZMod r)
  have hh := ThetaFiniteSummandDensity.pull φ (ZMod.castHom_surjective hr)
    (ThetaTernaryPrimeFactors.reflects hr (dvd_refl _)) (n:ZMod M) (a:ZMod M)
  rw [hh,map_natCast,map_natCast]
  exact (primes r.primeFactors (fun _ h => (Nat.mem_primeFactors.mp h).1)).trans
    (squarefree r squarefree_radical n a hn (ha.coprime_dvd_right hr))

#print axioms uniform
end
end Arxiv.«2501.03234».ThetaTernaryMarginalDensity
