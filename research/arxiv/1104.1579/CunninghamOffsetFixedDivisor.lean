import CunninghamOffsetLocalExponent
import CunninghamPairedFixedDivisor

/-! The greatest common divisor over all prime bases above any threshold. -/
namespace CunninghamChain.ShiftedDivisor
open Finset

noncomputable def offsetDivisor (h k : ℕ) := ∏ q∈(2*k).primesLE,q^localExponent h k q

theorem divisor_positive (h k : ℕ) : 0<offsetDivisor h k := prod_pos fun _ mem =>
  pow_pos (Nat.prime_of_mem_primesLE mem).pos _

theorem divisor_valuation (h k : ℕ) {q : ℕ} (pr : q.Prime) :
    (offsetDivisor h k).factorization q=localExponent h k q := by
  rw [offsetDivisor,Nat.factorization_prod_apply fun r hr =>
    pow_ne_zero _ (Nat.prime_of_mem_primesLE hr).ne_zero]
  have other (r : ℕ) (hr : r∈(2*k).primesLE) (ne : r≠q) :
      (r^localExponent h k r).factorization q=0 := by
    rw [(Nat.prime_of_mem_primesLE hr).factorization_pow]
    exact Finsupp.single_eq_of_ne ne.symm
  by_cases mem : q∈(2*k).primesLE
  · rw [sum_eq_single q (fun r hr ne => other r hr ne) (by simp [mem]),Nat.factorization_pow_self pr]
  · rw [sum_eq_zero (fun r hr => other r hr (fun eq => mem (eq ▸ hr)))]
    exact (outside_support pr (by by_contra! le;exact mem (Nat.mem_primesLE.mpr ⟨le,pr⟩))).symm

theorem divisor_dvd (h k : ℕ) {x : ℕ} (xp : 0<x) : offsetDivisor h k∣paired h k x := by
  apply (Nat.factorization_le_iff_dvd (divisor_positive h k).ne' (paired_pos h k xp).ne').mp
  intro q
  by_cases pr : q.Prime
  · rw [divisor_valuation h k pr]
    exact (offset_minimum h k pr).2 x xp
  · simp [Nat.factorization_eq_zero_of_not_prime _ pr]

theorem prime_minima (h k : ℕ) (T : Finset ℕ) (pr : ∀ q∈T,q.Prime) :
    {p : ℕ | p.Prime ∧ ∀ q∈T,(paired h k p).factorization q=localExponent h k q}.Infinite := by
  classical
  choose! a pos cop val using fun q hq => (offset_minimum h k (pr q hq)).1
  let m (q : ℕ) := q^(localExponent h k q+1)
  let W := ∏ q∈T,m q
  have nz (q : ℕ) (hq : q∈T) : m q≠0 := pow_ne_zero _ (pr q hq).ne_zero
  let u := Nat.chineseRemainderOfFinset a m T nz (fun q hq r hr ne =>
    (((Nat.coprime_primes (pr q hq) (pr r hr)).mpr ne).pow_left _).pow_right _)
  have units : u.val.Coprime W := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    rw [Nat.coprime_iff_gcd_eq_one,(u.property q hq).gcd_eq]
    exact (cop q hq).pow_right _
  have wp : W≠0 := (prod_pos (fun q hq => Nat.pos_of_ne_zero (nz q hq))).ne'
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p,gt,pp,eq⟩ := Nat.forall_exists_prime_gt_and_modEq N wp units
  refine ⟨p,⟨pp,fun q hq => ?_⟩,gt⟩
  have cls := (eq.of_dvd (dvd_prod_of_mem m hq)).trans (u.property q hq)
  exact val_congr (pr q hq) pp.pos (pos q hq) cls h k (val q hq)

theorem divisor_iff (h k b D : ℕ) :
    (∀ p>b,p.Prime → D∣paired h k p) ↔ D∣offsetDivisor h k := by
  constructor
  · intro all
    have dn : D≠0 := by
      obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (b+1)
      intro eq
      exact (paired_pos h k pr.pos).ne' (zero_dvd_iff.mp (eq ▸ all p (by omega) pr))
    apply (Nat.factorization_le_iff_dvd dn (divisor_positive h k).ne').mp
    intro q
    by_cases pr : q.Prime
    · have inf := prime_minima h k {q} (by simpa using pr)
      obtain ⟨p,⟨pp,hit⟩,gt⟩ := inf.exists_gt b
      rw [divisor_valuation h k pr,←hit q (mem_singleton_self _)]
      exact (Nat.factorization_le_iff_dvd dn (paired_pos h k pp.pos).ne').mpr (all p gt pp) q
    · simp [Nat.factorization_eq_zero_of_not_prime _ pr]
  · intro div p _ pp
    exact div.trans (divisor_dvd h k pp.pos)

theorem unshifted_divisor (k : ℕ) : offsetDivisor 0 k=PairedFixedDivisor.fixedDivisor k := by
  apply Nat.dvd_antisymm
  · apply (PairedFixedDivisor.fixed_divisor_iff k 0 _).mp
    intro p _ pp
    simpa only [paired_zero] using divisor_dvd 0 k pp.pos
  · apply (divisor_iff 0 k 0 _).mp
    intro p _ pp
    rw [paired_zero]
    exact PairedFixedDivisor.fixed_dvd k pp.pos

#print axioms prime_minima
#print axioms divisor_iff
#print axioms unshifted_divisor
end CunninghamChain.ShiftedDivisor
