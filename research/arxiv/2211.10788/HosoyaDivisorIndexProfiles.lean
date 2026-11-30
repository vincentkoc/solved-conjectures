import HosoyaJointDivisorIndexClasses

/-! Mixed presence and absence of fixed divisors in affine upper terms. -/
namespace Arxiv.«2211.10788».AlmostPrimeSupport
open Finset
open scoped Classical ArithmeticFunction.Omega
noncomputable section

def profile (S : Finset Test) (n : ℕ) := S.filter (fun i => i.hit n)
def reducedCells (S A : Finset Test) :=
  ((range (jointPeriod S)).filter (·.Coprime (jointPeriod S))).filter (fun n => profile S n = A)

theorem profile_eq_of_class (S : Finset Test) {s n : ℕ} (h : n ≡ s [MOD jointPeriod S]) :
    profile S n = profile S s := by
  ext i
  simp only [profile,mem_filter]
  apply and_congr_right
  intro hi
  have cls := h.of_dvd (Finset.dvd_lcm (f:=Test.period) hi)
  constructor
  · intro hn
    exact (affine_hit_class hn s).mpr cls.symm
  · intro hs
    exact (affine_hit_class hs n).mpr cls

/-- The smallest forced factor count among the compatible residues decides every budget,
including for mixed patterns with absent divisors. -/
theorem profile_almost_prime_iff (S A : Finset Test) (k : ℕ) :
    (∀ B : ℕ, ∃ n>B, Nat.IsAlmostPrime k n ∧ profile S n=A) ↔
    ∃ r<jointPeriod S, profile S r=A ∧ Ω (r.gcd (jointPeriod S))<k := by
  let L := jointPeriod S
  have lp := jointPeriod_pos S
  constructor
  · intro many
    obtain ⟨n,large,nk,cell⟩ := many L
    let r := n%L
    have cls : r ≡ n [MOD L] := Nat.mod_modEq ..
    have dv : n.gcd L ∣ n := Nat.gcd_dvd_left ..
    have le := Nat.le_of_dvd lp (Nat.gcd_dvd_right n L)
    have cost := AlmostPrimeClosure.factors_lt_of_proper_dvd nk.1 dv (le.trans_lt large)
    exact ⟨r,Nat.mod_lt _ lp,(profile_eq_of_class S cls).trans cell,cls.gcd_eq.symm ▸ cost.trans_eq nk.2⟩
  · rintro ⟨r,_,cell,cost⟩ B
    obtain ⟨n,large,nk,cls⟩ := (unbounded_class_iff lp).mpr cost B
    exact ⟨n,large,nk,(profile_eq_of_class S cls).trans cell⟩

theorem profile_prime_iff (S A : Finset Test) :
    (∀ B : ℕ, ∃ n>B, n.Prime ∧ profile S n=A) ↔ (reducedCells S A).Nonempty := by
  simp only [←Nat.isAlmostPrime_one_iff,profile_almost_prime_iff]
  have lp := jointPeriod_pos S
  constructor
  · rintro ⟨r,lt,eq,budget⟩
    have gp := Nat.gcd_pos_of_pos_right r lp
    have one := (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp
      (show Ω (r.gcd (jointPeriod S))=0 by omega)).resolve_left gp.ne'
    exact ⟨r,by simpa [reducedCells] using And.intro (And.intro lt one) eq⟩
  · rintro ⟨r,hr⟩
    simp only [reducedCells,mem_filter,mem_range] at hr
    exact ⟨r,hr.1.1,hr.2,by rw [hr.1.2.gcd_eq_one]; simp⟩

theorem exceptional_prime_dvd_period {S A : Finset Test} (empty : reducedCells S A=∅)
    {q : ℕ} (hq : q.Prime) (h : profile S q=A) : q ∣ jointPeriod S := by
  by_contra no
  let L := jointPeriod S
  have cop := hq.coprime_iff_not_dvd.mpr no
  have cls := Nat.mod_modEq q L
  have mem : q%L∈reducedCells S A := by
    simp only [reducedCells,mem_filter,mem_range]
    exact ⟨⟨Nat.mod_lt _ (jointPeriod_pos S),cls.gcd_eq.trans cop⟩,(profile_eq_of_class S cls).trans h⟩
  simp [empty] at mem

#print axioms profile_eq_of_class
#print axioms profile_almost_prime_iff
#print axioms profile_prime_iff
#print axioms exceptional_prime_dvd_period
end
end Arxiv.«2211.10788».AlmostPrimeSupport
