import HosoyaNonmonicWitnessDegrees
import HosoyaMonicImpostorWitness
import HosoyaNaturalPolynomialTests

/-! The exact least degree for a missed canonical prime value at each
positive leading coefficient of the index polynomial. -/
namespace Arxiv.«2211.10788».LeadingCoefficient
open Polynomial PrimeFibre RootObstruction
open scoped Classical
noncomputable section

def impostorDegrees (a E : ℕ) : Set ℕ := {n | ∃ P : ℤ[X],
  P.leadingCoeff=(a:ℤ) ∧ P.natDegree=n ∧ naturalTests P E ∧ ∀ x : ℤ, naturalValue P x≠5}

theorem mem_impostorDegrees {a E n : ℕ} (ha : 0<a) (he : 0<E) :
    n∈impostorDegrees a E ↔ ∃ P : ℤ[X], P.leadingCoeff=(a:ℤ) ∧
    P.natDegree=n ∧ PrimeIntersective P ∧ ∀ x : ℤ, P.eval x≠0 := by
  constructor
  · rintro ⟨P,lc,deg,tests,no⟩
    have pos : 0<P.leadingCoeff := lc ▸ (by exact_mod_cast ha)
    exact ⟨P,lc,deg,(natural_tests_iff P pos he).mp tests,fun x z => no x ((naturalValue_five P x).mpr z)⟩
  · rintro ⟨P,lc,deg,tests,no⟩
    have pos : 0<P.leadingCoeff := lc ▸ (by exact_mod_cast ha)
    exact ⟨P,lc,deg,(natural_tests_iff P pos he).mpr tests,fun x z => no x ((naturalValue_five P x).mp z)⟩

def leastDegree (a : ℕ) := if a=1 then 5 else if IsPrimePow a then 3 else 2

theorem least_degree_by_leading_coefficient {a E : ℕ} (ha : 0<a) (he : 0<E) :
    IsLeast (impostorDegrees a E) (leastDegree a) := by
  have member := fun {n : ℕ} => @mem_impostorDegrees a E n ha he
  by_cases one : a=1
  · subst a
    rw [leastDegree,if_pos rfl]
    refine ⟨member.mpr ⟨quintic19,by simpa using monic_witness⟩,?_⟩
    intro n inn
    obtain ⟨P,lc,deg,inter,missing⟩ := member.mp inn
    by_contra! low
    obtain ⟨x,hx⟩ := monic_root_of_local (P:=P) (by simpa [Monic] using lc)
      (by omega) (localRoots_of_prime inter)
    exact missing x hx
  have big : 1<a := by omega
  by_cases pow : IsPrimePow a
  · rw [leastDegree,if_neg one,if_pos pow]
    refine ⟨member.mpr ⟨cubic a,cubic_witness big⟩,?_⟩
    intro n inn
    obtain ⟨P,lc,deg,inter,missing⟩ := member.mp inn
    by_contra! low
    obtain ⟨x,hx⟩ := quadratic_root_of_local lc pow (by omega) (localRoots_of_prime inter)
    exact missing x hx
  · rw [leastDegree,if_neg one,if_neg pow]
    obtain ⟨u,v,up,vp,cp,eq⟩ := coprime_factorization big pow
    refine ⟨member.mpr ⟨quadratic u v,eq ▸ quadratic_witness up vp cp⟩,?_⟩
    intro n inn
    obtain ⟨P,_,deg,inter,missing⟩ := member.mp inn
    by_contra! low
    obtain ⟨x,hx⟩ := linear_root_of_local (by omega) (localRoots_of_prime inter)
    exact missing x hx

#print axioms least_degree_by_leading_coefficient
end
end Arxiv.«2211.10788».LeadingCoefficient
