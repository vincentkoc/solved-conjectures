import HosoyaAbelianRadicalClasses
import HosoyaIndependentRadicalTranslations
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.FieldTheory.SplittingField.Construction

/-! The full degree of the two Hosoya radical extensions at every odd level. -/
namespace Arxiv.«2211.10788».HosoyaRadicalClasses
open Polynomial
noncomputable section

def pairPolynomial (E : Type*) [Field E] [Algebra Golden E] (n : ℕ) : E[X] :=
  (X^n-C (algebraMap Golden E A))*(X^n-C (algebraMap Golden E B))

/-- The simultaneous splitting field over a finite abelian base containing the nth roots of unity
has relative degree n² at every odd level, including composite ones. -/
theorem abelian_splitting_degree (E : Type*) [Field E] [Algebra Golden E]
    [FiniteDimensional Golden E] [IsAbelianGalois Golden E]
    {n : ℕ} (odd : Odd n) {ζ : E} (prim : IsPrimitiveRoot ζ n) :
    Module.finrank E (pairPolynomial E n).SplittingField = n^2 := by
  let : NeZero n := ⟨odd.pos.ne'⟩
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap Golden E).injective
  let p := pairPolynomial E n
  let L := p.SplittingField
  let f := algebraMap E L
  let a := algebraMap Golden E A
  let b := algebraMap Golden E B
  have nonzero : A≠0 ∧ B≠0 := by
    obtain ⟨g,ha,hb,_,_⟩ := place_eleven
    exact ⟨fun h => ha (by rw [h,map_zero]),fun h => hb (by rw [h,map_zero])⟩
  have na : f a ≠ 0 := by simpa [f,a] using nonzero.1
  have nb : f b ≠ 0 := by simpa [f,b] using nonzero.2
  have splits : ((X^n-C (f a))*(X^n-C (f b))).Splits := by
    have sp := SplittingField.splits p
    change (((X^n-C a)*(X^n-C b)).map f).Splits at sp
    simpa only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C] using sp
  have sides := (splits_mul (monic_X_pow_sub_C _ odd.pos.ne').ne_zero
    (monic_X_pow_sub_C _ odd.pos.ne').ne_zero).mp splits
  have root (x : E) (sp : (X^n-C (f x)).Splits) : ∃ r : L, r^n=f x := by
    obtain ⟨r,h⟩ := sp.exists_eval_eq_zero (by rw [degree_X_pow_sub_C odd.pos]; exact_mod_cast odd.pos.ne')
    exact ⟨r,by simpa [sub_eq_zero] using h⟩
  obtain ⟨r,hr⟩ := root _ sides.1
  obtain ⟨s,hs⟩ := root _ sides.2
  have nr : r≠0 := fun z => na (by rw [←hr,z,zero_pow odd.pos.ne'])
  have ns : s≠0 := fun z => nb (by rw [←hs,z,zero_pow odd.pos.ne'])
  let V := Algebra.adjoin E ({r,s}:Set L)
  have belongs {x t : L} (tV : t ∈ V) (nt : t≠0) (eq : x^n=t^n) : x∈V := by
    have rx : (x/t)^n=1 := by rw [div_pow,eq,div_self (pow_ne_zero _ nt)]
    obtain ⟨i,_,hi⟩ := (prim.map_of_injective f.injective).eq_pow_of_pow_eq_one rx
    have xx := (eq_div_iff nt).mp hi
    rw [←xx]
    exact V.mul_mem (V.pow_mem (V.algebraMap_mem ζ) _) tV
  have gen : V=⊤ := by
    apply top_unique
    rw [←SplittingField.adjoin_rootSet p]
    apply Algebra.adjoin_le
    intro x hx
    have h := (mem_rootSet.mp hx).2
    change (aeval x) ((X^n-C a)*(X^n-C b))=0 at h
    simp only [map_mul,map_sub,map_pow,aeval_X,aeval_C,mul_eq_zero,sub_eq_zero] at h
    rcases h with l|right
    · exact belongs (Algebra.subset_adjoin (Set.mem_insert ..)) nr (l.trans hr.symm)
    · exact belongs (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))) ns (right.trans hs.symm)
  have independence (i j : ℕ) : (∃ y : E, y^n=a^i*b^j) → n∣i ∧ n∣j := by
    simpa only [a,b,map_mul,map_pow] using (abelian_relation_iff E odd i j).mp
  let : IsGalois E L := ⟨⟩
  change Module.finrank E L = n^2
  exact radical_pair_degree prim nr ns hr hs independence gen

/-- No auxiliary hypothesis on the cyclotomic base is needed. -/
theorem cyclotomic_splitting_degree {n : ℕ} (odd : Odd n) :
    Module.finrank (CyclotomicField n Golden) (pairPolynomial (CyclotomicField n Golden) n).SplittingField = n^2 := by
  let : NeZero n := ⟨odd.pos.ne'⟩
  let E := CyclotomicField n Golden
  let : FiniteDimensional Golden E := IsCyclotomicExtension.finiteDimensional {n} Golden E
  let : IsAbelianGalois Golden E := IsCyclotomicExtension.isAbelianGalois {n} Golden E
  obtain ⟨ζ,prim⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot Golden E (Set.mem_singleton n) odd.pos.ne'
  exact abelian_splitting_degree E odd prim

#print axioms abelian_splitting_degree
#print axioms cyclotomic_splitting_degree
end
end Arxiv.«2211.10788».HosoyaRadicalClasses
