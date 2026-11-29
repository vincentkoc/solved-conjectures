import HosoyaCyclotomicRadicalSquares
import HosoyaOddRadicalDegree

/-! The two radical generators and the degree at even levels containing
the square roots of the two torus points. -/
namespace Arxiv.«2211.10788».HosoyaEvenRadicals
open Polynomial HosoyaRadicalClasses
noncomputable section

theorem unequal_root_generators {E : Type*} [Field E] {n m : ℕ} (hn : 0<n) (hm : 0<m)
    {ζ η a b : E} (prim : IsPrimitiveRoot ζ n) (short : IsPrimitiveRoot η m) (na : a≠0) (nb : b≠0) :
    let L := ((X^n-C a)*(X^m-C b)).SplittingField
    ∃ r s : L,r^n=algebraMap E L a ∧ s^m=algebraMap E L b ∧ Algebra.adjoin E ({r,s}:Set L)=⊤ := by
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero m := ⟨hm.ne'⟩
  let p := (X^n-C a)*(X^m-C b)
  let L := p.SplittingField
  let f := algebraMap E L
  have splits : ((X^n-C (f a))*(X^m-C (f b))).Splits := by
    have sp := SplittingField.splits p
    change (((X^n-C a)*(X^m-C b)).map f).Splits at sp
    simpa only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C] using sp
  have sides := (splits_mul (monic_X_pow_sub_C _ hn.ne').ne_zero (monic_X_pow_sub_C _ hm.ne').ne_zero).mp splits
  have root {n : ℕ} (hn : 0<n) (x : E) (sp : (X^n-C (f x)).Splits) : ∃ r : L,r^n=f x := by
    obtain ⟨r,h⟩ := sp.exists_eval_eq_zero (by rw [degree_X_pow_sub_C hn];exact_mod_cast hn.ne')
    exact ⟨r,by simpa [sub_eq_zero] using h⟩
  obtain ⟨r,hr⟩ := root hn _ sides.1
  obtain ⟨s,hs⟩ := root hm _ sides.2
  refine ⟨r,s,hr,hs,?_⟩
  let V := Algebra.adjoin E ({r,s}:Set L)
  have belongs {n : ℕ} [NeZero n] {ζ : E} (pζ : IsPrimitiveRoot ζ n) {x t : L} (tV : t∈V) (nt : t≠0) (eq : x^n=t^n) : x∈V := by
    have rx : (x/t)^n=1 := by rw [div_pow,eq,div_self (pow_ne_zero _ nt)]
    obtain ⟨i,_,hi⟩ := (pζ.map_of_injective f.injective).eq_pow_of_pow_eq_one rx
    rw [←(eq_div_iff nt).mp hi]
    exact V.mul_mem (V.pow_mem (V.algebraMap_mem ζ) _) tV
  have nr : r≠0 := fun h => ((_root_.map_ne_zero f).mpr na) (by simpa only [h,zero_pow hn.ne'] using hr.symm)
  have ns : s≠0 := fun h => ((_root_.map_ne_zero f).mpr nb) (by simpa only [h,zero_pow hm.ne'] using hs.symm)
  apply top_unique
  rw [←SplittingField.adjoin_rootSet p]
  apply Algebra.adjoin_le
  intro x hx
  have h := (mem_rootSet.mp hx).2
  change (aeval x) ((X^n-C a)*(X^m-C b))=0 at h
  simp only [map_mul,map_sub,map_pow,aeval_X,aeval_C,mul_eq_zero,sub_eq_zero] at h
  rcases h with l|right
  · exact belongs prim (Algebra.subset_adjoin (Set.mem_insert ..)) nr (l.trans hr.symm)
  · exact belongs short (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))) ns (right.trans hs.symm)

theorem pair_root_generators {E : Type*} [Field E] {n : ℕ} (hn : 0<n)
    {ζ a b : E} (prim : IsPrimitiveRoot ζ n) (na : a≠0) (nb : b≠0) :
    let L := ((X^n-C a)*(X^n-C b)).SplittingField
    ∃ r s : L,r^n=algebraMap E L a ∧ s^n=algebraMap E L b ∧ Algebra.adjoin E ({r,s}:Set L)=⊤ :=
  unequal_root_generators hn hn prim prim na nb

#print axioms unequal_root_generators

theorem square_pair_degree {E : Type*} [Field E] [CharZero E] {m : ℕ}
    (hm : 0<m) {ζ : E} (prim : IsPrimitiveRoot ζ (2*m)) {a b u v : E}
    (na : a≠0) (nb : b≠0) (hu : u^2=a) (hv : v^2=b)
    (exponents : ∀ i j : ℕ,(∃ y : E,y^(2*m)=a^i*b^j) → m∣i ∧ m∣j) :
    Module.finrank E ((X^(2*m)-C a)*(X^(2*m)-C b)).SplittingField=m^2 := by
  let L := ((X^(2*m)-C a)*(X^(2*m)-C b)).SplittingField
  let f := algebraMap E L
  have generators : ∃ r s : L,r^(2*m)=f a ∧ s^(2*m)=f b ∧
      Algebra.adjoin E ({r,s}:Set L)=⊤ := pair_root_generators (by omega : 0<2*m) prim na nb
  obtain ⟨r,s,hr,hs,gen⟩ := generators
  have choose {t : L} {c a : E} (ht : t^(2*m)=f a) (hc : c^2=a) :
      ∃ d : E,d^2=a ∧ t^m=f d := by
    have eq : (t^m)^2=(f c)^2 := by rw [←pow_mul,mul_comm m 2,ht,←map_pow,hc]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with l|rr
    · exact ⟨c,hc,l⟩
    · exact ⟨-c,by simpa using hc,by simpa using rr⟩
  obtain ⟨c,hc,rc⟩ := choose hr hu
  obtain ⟨d,hd,sd⟩ := choose hs hv
  have ind (i j : ℕ) (h : ∃ y : E,y^m=c^i*d^j) : m∣i ∧ m∣j := by
    obtain ⟨y,hy⟩ := h
    apply exponents i j
    refine ⟨y,?_⟩
    rw [mul_comm 2 m,pow_mul,hy,mul_pow,←pow_mul,←pow_mul,mul_comm i 2,mul_comm j 2,
      pow_mul c,pow_mul d,hc,hd]
  obtain ⟨ξ,pξ⟩ := primitive_at_divisor (by omega : 0<2*m) (dvd_mul_left m 2) prim
  have nr : r≠0 := fun h => ((_root_.map_ne_zero f).mpr na) (by simpa only [h,zero_pow (by omega : 2*m≠0)] using hr.symm)
  have ns : s≠0 := fun h => ((_root_.map_ne_zero f).mpr nb) (by simpa only [h,zero_pow (by omega : 2*m≠0)] using hs.symm)
  let : NeZero m := ⟨hm.ne'⟩
  let : IsGalois E L := ⟨⟩
  change Module.finrank E L=m^2
  exact radical_pair_degree pξ nr ns rc sd ind gen

theorem even_splitting_degree {E : Type*} [Field E] [CharZero E] [Algebra ℚ E]
    [Algebra Golden E] [IsScalarTower ℚ Golden E] [FiniteDimensional ℚ E] [IsAbelianGalois ℚ E]
    {m : ℕ} (hm : 0<m) {ζ : E} (prim : IsPrimitiveRoot ζ (2*m))
    {u v : E} (hu : u^2=algebraMap Golden E A) (hv : v^2=algebraMap Golden E B) :
    Module.finrank E (pairPolynomial E (2*m)).SplittingField=m^2 := by
  obtain ⟨w,wa,wb,_,_⟩ := place_eleven
  have na : A≠0 := fun h => wa (by rw [h,map_zero])
  have nb : B≠0 := fun h => wb (by rw [h,map_zero])
  apply square_pair_degree hm prim ((_root_.map_ne_zero _).mpr na) ((_root_.map_ne_zero _).mpr nb) hu hv
  intro i j h
  apply half_exponents (E:=E) hm i j
  simpa only [map_mul,map_pow] using h

theorem degree_at_44 {E : Type*} [Field E] [CharZero E] [Algebra ℚ E]
    [Algebra Golden E] [IsScalarTower ℚ Golden E] [FiniteDimensional ℚ E] [IsAbelianGalois ℚ E]
    {m : ℕ} (hm : 0<m) {ζ : E} (prim : IsPrimitiveRoot ζ (2*m)) (dv : 44∣2*m) :
    Module.finrank E (pairPolynomial E (2*m)).SplittingField=m^2 := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := radical_squares (E:=E) (by omega : 0<2*m) dv prim
  exact even_splitting_degree hm prim hu hv

#print axioms pair_root_generators
#print axioms even_splitting_degree
#print axioms degree_at_44
end
end Arxiv.«2211.10788».HosoyaEvenRadicals
