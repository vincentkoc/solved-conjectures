import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.Tactic

/-! Rational cyclotomic embeddings and automorphisms with a prescribed unit exponent. -/
namespace Arxiv.«2211.10788».HosoyaRadicalDegrees
open Polynomial IsCyclotomicExtension
noncomputable section

theorem conductor_embedding {E C : Type*} [Field E] [Field C] [CharZero E] [CharZero C]
    [Algebra ℚ E] [Algebra ℚ C] {d : ℕ} (hd : 0<d) [IsCyclotomicExtension {d} ℚ E]
    {z : E} {w : C} (hz : IsPrimitiveRoot z d) (hw : IsPrimitiveRoot w d) :
    ∃ f : E →ₐ[ℚ] C,f z=w := by
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero (d:ℚ) := ⟨by exact_mod_cast hd.ne'⟩
  let pb := hz.powerBasis ℚ
  have eq : minpoly ℚ pb.gen=cyclotomic d ℚ := by
    rw [show pb.gen=z from hz.powerBasis_gen ℚ]
    exact (hz.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hd)).symm
  have root : aeval w (minpoly ℚ pb.gen)=0 := by
    rw [eq,aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact hw.isRoot_cyclotomic hd
  exact ⟨pb.lift w root,by rw [←show pb.gen=z from hz.powerBasis_gen ℚ,pb.lift_gen]⟩

theorem conductor_action {C : Type*} [Field C] [CharZero C] [Algebra ℚ C]
    {M a : ℕ} (hm : 0<M) [IsCyclotomicExtension {M} ℚ C] (unit : a.Coprime M) :
    ∃ g : Gal(C/ℚ),∀ x : C,x^M=1 → g x=x^a := by
  let : NeZero M := ⟨hm.ne'⟩
  let : NeZero (M:ℚ) := ⟨by exact_mod_cast hm.ne'⟩
  let z := zeta M ℚ C
  have p : IsPrimitiveRoot z M := zeta_spec M ℚ C
  have q := p.pow_of_coprime a unit
  let g : Gal(C/ℚ) := fromZetaAut q (cyclotomic.irreducible_rat hm)
  have gz : g z=z^a := fromZetaAut_spec q (cyclotomic.irreducible_rat hm)
  refine ⟨g,?_⟩
  intro x h
  obtain ⟨i,_,rfl⟩ := p.eq_pow_of_pow_eq_one h
  rw [map_pow,gz,←pow_mul,←pow_mul,mul_comm]

theorem sublevel_action {C : Type*} [Field C] [Algebra ℚ C] {M a d b : ℕ} {g : Gal(C/ℚ)}
    (act : ∀ x : C,x^M=1 → g x=x^a) (hd : 0<d) (dv : d∣M) (eq : a ≡ b [MOD d])
    {w : C} (hw : IsPrimitiveRoot w d) : g w=w^b := by
  rw [act w ((hw.pow_eq_one_iff_dvd _).mpr dv)]
  apply (hw.isOfFinOrder hd.ne').pow_eq_pow_iff_modEq.mpr
  rwa [←hw.eq_orderOf]

theorem fixes_conductor {E C : Type*} [Field E] [Field C] [CharZero E] [Algebra ℚ E] [Algebra ℚ C]
    {d : ℕ} (hd : 0<d) [IsCyclotomicExtension {d} ℚ E]
    {z : E} (hz : IsPrimitiveRoot z d) (f : E →ₐ[ℚ] C) (g : Gal(C/ℚ))
    (fix : g (f z)=f z) : ∀ x,g (f x)=f x := by
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero (d:ℚ) := ⟨by exact_mod_cast hd.ne'⟩
  have eq : g.toAlgHom.comp f=f := (hz.powerBasis ℚ).algHom_ext (by rw [hz.powerBasis_gen ℚ];exact fix)
  exact fun x => DFunLike.congr_fun eq x

#print axioms conductor_embedding
#print axioms conductor_action
end
end Arxiv.«2211.10788».HosoyaRadicalDegrees
