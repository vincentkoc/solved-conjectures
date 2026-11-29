import HosoyaOddTorusCoordinates
import Mathlib.FieldTheory.SplittingField.Construction

/-! A rational splitting field for the cyclotomic and torus coordinates at each odd level. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Polynomial Finset QuinticTests DicksonModels DicksonDivisors PrimaryObstructions HosoyaRadicalClasses
noncomputable section

def toricPoly (K : Type*) [Field K] (n : ℕ) (b : Bool) : K[X] :=
  (X^n)^2-C (level b)*X^n+1

def family (K : Type*) [Field K] (n : ℕ) : Fin 6 → K[X] :=
  ![cyclotomic n K,X^2-C 5,toricPoly K n false,toricPoly K n true,model K n false,model K n true]

private theorem family_ne (K : Type*) [Field K] {n : ℕ} (hn : 0<n) (i : Fin 6) : family K n i≠0 := by
  have tor (b : Bool) : toricPoly K n b≠0 := by
    intro eq
    have h := congrArg (Polynomial.eval 0) eq
    simp [toricPoly,zero_pow hn.ne'] at h
  fin_cases i
  · exact (cyclotomic.monic n K).ne_zero
  · exact (monic_X_pow_sub_C (5:K) (by decide : 2≠0)).ne_zero
  · exact tor false
  · exact tor true
  · exact (model_degree K hn false).monic.ne_zero
  · exact (model_degree K hn true).monic.ne_zero

private theorem family_map {K F : Type*} [Field K] [Field F] (f : K →+* F) (n : ℕ) (i : Fin 6) :
    (family K n i).map f=family F n i := by
  fin_cases i <;> simp [family,toricPoly,level,model_map,map_cyclotomic,Polynomial.map_ofNat,_root_.map_ofNat]

def fieldPoly (n : ℕ) := ∏ i : Fin 6, family ℚ n i
abbrev FieldAt (n : ℕ) := (fieldPoly n).SplittingField

theorem field_splits {n : ℕ} (hn : 0<n) (i : Fin 6) : (family (FieldAt n) n i).Splits := by
  let f := algebraMap ℚ (FieldAt n)
  rw [←family_map f n i]
  apply (SplittingField.splits (fieldPoly n)).of_dvd
  · apply Polynomial.map_ne_zero
    exact prod_ne_zero_iff.mpr (fun j _ => family_ne ℚ hn j)
  · exact Polynomial.map_dvd f (dvd_prod_of_mem (family ℚ n) (mem_univ i))

theorem layer_exists {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ} [NeZero n]
    (sp : ∀ i, (family K n i).Splits) : Nonempty (Layer K n) := by
  let : CharZero K := Algebra.charZero_of_charZero ℚ K
  have hn := NeZero.pos n
  have cz : (cyclotomic n K).Splits := sp 0
  obtain ⟨z,hz⟩ := cz.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by
    rw [natDegree_cyclotomic]; exact (Nat.totient_pos.mpr hn).ne'))
  have prim : IsPrimitiveRoot z n := isRoot_cyclotomic_iff.mp hz
  have sq : ((X:K[X])^2-C 5).Splits := sp 1
  obtain ⟨s,hs⟩ := sq.exists_eval_eq_zero (by rw [degree_X_pow_sub_C (by decide : 0<2)]; decide)
  have s2 : s^2=5 := by simpa [sub_eq_zero] using hs
  let t := (s+1)/2
  let f : Golden →ₐ[ℚ] K := QuadraticAlgebra.lift ⟨t,by dsimp [t]; simp only [one_smul]; linear_combination s2/4⟩
  have pf : f phi=t := by change (0:ℚ) • (1:K) + (1:ℚ) • t = t; simp
  have val (b : Bool) : f (ratio b)=torusValue s b := by
    rw [ratio_coordinate]
    cases b <;> simp [torusValue,map_ofNat,_root_.map_ofNat,pf,t] <;> ring
  have roots (b : Bool) : ∃ x : K, x^n=f (ratio b) := by
    let u := torusValue s b
    let v := torusValue (-s) b
    obtain ⟨add,mul⟩ := torus_pair s2 b
    have fact : toricPoly K n b=(X^n-C u)*(X^n-C v) := by
      unfold toricPoly
      rw [←add,←show C u+C v=C (u+v) by rw [map_add],←show C u*C v=1 by rw [←map_mul,mul,map_one]]
      ring
    have split : (toricPoly K n b).Splits := by cases b; exact sp 2; exact sp 3
    have nz : toricPoly K n b≠0 := by cases b; exact family_ne K hn 2; exact family_ne K hn 3
    obtain ⟨x,h⟩ := (split.of_dvd nz ⟨_,fact⟩).exists_eval_eq_zero (degree_ne_of_natDegree_ne (by
      rw [natDegree_X_pow_sub_C]; exact hn.ne'))
    exact ⟨x,by simpa only [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero,val] using h⟩
  choose v hv using roots
  exact ⟨⟨f,z,prim,v,hv⟩⟩

#print axioms layer_exists
end
end Arxiv.«2211.10788».OddHosoyaAction
