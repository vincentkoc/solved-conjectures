import HosoyaQuinticWitnesses

/-! A common normal field for the fifth roots and the two Hosoya trace polynomials. -/
namespace Arxiv.«2211.10788».QuinticTests
open Polynomial Finset DicksonModels PrimaryObstructions
noncomputable section

def level {K : Type*} [Field K] (b : Bool) : K := if b then 27/11 else -3

def toric {K : Type*} [Field K] (b : Bool) : K[X] :=
  X^10-C (level b)*X^5+1

def family (K : Type*) [Field K] : Fin 5 → K[X] :=
  ![cyclotomic 5 K,toric false,toric true,model K 5 false,model K 5 true]

theorem family_monic (K : Type*) [Field K] (i : Fin 5) : (family K i).Monic := by
  fin_cases i
  · exact cyclotomic.monic 5 K
  · change (X^10-C _*X^5+1 : K[X]).Monic
    monicity!
  · change (X^10-C _*X^5+1 : K[X]).Monic
    monicity!
  · exact (model_degree K (by decide : 0<5) false).monic
  · exact (model_degree K (by decide : 0<5) true).monic

theorem family_map {K L : Type*} [Field K] [Field L] (f : K →+* L) (i : Fin 5) :
    (family K i).map f=family L i := by
  fin_cases i <;> simp [family,toric,level,model_map,map_cyclotomic,Polynomial.map_ofNat,
    _root_.map_ofNat]

def commonPoly := ∏ i : Fin 5, family ℚ i
abbrev QuinticField := commonPoly.SplittingField

theorem family_splits (i : Fin 5) : (family QuinticField i).Splits := by
  let f := algebraMap ℚ QuinticField
  have mon : commonPoly.Monic := monic_prod_of_monic _ _ (fun j _ => family_monic _ j)
  rw [←family_map f i]
  exact (SplittingField.splits commonPoly).of_dvd (mon.map f).ne_zero
    (Polynomial.map_dvd f (dvd_prod_of_mem (family ℚ) (mem_univ i)))

def radicalFive {K : Type*} [Field K] (z : K) := 2*traceValue z+1

theorem radicalFive_sq {K : Type*} [Field K] {z : K} (hz : IsPrimitiveRoot z 5) :
    (radicalFive z)^2=5 := by
  have nz := hz.ne_zero (by decide)
  have eq := hz.geom_sum_eq_zero (by decide)
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero] at eq
  unfold radicalFive traceValue
  field_simp
  linear_combination 4*eq

def torusValue {K : Type*} [Field K] (s : K) (b : Bool) : K :=
  if b then (27+7*s)/22 else (-3+s)/2

theorem torus_pair {K : Type*} [Field K] [CharZero K] {s : K} (hs : s^2=5) (b : Bool) :
    torusValue s b + torusValue (-s) b = level b ∧
    torusValue s b * torusValue (-s) b = 1 := by
  cases b <;> norm_num [level,torusValue] <;> constructor <;> ring_nf <;> rw [hs] <;> norm_num

structure Data (K : Type*) [Field K] where
  z : K
  primitive : IsPrimitiveRoot z 5
  lift : Bool → K
  fifth : ∀ b, lift b ^ 5 = torusValue (radicalFive z) b

theorem data_of_family_splits {K : Type*} [Field K] [CharZero K]
    (spFamily : ∀ i, (family K i).Splits) : Nonempty (Data K) := by
  have sp : (cyclotomic 5 K).Splits := spFamily 0
  obtain ⟨z,hz⟩ := sp.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by
    rw [natDegree_cyclotomic]; decide))
  have hp : IsPrimitiveRoot z 5 := isRoot_cyclotomic_iff.mp hz
  have lift (b : Bool) : ∃ x : K, x^5=torusValue (radicalFive z) b := by
    let s := radicalFive z
    have ⟨add,mul⟩ := torus_pair (radicalFive_sq hp) b
    let u := torusValue s b
    let v := torusValue (-s) b
    have e : toric b = (X^5-C u)*(X^5-C v) := by
      unfold toric
      rw [←add,show (1:K[X])=C (1:K) by simp,←mul,map_mul,map_add]
      dsimp only [u,v,s]
      ring
    have split : (toric (K:=K) b).Splits := by
      cases b
      · exact spFamily 1
      · exact spFamily 2
    have nz : toric (K:=K) b ≠ 0 := by
      cases b
      · exact (family_monic K 1).ne_zero
      · exact (family_monic K 2).ne_zero
    have root := (split.of_dvd nz ⟨_,e⟩).exists_eval_eq_zero
      (degree_ne_of_natDegree_ne (by rw [natDegree_X_pow_sub_C]; decide))
    simpa only [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] using root
  choose a ha using lift
  exact ⟨⟨z,hp,a,ha⟩⟩

theorem data_exists : Nonempty (Data QuinticField) := data_of_family_splits family_splits

#print axioms data_of_family_splits
#print axioms family_splits
#print axioms radicalFive_sq
#print axioms torus_pair
#print axioms data_exists
end
end Arxiv.«2211.10788».QuinticTests
