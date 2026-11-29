import HosoyaFifthTowerRadicals

/-! A normal field containing the two Hosoya radicals at a prescribed fifth-power level. -/
namespace Arxiv.«2211.10788».FifthTower
open Polynomial Finset QuinticTests DicksonModels Erdos478.FrobeniusCounts
noncomputable section

def toricPoly (K : Type*) [Field K] (e : ℕ) (b : Bool) : K[X] :=
  (X^modulus e)^2-C (level b)*X^modulus e+1

def family (K : Type*) [Field K] (e : ℕ) : Fin 8 → K[X] :=
  ![cyclotomic (modulus e) K,toricPoly K e false,toricPoly K e true,model K 5 false,model K 5 true,
    model K (modulus e) false,model K (modulus e) true,model K (5^e) true]

private theorem family_ne (K : Type*) [Field K] (e : ℕ) (i : Fin 8) : family K e i≠0 := by
  have nz (b : Bool) : toricPoly K e b≠0 := by
    intro eq
    have h := congrArg (eval (0:K)) eq
    simp [toricPoly,zero_pow (by positivity : modulus e≠0)] at h
  fin_cases i
  · exact (cyclotomic.monic ..).ne_zero
  · exact nz false
  · exact nz true
  · exact (model_degree K (by decide : 0<5) false).monic.ne_zero
  · exact (model_degree K (by decide : 0<5) true).monic.ne_zero
  · exact (model_degree K (by positivity : 0 < modulus e) false).monic.ne_zero
  · exact (model_degree K (by positivity : 0 < modulus e) true).monic.ne_zero
  · exact (model_degree K (by positivity : 0 < 5^e) true).monic.ne_zero

private theorem family_map {K F : Type*} [Field K] [Field F] (f : K →+* F) (e : ℕ) (i : Fin 8) :
    (family K e i).map f=family F e i := by
  fin_cases i <;> simp [family,toricPoly,level,model_map,map_cyclotomic,Polynomial.map_ofNat,_root_.map_ofNat]

def fieldPoly (e : ℕ) := ∏ i : Fin 8, family ℚ e i
abbrev FieldAt (e : ℕ) := (fieldPoly e).SplittingField

theorem field_splits (e : ℕ) (i : Fin 8) : (family (FieldAt e) e i).Splits := by
  let f := algebraMap ℚ (FieldAt e)
  rw [←family_map f e i]
  apply (SplittingField.splits (fieldPoly e)).of_dvd
  · apply Polynomial.map_ne_zero
    exact prod_ne_zero_iff.mpr (fun j _ => family_ne ℚ e j)
  · exact Polynomial.map_dvd f (dvd_prod_of_mem (family ℚ e) (mem_univ i))

theorem layer_of_splits {K : Type*} [Field K] [CharZero K] (e : ℕ)
    (sp : ∀ i, (family K e i).Splits) : Nonempty (Layer K e) := by
  have pos : 0 < modulus e := by positivity
  have split : (cyclotomic (modulus e) K).Splits := sp 0
  obtain ⟨z,hz⟩ := split.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by
    rw [natDegree_cyclotomic]; exact (Nat.totient_pos.mpr pos).ne'))
  have prim : IsPrimitiveRoot z (modulus e) := isRoot_cyclotomic_iff.mp hz
  have low := prim.pow pos (pow_succ 5 e)
  let s := radicalFive (z^(5^e))
  have lift (b : Bool) : ∃ x : K, x^modulus e=torusValue s b := by
    obtain ⟨add,mul⟩ := torus_pair (radicalFive_sq low) b
    let u := torusValue s b
    let v := torusValue (-s) b
    have fact : toricPoly K e b=(X^modulus e-C u)*(X^modulus e-C v) := by
      unfold toricPoly
      rw [←add,show (1:K[X])=C (1:K) by simp,←mul,map_mul,map_add]
      dsimp only [u,v,s]
      ring
    have splits : (toricPoly K e b).Splits := by
      cases b
      · exact sp 1
      · exact sp 2
    have nz : toricPoly K e b≠0 := by
      cases b
      · exact family_ne K e 1
      · exact family_ne K e 2
    obtain ⟨x,hx⟩ := (splits.of_dvd nz ⟨_,fact⟩).exists_eval_eq_zero (degree_ne_of_natDegree_ne (by
      rw [natDegree_X_pow_sub_C]; exact pos.ne'))
    exact ⟨x,by simpa only [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] using hx⟩
  choose a ha using lift
  exact ⟨⟨z,prim,a,ha⟩⟩

/-- Every prescribed pair of rotations of the depth-e radicals is realized
over the maximal abelian subextension in this explicit finite normal field. -/
theorem all_levels_full_image (e : ℕ) :
    ∃ L : Layer (FieldAt e) e,
      ∀ x y : Residue e, ∃ g : commutator (Aut (FieldAt e)),
        g.val (L.lift false)=L.lift false*L.phase x ∧
        g.val (L.lift true)=L.lift true*L.phase y := by
  let : NumberField (FieldAt e) := ⟨⟩
  let : IsGalois ℚ (FieldAt e) :=
    { to_isSeparable := inferInstance, to_normal := SplittingField.instNormal _ }
  let L := Classical.choice (layer_of_splits e (field_splits e))
  have sp (b : Bool) : (model (FieldAt e) 5 b).Splits := by
    cases b
    · exact field_splits e 3
    · exact field_splits e 4
  refine ⟨L,fun x y => ?_⟩
  obtain ⟨g,hg⟩ := L.derived_translations_surjective sp (Multiplicative.ofAdd (x,y))
  have eq := congrArg Multiplicative.toAdd hg
  change (L.shift (L.fromDerived g) false,L.shift (L.fromDerived g) true)=(x,y) at eq
  exact ⟨g,(L.shift_spec (L.fromDerived g) false).trans (by rw [(Prod.mk.inj eq).1]),
    (L.shift_spec (L.fromDerived g) true).trans (by rw [(Prod.mk.inj eq).2])⟩

#print axioms field_splits
#print axioms all_levels_full_image
end
end Arxiv.«2211.10788».FifthTower
