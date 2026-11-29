import HosoyaFifthTowerObservable

/-! Count the first-failure translations and their cyclotomic index. -/
namespace Arxiv.«2211.10788».FifthTower
open Polynomial Finset Erdos478 Erdos478.FrobeniusCounts DicksonModels PrimaryObstructions
open scoped Classical
noncomputable section

def residual (e : ℕ) (a : Residue e) : Prop := a≠0 ∧ 5^e∣a.val

def pairWeight (e : ℕ) (q : Vector e) : ℝ := if q.toAdd.1=0 ∧ residual e q.toAdd.2 then 1 else 0

private theorem residual_card (e : ℕ) : (univ.filter (residual e)).card=4 := by
  let s := 5^e
  have sp : 0<s := by positivity
  have bound (i : Fin 4) : (i.val+1)*s < modulus e := by
    rw [show modulus e=5*s from by dsimp only [modulus,s]; rw [pow_succ,mul_comm]]
    exact Nat.mul_lt_mul_of_pos_right (by omega) sp
  let f (i : Fin 4) : Residue e := ((i.val+1)*s : ℕ)
  have val (i : Fin 4) : (f i).val=(i.val+1)*s := ZMod.val_natCast_of_lt (bound i)
  have mask (i : Fin 4) : residual e (f i) := by
    refine ⟨fun eq => ?_,val i ▸ dvd_mul_left ..⟩
    have zero := (val i).symm.trans (congrArg ZMod.val eq)
    exact (Nat.mul_pos (Nat.succ_pos i.val) sp).ne' (by simpa only [ZMod.val_zero] using zero)
  let F (i : Fin 4) : {a : Residue e // residual e a} := ⟨f i,mask i⟩
  have inj : Function.Injective F := by
    intro i j eq
    have h := congrArg (fun q : {a : Residue e // residual e a} => q.val.val) eq
    change (f i).val=(f j).val at h
    rw [val,val,Nat.mul_left_inj sp.ne'] at h
    exact Fin.ext (by omega)
  have sur : Function.Surjective F := by
    rintro ⟨a,ha⟩
    obtain ⟨k,hk⟩ := ha.2
    change a.val=s*k at hk
    have low : 0<k := by
      by_contra! eq
      have zero : a.val=0 := by rw [hk,show k=0 by omega,mul_zero]
      exact ha.1 ((ZMod.val_eq_zero a).mp zero)
    have hi : k<5 := by
      apply (Nat.mul_lt_mul_left sp).mp
      rw [←hk]
      exact ZMod.val_lt a
    let i : Fin 4 := ⟨k-1,by omega⟩
    refine ⟨i,Subtype.ext (ZMod.val_injective _ ?_)⟩
    change (f i).val=a.val
    rw [val,hk,show i.val+1=k from Nat.sub_add_cancel low,mul_comm]
  have card := Fintype.card_congr (Equiv.ofBijective F ⟨inj,sur⟩)
  simpa only [Fintype.card_fin,Fintype.card_subtype] using card.symm

theorem pair_mean (e : ℕ) : uniform (Vector e) (pairWeight e)=4/(modulus e:ℝ)^2 := by
  classical
  change (∑ q : Vector e,pairWeight e q)/(Fintype.card (Vector e):ℝ)=_
  rw [←Equiv.sum_comp Multiplicative.ofAdd (pairWeight e),Fintype.card_congr (Multiplicative.toAdd : Vector e ≃ Residue e × Residue e)]
  rw [Fintype.sum_prod_type,Fintype.card_prod,ZMod.card,Nat.cast_mul,←sq]
  have each (x : Residue e) : (∑ y : Residue e, pairWeight e (Multiplicative.ofAdd (x,y)))=
      if x=0 then 4 else 0 := by
    by_cases h : x=0
    · simp [pairWeight,h,residual_card]
    · simp [pairWeight,h]
  simp_rw [each]
  simp

def firstMass (e : ℕ) : ℝ := (1/25)*(1/125)^e

theorem mass_value (e : ℕ) :
    (4/(modulus e:ℝ)^2)/((modulus e).totient:ℝ)=firstMass e := by
  rw [Nat.totient_prime_pow_succ Nat.prime_five e]
  simp only [modulus,pow_succ 5 e,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,firstMass]
  norm_num
  rw [div_pow,one_pow,show (125:ℝ)^e=(5^e)^3 from by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num]
  field_simp
  ring

theorem fixed_mean (e : ℕ) :
    uniform (Aut (FieldAt e)) (fun g => weight (fun i => fixed (FieldAt e) (form ℤ e i) g))=firstMass e := by
  let : NumberField (FieldAt e) := ⟨⟩
  let : IsGalois ℚ (FieldAt e) := { to_isSeparable := inferInstance, to_normal := SplittingField.instNormal _ }
  let L := Classical.choice (layer_of_splits e (field_splits e))
  let W := fun g : Aut (FieldAt e) => weight (fun i => fixed (FieldAt e) (form ℤ e i) g)
  have sp (b : Bool) : (model (FieldAt e) 5 b).Splits := by
    cases b
    · exact field_splits e 3
    · exact field_splits e 4
  have inside (g : L.cyclo) : W g.val=pairWeight e (L.translations g) := by
    have hs (b : Bool) := L.fixed_divisor_iff (n:=modulus e) (m:=1) (by positivity) (one_mul _) g b
    have ht := L.fixed_divisor_iff (n:=5^e) (m:=5) (by positivity) (by rw [modulus,pow_succ,mul_comm]) g true
    have z (a : Residue e) : modulus e∣a.val ↔ a=0 := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt (ZMod.val_lt a),ZMod.val_eq_zero]
    have cyclo := (L.fixed_cyclo g.val).mpr g.prop
    change (if 0 < fixed (FieldAt e) (cyclotomic (modulus e) ℤ) g.val ∧ 0 < fixed (FieldAt e) (model ℤ (modulus e) false) g.val ∧
      fixed (FieldAt e) (model ℤ (modulus e) true) g.val=0 ∧ 0 < fixed (FieldAt e) (model ℤ (5^e) true) g.val then _ else _) =
      if L.shift g false=0 ∧ residual e (L.shift g true) then _ else _
    congr 1
    apply propext
    simp only [cyclo,true_and,show fixed (FieldAt e) (model ℤ (modulus e) true) g.val=0 ↔ ¬0<fixed (FieldAt e) (model ℤ (modulus e) true) g.val by omega,hs,ht,z,residual]

  have outside (g : Aut (FieldAt e)) (h : g ∉ L.cyclo) : W g=0 := by
    have no : ¬ 0 < fixed (FieldAt e) (cyclotomic (modulus e) ℤ) g := fun pos => h ((L.fixed_cyclo g).mp pos)
    simp [W,weight,form,no]
  have restrict : (∑ g,W g)=∑ g : L.cyclo,W g.val := by
    calc
      _ = ∑ g ∈ univ.filter (· ∈ L.cyclo), W g := by
        rw [sum_filter]; exact sum_congr rfl fun g _ => by by_cases h : g ∈ L.cyclo <;> simp [h,outside g]
      _ = _ := sum_subtype _ (by simp) _
  have law := (LowGapAction.quotient_mean L.translations (L.translations_surjective sp) (pairWeight e)).trans (pair_mean e)
  change (∑ g : L.cyclo,pairWeight e (L.translations g))/Fintype.card L.cyclo=_ at law
  have size := L.cyclo.index_mul_card
  rw [L.index_cyclo,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at size
  change (∑ g,W g)/Fintype.card (Aut (FieldAt e))=_
  rw [restrict,←size,Nat.cast_mul,mul_comm ((modulus e).totient:ℝ),←div_div]
  simp_rw [inside]
  rw [law,mass_value]

#print axioms pair_mean
#print axioms mass_value
#print axioms fixed_mean
end
end Arxiv.«2211.10788».FifthTower
