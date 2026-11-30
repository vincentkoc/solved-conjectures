import Erdos478PolynomialGridCalibration
import Erdos478PolynomialCoordinateExceptions
import Erdos478ProductCarrierUnits
import Erdos478SmallProductRelations

/-! A carrier with small doubling in either operation forces one of the two bounded relations. -/
namespace Erdos478.PolynomialErasures
open Finset MultiplicativeErasures DoublingErasures
open scoped Pointwise Classical
noncomputable section

private theorem additive_grid_relation {p s B : ℕ} (x : Fin s → ZMod p) (u v : Fin s → Fin (B+1))
    (ne : u≠v) (eq : ∑ i,(u i).val • x i=∑ i,(v i).val • x i) :
    ∃ a : Fin s → ℤ,a≠0 ∧ (∀ i,(a i).natAbs≤B) ∧ relationValue false a x=0 := by
  let a (i : Fin s) : ℤ := (u i).val-(v i).val
  have diff : a≠0 := by
    intro zero
    apply ne
    funext i
    apply Fin.ext
    have h := congrFun zero i
    change ((u i).val:ℤ)-(v i).val=0 at h
    omega
  refine ⟨a,diff,fun i => by dsimp [a];have := (u i).isLt;have := (v i).isLt;omega,?_⟩
  simp only [nsmul_eq_mul] at eq
  simp [relationValue,a,sub_mul,sum_sub_distrib,eq]

theorem short_relation_in_carrier {p s K B : ℕ} [Fact p.Prime] (bp : 0<B) (sp : 0<s)
    (C : Finset (ZMod p)) (small : (C+C).card≤K*C.card ∨ (C*C).card≤K*C.card)
    (fit : (s*B+1)^((2*K)^4+1)*((2*K)^2*C.card)<(B+1)^s) (x : Fin s → ZMod p) (inside : ∀ i,x i∈C) :
    ∃ (a : Fin s → ℤ) (word : Bool),a≠0 ∧ (∀ i,(a i).natAbs≤B) ∧ relationValue word a x=0 := by
  classical
  let j : Fin s := ⟨0,sp⟩
  rcases small with add|mult
  · have dbl := add.trans (Nat.mul_le_mul_right C.card (by omega : K≤2*K))
    have grow := truncated_growth C ⟨x j,inside j⟩ (T:=s*B) dbl
    obtain ⟨u,v,ne,eq⟩ := grid_collision C x inside (grow.trans_lt fit)
    obtain ⟨a,nz,sm,rel⟩ := additive_grid_relation x u v ne eq
    exact ⟨a,false,nz,sm,rel⟩
  · by_cases zero : ∃ i,x i=0
    · obtain ⟨i,zero⟩ := zero
      let a (j : Fin s) : ℤ := if j=i then 1 else 0
      refine ⟨a,false,fun h => by simpa [a] using congrFun h i,?_,?_⟩
      · intro j
        by_cases eq : j=i
        · simpa [a,eq] using (show 1≤B by omega)
        · simp [a,eq]
      · simp [relationValue,a,ite_mul,zero]
    push Not at zero
    obtain ⟨U,uc,dbl,cover⟩ := carrier_units C mult ⟨x j,inside j,zero j⟩
    choose y hy eq using fun i => cover _ (inside i) (zero i)
    let A : Finset (Additive (ZMod p)ˣ) := U
    let z (i : Fin s) := Additive.ofMul (y i)
    have inc (i) : z i∈A := hy i
    have grow := truncated_growth A ⟨z j,inc j⟩ (K:=2*K) (T:=s*B) dbl
    obtain ⟨u,v,ne,same⟩ := grid_collision A z inc (grow.trans_lt
      ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ uc)).trans_lt fit))
    obtain ⟨a,nz,sm,rel⟩ := relation_of_two_words y u v ne (by
      simpa only [toMul_sum,toMul_nsmul,toMul_ofMul,z] using congrArg Additive.toMul same)
    refine ⟨a,true,nz,sm,sub_eq_zero.mpr ?_⟩
    simpa only [WordRelation,Units.coe_prod,Units.val_pow_eq_pow_val,eq] using congrArg (Units.val : (ZMod p)ˣ → ZMod p) rel

#print axioms short_relation_in_carrier
end
end Erdos478.PolynomialErasures
