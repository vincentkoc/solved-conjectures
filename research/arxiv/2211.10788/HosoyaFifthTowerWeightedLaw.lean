import HosoyaTowerRelativeCyclotomy
import HosoyaFifthTowerGroupMean

/-! The conditional first-failure law at every fifth-power degree. -/
namespace Arxiv.«2211.10788».FifthTowerJoint
open Polynomial Finset FifthTower Erdos478 Erdos478.FrobeniusCounts DicksonModels
noncomputable section
open scoped Classical
variable {e : ℕ} {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] (L : Layer K e)

def lawAt (e : ℕ) (g : Aut K) : ℝ := weight (fun i => fixed K (form ℤ e i) g)

/-- Conditional on the level-five cyclotomic subgroup, the first-failure mass
decays by 125 at each depth even with a weight invariant under dth powers for d coprime to five. -/
theorem weighted_layer (sp : ∀ b, (model K 5 b).Splits)
    (W : Aut K → ℝ) {d : ℕ} (coprime : Nat.Coprime 5 d) (inv : ∀ h g : Aut K, W (h^d*g)=W g) :
    25*(125:ℝ)^e*(∑ g,W g*lawAt e g)=4*(∑ g : L.first.cyclo,W g.val) := by
  have inside (g : L.cyclo) : lawAt e g.val=pairWeight e (L.translations g) := by
    have hs (b : Bool) := L.fixed_divisor_iff (n:=modulus e) (m:=1) (by positivity) (one_mul _) g b
    have ht := L.fixed_divisor_iff (n:=5^e) (m:=5) (by positivity) (by rw [modulus,pow_succ,mul_comm]) g true
    have z (a : Residue e) : modulus e∣a.val ↔ a=0 := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt (ZMod.val_lt a),ZMod.val_eq_zero]
    have cyclo := (L.fixed_cyclo g.val).mpr g.prop
    change (if 0 < fixed K (cyclotomic (modulus e) ℤ) g.val ∧ 0 < fixed K (model ℤ (modulus e) false) g.val ∧
      fixed K (model ℤ (modulus e) true) g.val=0 ∧ 0 < fixed K (model ℤ (5^e) true) g.val then _ else _) =
      if L.shift g false=0 ∧ FifthTower.residual e (L.shift g true) then _ else _
    congr 1
    apply propext
    simp only [cyclo,true_and,show fixed K (model ℤ (modulus e) true) g.val=0 ↔ ¬0<fixed K (model ℤ (modulus e) true) g.val by omega,hs,ht,z,FifthTower.residual]

  have outside (g : Aut K) (h : g ∉ L.cyclo) : lawAt e g=0 := by
    have no : ¬ 0 < fixed K (cyclotomic (modulus e) ℤ) g := fun pos => h ((L.fixed_cyclo g).mp pos)
    simp [lawAt,weight,form,no]

  have restrict : (∑ g,W g*lawAt e g)=∑ g : L.cyclo,W g.val*pairWeight e (L.translations g) := by
    calc
      _ = ∑ g ∈ univ.filter (·∈L.cyclo), W g*lawAt e g := by
        rw [sum_filter]
        apply sum_congr rfl
        intro g _
        by_cases h : g∈L.cyclo <;> simp [h,outside g]
      _ = ∑ g : L.cyclo,W g.val*lawAt e g.val := sum_subtype _ (by simp) _
      _ = _ := sum_congr rfl (fun g _ => by rw [inside])
  have size : Fintype.card (Vector e)=(modulus e)^2 := by
    rw [Fintype.card_congr (Multiplicative.toAdd : Vector e ≃ Residue e × Residue e),
      Fintype.card_prod,ZMod.card,pow_two]
  have cop : (Nat.card (Vector e)).Coprime d := by
    rw [Nat.card_eq_fintype_card,size]
    exact (coprime.pow_left _).pow_left _
  have trans := weighted_power_quotient L.translations (L.translations_surjective sp)
    (fun g => W g.val) (pairWeight e) cop (fun h g => inv h.val g.val)
  have mass := pair_mean e
  change (∑ q,pairWeight e q)/(Fintype.card (Vector e):ℝ)=_ at mass
  rw [size,Nat.cast_pow] at mass trans
  have pos : 0<(modulus e:ℝ)^2 := by dsimp only [modulus]; positivity
  have qsum : (∑ q,pairWeight e q)=4 := by
    apply (div_left_inj' pos.ne').mp
    exact mass
  have cyclo := relative_cyclo_sum L W coprime inv
  rw [qsum] at trans
  rw [restrict]
  have level : 25*(125:ℝ)^e=(modulus e:ℝ)^2*5^e := by
    simp only [modulus,pow_succ 5 e,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [show (125:ℝ)^e=(5^e)^3 from by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num]
    ring
  rw [level,←cyclo]
  nlinarith only [congrArg (fun x : ℝ => x*5^e) trans]

#print axioms weighted_layer
end
end Arxiv.«2211.10788».FifthTowerJoint
