import HosoyaReaderMotions
import Erdos478UniformQuotientLaw

/-! The proportion of source translations coprime to the prescribed rank divisor. -/
namespace Arxiv.«2211.10788».OddIndexReaders
open Finset Erdos478 Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

theorem source_unit_iff {m n : ℕ} [NeZero m] [NeZero n] (hm : m∣n) (x : ZMod n) :
    (∀ q : ↥m.primeFactors, ZMod.castHom ((Nat.dvd_of_mem_primeFactors q.property).trans hm)
      (ZMod q.val) x≠0) ↔ IsUnit (ZMod.castHom hm (ZMod m) x) := by
  have reduce {q : ℕ} (d : q∣n) : ZMod.castHom d (ZMod q) x=(x.val:ZMod q) := by
    exact (congrArg (ZMod.castHom d (ZMod q)) (ZMod.natCast_zmod_val x).symm).trans (map_natCast _ _)
  rw [reduce hm,ZMod.isUnit_iff_coprime,Nat.coprime_comm]
  constructor
  · intro test
    apply Nat.coprime_of_dvd
    intro q prime div
    let i : ↥m.primeFactors := ⟨q,Nat.mem_primeFactors.mpr ⟨prime,div,NeZero.ne m⟩⟩
    have hit := test i
    rw [reduce] at hit
    exact fun h => hit ((ZMod.natCast_eq_zero_iff x.val q).mpr h)
  · intro cop i hit
    rw [reduce,ZMod.natCast_eq_zero_iff] at hit
    exact (Nat.prime_of_mem_primeFactors i.property).not_dvd_one
      (cop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors i.property) hit)

private def unitPoints (m : ℕ) : {x : ZMod m // IsUnit x} ≃ (ZMod m)ˣ where
  toFun x := x.property.unit
  invFun u := ⟨u,u.isUnit⟩
  left_inv x := Subtype.ext x.property.unit_spec
  right_inv u := Units.ext u.isUnit.unit_spec

def unitWeight {m : ℕ} (x : ZMod m) : ℝ := if IsUnit x then 1 else 0

theorem uniform_equiv {U V : Type*} [Fintype U] [Fintype V] (e : U ≃ V) (w : V → ℝ) :
    uniform U (fun x => w (e x))=uniform V w := by
  change (∑ x,w (e x))/(Fintype.card U:ℝ)=(∑ x,w x)/(Fintype.card V:ℝ)
  rw [e.sum_comp w,Fintype.card_congr e]

private theorem unit_mean_self (m : ℕ) [NeZero m] : uniform (ZMod m) unitWeight=m.totient/(m:ℝ) := by
  classical
  change (∑ x : ZMod m,unitWeight x)/(Fintype.card (ZMod m):ℝ)=_
  have count : (univ.filter fun x : ZMod m => IsUnit x).card=m.totient :=
    calc _ = Fintype.card {x : ZMod m // IsUnit x} := (Fintype.card_subtype _).symm
         _ = Fintype.card (ZMod m)ˣ := Fintype.card_congr (unitPoints m)
         _ = m.totient := ZMod.card_units_eq_totient _
  have row : (∑ x : ZMod m,unitWeight x)=(m.totient:ℝ) :=
    calc _ = ∑ x : ZMod m, if IsUnit x then (1:ℝ) else 0 := by
               apply sum_congr rfl
               intro x _
               by_cases h : IsUnit x <;> simp [unitWeight,h]
         _ = _ := (sum_boole (R:=ℝ) (fun x : ZMod m => IsUnit x) univ).trans (Nat.cast_inj.mpr count)
  rw [row,ZMod.card]

theorem unit_mean {m n : ℕ} [NeZero m] [NeZero n] (hm : m∣n) :
    uniform (ZMod n) (fun x => unitWeight (ZMod.castHom hm (ZMod m) x))=m.totient/(m:ℝ) := by
  let f := (ZMod.castHom hm (ZMod m)).toAddMonoidHom
  let F := AddMonoidHom.toMultiplicative f
  let w := fun x : ZMod n => unitWeight (ZMod.castHom hm (ZMod m) x)
  let e : Multiplicative (ZMod n) ≃ ZMod n := Multiplicative.toAdd
  let j : Multiplicative (ZMod m) ≃ ZMod m := Multiplicative.toAdd
  have onto : Function.Surjective F := ZMod.castHom_surjective hm
  have push := LowGapAction.quotient_mean F onto (fun x => unitWeight (j x))
  have start := uniform_equiv e w
  have finish := uniform_equiv j unitWeight
  exact start.symm.trans (push.trans (finish.trans (unit_mean_self m)))

#print axioms source_unit_iff
#print axioms unit_mean
end
end Arxiv.«2211.10788».OddIndexReaders
