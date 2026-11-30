import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic

/-! Refining to a multiple of a residue modulus preserves the fraction
of reduced classes in any specified subset. -/

namespace Erdos478.PrimeLengthSieve
open Finset
open scoped Classical
noncomputable section

def pulledClasses {G H : Type*} [Fintype G] (f : G → H) (s : Finset H) : Finset G :=
  univ.filter (fun a : G => f a∈s)

theorem surjective_class_count {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (f : G →* H) (surj : Function.Surjective f) (s : Finset H) :
    (pulledClasses f s).card*Fintype.card H=s.card*Fintype.card G := by
  classical
  unfold pulledClasses
  have fibre (h : H) : (univ.filter (fun a : G => f a=h)).card=Fintype.card f.ker := by
    have e := MonoidHom.fiberEquivKerOfSurjective surj h
    change {a : G // f a=h} ≃ f.ker at e
    simpa only [Fintype.card_subtype] using Fintype.card_congr e
  have total (b : Finset H) :
      (univ.filter (fun a : G => f a∈b)).card=b.card*Fintype.card f.ker := by
    rw [←sum_card_fiberwise_eq_card_filter univ b f]
    simp [fibre]
  have all : Fintype.card G=Fintype.card H*Fintype.card f.ker := by simpa using total (univ : Finset H)
  rw [total,all]
  ring

def liftedClasses {m n : ℕ} [NeZero m] [NeZero n] (h : m∣n) (s : Finset (ZMod m)ˣ) :
    Finset (ZMod n)ˣ := pulledClasses (ZMod.unitsMap h) s

theorem lifted_classes_ratio {m n : ℕ} [NeZero m] [NeZero n] (h : m∣n)
    (s : Finset (ZMod m)ˣ) : (liftedClasses h s).card*m.totient=s.card*n.totient := by
  simpa only [liftedClasses, ZMod.card_units_eq_totient] using
    surjective_class_count (ZMod.unitsMap h) (ZMod.unitsMap_surjective h) s

#print axioms pulledClasses
#print axioms surjective_class_count
#print axioms liftedClasses
#print axioms lifted_classes_ratio
end
end Erdos478.PrimeLengthSieve
