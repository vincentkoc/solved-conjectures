import Erdos722SublineDistanceDistribution
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-! Every ordered target tuple of at most three points has equally many
extensions to a two-pencil embedding of a fixed source tuple. -/
namespace Erdos722.EmbeddingAgreements
open Finset Matrix OnePoint SublineEmbeddings SublinePencils
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]

theorem move_short_tuple {k : ℕ} (hk : k≤3) (x y : Fin k ↪ OnePoint L) :
    ∃ b : GL (Fin 2) L,∀ i,b • x i=y i := by
  let : MulAction.IsMultiplyPretransitive (GL (Fin 2) L) (OnePoint L) 3 := ⟨fun a c ↦
    ⟨frameChart c*(frameChart a)⁻¹,Function.Embedding.ext fun i ↦ by
      change (frameChart c*(frameChart a)⁻¹) • a i=c i
      rw [←frameChart_apply a i,mul_smul,inv_smul_smul,frameChart_apply]⟩⟩
  have h3 : 3≤Nat.card (OnePoint L) := by
    rw [Nat.card_eq_fintype_card,show Fintype.card (OnePoint L)=Fintype.card L+1 from Fintype.card_option]
    have := Fintype.one_lt_card (α:=L)
    omega
  let : MulAction.IsMultiplyPretransitive (GL (Fin 2) L) (OnePoint L) k :=
    MulAction.isMultiplyPretransitive_of_le hk h3
  obtain ⟨b,h⟩ := MulAction.exists_smul_eq (GL (Fin 2) L) x y
  exact ⟨b,fun i ↦ DFunLike.congr_fun h i⟩

variable (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H] (t s : OnePoint K)

def targetMove (b : GL (Fin 2) L) (v : accepted E G F H t s) : accepted E G F H t s :=
  ⟨changeCharts 1 v.val b,
    maps_changeCharts E F 1 v.val b t (by simpa only [one_smul] using v.prop.1),
    maps_changeCharts G H 1 v.val b s (by simpa only [one_smul] using v.prop.2)⟩

theorem targetMove_at (b : GL (Fin 2) L) (v : accepted E G F H t s) (p : OnePoint K) :
    (targetMove E G F H t s b v).val p=b • v.val p := by
  change b • v.val ((1 : GL (Fin 2) K) • p)=_
  rw [one_smul]

def tupleFiber {k : ℕ} (x : Fin k ↪ OnePoint K) (y : Fin k ↪ OnePoint L) :=
  {v : accepted E G F H t s // x.trans v.val=y}

theorem tuple_fiber_equinumerous {k : ℕ} (hk : k≤3) (x : Fin k ↪ OnePoint K) (y z : Fin k ↪ OnePoint L) :
    Nat.card (tupleFiber E G F H t s x y)=Nat.card (tupleFiber E G F H t s x z) := by
  obtain ⟨b,hb⟩ := move_short_tuple hk y z
  apply Nat.card_congr
  refine {
    toFun v := ⟨targetMove E G F H t s b v.val,Function.Embedding.ext fun i ↦ ?_⟩
    invFun v := ⟨targetMove E G F H t s b⁻¹ v.val,Function.Embedding.ext fun i ↦ ?_⟩
    left_inv v := Subtype.ext (Subtype.ext (Function.Embedding.ext fun p ↦ ?_))
    right_inv v := Subtype.ext (Subtype.ext (Function.Embedding.ext fun p ↦ ?_)) }
  · change (targetMove E G F H t s b v.val).val (x i)=z i
    rw [targetMove_at,←hb i]
    exact congrArg (b • ·) (DFunLike.congr_fun v.prop i)
  · change (targetMove E G F H t s b⁻¹ v.val).val (x i)=y i
    rw [targetMove_at,inv_smul_eq_iff,hb]
    exact DFunLike.congr_fun v.prop i
  · change (targetMove E G F H t s b⁻¹ (targetMove E G F H t s b v.val)).val p=v.val.val p
    rw [targetMove_at,targetMove_at,inv_smul_smul]
  · change (targetMove E G F H t s b (targetMove E G F H t s b⁻¹ v.val)).val p=v.val.val p
    rw [targetMove_at,targetMove_at,smul_inv_smul]

#print axioms move_short_tuple
#print axioms targetMove
#print axioms targetMove_at
#print axioms tupleFiber
#print axioms tuple_fiber_equinumerous
end Erdos722.EmbeddingAgreements
