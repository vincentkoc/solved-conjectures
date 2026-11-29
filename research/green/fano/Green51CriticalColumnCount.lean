import Green51MinimalColourObstructions
import Green51HalfColumnLayers
import Green51DirectionNullity
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Size and parity of a minimal obstruction -/

namespace Green51CriticalColours
open Finset Green53ParityThreshold Green51DirectionColumns Green51SmallColumns
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]
theorem critical_size {E : Finset G} (crit : Critical E) :
    2*E.card ≤ 2^(E.card - Green51Nullity.rank E) := by
  classical
  by_cases emp : E.Nonempty
  · let v (i:E) := (i:G)
    let K := Module.Dual F (matrix v).ker
    let : Finite K := Finite.of_injective (fun l : K => (l : (matrix v).ker → F)) DFunLike.coe_injective
    let : Fintype K := Fintype.ofFinite _
    obtain ⟨z,hz⟩ := emp
    have hb := bound (col v) (⟨z,hz⟩:E) (no_short crit)
    have dim := Green51Nullity.dimension E
    have t : Module.finrank F (matrix v).ker = E.card-Green51Nullity.rank E := by dsimp [v]; omega
    have cardK : Fintype.card K = 2^(E.card-Green51Nullity.rank E) := by
      calc
        Fintype.card K = (Fintype.card F)^Module.finrank F K := Module.card_eq_pow_finrank
        _ = _ := by rw [show Module.finrank F K = _ from Subspace.dual_finrank_eq,t]; rfl
    change 2*Fintype.card E ≤ Fintype.card K at hb
    simpa only [Fintype.card_coe,cardK] using hb
  · simp [not_nonempty_iff_eq_empty.mp emp]

theorem full_columns_colourable {E : Finset G} (crit : Critical E) (four : 4 ∣ E.card)
    (eq : 2*E.card = 2^(E.card-Green51Nullity.rank E)) : False := by
  classical
  let v (i:E) := (i:G)
  let K := Module.Dual F (matrix v).ker
  let : Finite K := Finite.of_injective (fun l : K => (l : (matrix v).ker → F)) DFunLike.coe_injective
  let : Fintype K := Fintype.ofFinite _
  have dim := Green51Nullity.dimension E
  have t : Module.finrank F (matrix v).ker=E.card-Green51Nullity.rank E := by dsimp [v]; omega
  have cardK : Fintype.card K = 2^(E.card-Green51Nullity.rank E) := by
    calc
      Fintype.card K = (Fintype.card F)^Module.finrank F K := Module.card_eq_pow_finrank
      _ = _ := by rw [show Module.finrank F K = _ from Subspace.dual_finrank_eq,t]; rfl
  have ce : 2*Fintype.card E = Fintype.card K := by rw [Fintype.card_coe,cardK,eq]
  obtain ⟨inj,tri⟩ := geometry (col v) (no_short crit)
  suffices ∃ l : G →ₗ[F] F, ∀ i:E, l (v i)=1 by
    obtain ⟨l,all⟩ := this
    exact crit.1 ⟨l.prod 0,fun x hx h => by
      have z := congrArg Prod.fst h
      change l x=0 at z
      exact one_ne_zero ((all ⟨x,hx⟩).symm.trans z)⟩
  apply (Green51DirectionRelations.extend_iff v (fun _ => (1:F))).2
  intro S rel
  suffices Even S.card by
    obtain ⟨k,hk⟩ := this
    simp [sum_const,hk,ZModModule.add_self]
  by_cases empty : S=∅
  · simp [empty]
  by_cases full : S=univ
  · obtain ⟨a,ha⟩ := four
    rw [full,card_univ,Fintype.card_coe]
    exact ⟨2*a,by omega⟩
  obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S,full⟩ |> card_lt_card)
  let x : E → F := fun i => if i∈S then 1 else 0
  have ker : x ∈ (matrix v).ker := by
    change (∑ i : E, (if i∈S then (1:F) else 0) • v i)=0
    simp only [ite_smul,one_smul,zero_smul,←sum_filter]
    have q : (univ : Finset E).filter (fun i => i∈S)=S := by ext i; simp
    rwa [q]
  let f : K →+ F := {toFun := fun l => l ⟨x,ker⟩, map_zero' := rfl, map_add' := by intros; rfl}
  have val (i:E) : f (col v i)=if i∈S then 1 else 0 := rfl
  have half := equal_layers (col v) inj tri ce f z w (by simp [val,hz]) (by simp [val,hw])
  have seteq : (univ : Finset E).filter (fun i => f (col v i)=1) = S := by ext; simp [val]
  rw [seteq,Fintype.card_coe] at half
  obtain ⟨a,ha⟩ := four
  exact ⟨a,by omega⟩
theorem bounded_obstruction {D : Finset G} (bad : ¬Colourable D) :
    ∃ E ⊆ D, Critical E ∧ 2*E.card ≤ 2^(D.card-Green51Nullity.rank D) := by
  obtain ⟨E,sub,crit⟩ := critical_subset bad
  have m := Green51Nullity.restrict sub
  have leE := finrank_span_finset_le_card (R:=F) E
  change Green51Nullity.rank E ≤ E.card at leE
  exact ⟨E,sub,crit,(critical_size crit).trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
end Green51CriticalColours

#print axioms Green51CriticalColours.critical_size
#print axioms Green51CriticalColours.full_columns_colourable
#print axioms Green51CriticalColours.bounded_obstruction
