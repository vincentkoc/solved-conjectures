import Green50QuadraticGraphs

/-! # Either a polar map is onto or a nonzero scalar component has small rank -/

open scoped Pointwise

open Finset Green50QuadraticGraphs
open scoped Classical
namespace Green53CommonShiftSpace

local notation "F" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module F U] [Fintype U]
  [AddCommGroup V] [Module F V] [Fintype V]

theorem polar_rank_alternative (B : U →ₗ[F] U →ₗ[F] V) :
    (∃ a, Function.Surjective (B a)) ∨
      ∃ l : Module.Dual F V, l ≠ 0 ∧
        Module.finrank F (component B l).range < Module.finrank F V := by
  classical
  by_contra! bad
  letI : Fintype (Module.Dual F V) := Fintype.ofInjective (fun l : Module.Dual F V => (l : V → F)) DFunLike.coe_injective
  let L := univ.filter (fun l : Module.Dual F V => l ≠ 0)
  let R (l : Module.Dual F V) := ((component B l).ker : Set U).toFinset
  have all : L.biUnion R = univ := by
    apply eq_univ_of_forall
    intro a
    have nt : (B a).range ≠ ⊤ := fun h => bad.1 a (LinearMap.range_eq_top.mp h)
    have ann : (B a).range.dualAnnihilator ≠ ⊥ :=
      fun h => nt (Submodule.dualAnnihilator_eq_bot_iff.mp h)
    obtain ⟨l,hl,ne⟩ := (Submodule.ne_bot_iff _).mp ann
    refine mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,ne⟩,Set.mem_toFinset.mpr ?_⟩
    apply LinearMap.ext
    intro x
    exact ((B a).range.mem_dualAnnihilator l).mp hl _ ⟨x,rfl⟩
  have hR (l : Module.Dual F V) (hl : l ∈ L) :
      (R l).card * Nat.card V ≤ Nat.card U := by
    have hdim := (component B l).finrank_range_add_finrank_ker
    have hr := bad.2 l (mem_filter.mp hl).2
    have hc : (R l).card = Nat.card (component B l).ker := by
      simp [R,Nat.card_eq_fintype_card]
    rw [hc,Module.natCard_eq_pow_finrank (K := F) (V := (component B l).ker),
      Module.natCard_eq_pow_finrank (K := F) (V := V),
      Module.natCard_eq_pow_finrank (K := F) (V := U),Nat.card_zmod,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have dual : Nat.card (Module.Dual F V) = Nat.card V := by
    rw [Module.natCard_eq_pow_finrank (K := F),Subspace.dual_finrank_eq,
      ← Module.natCard_eq_pow_finrank]
  have fewer : L.card < Nat.card V := by
    rw [← dual,Nat.card_eq_fintype_card,← card_univ]
    apply card_lt_card
    exact lt_of_le_of_ne (subset_univ _) (fun h => by
      have hz : (0 : Module.Dual F V) ∈ L := h ▸ mem_univ _
      simp [L] at hz)
  have cover := card_biUnion_le (s := L) (t := R)
  rw [all,card_univ,← Nat.card_eq_fintype_card] at cover
  have impossible : Nat.card U * Nat.card V < Nat.card V * Nat.card U := calc
    _ ≤ (∑ l ∈ L,(R l).card) * Nat.card V := Nat.mul_le_mul_right _ cover
    _ = ∑ l ∈ L,(R l).card * Nat.card V := by rw [sum_mul]
    _ ≤ ∑ _l ∈ L,Nat.card U := sum_le_sum hR
    _ = L.card * Nat.card U := by simp
    _ < _ := Nat.mul_lt_mul_of_pos_right fewer Nat.card_pos
  simpa [Nat.mul_comm] using impossible

end Green53CommonShiftSpace

#print axioms Green53CommonShiftSpace.polar_rank_alternative
