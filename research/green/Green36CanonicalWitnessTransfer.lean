import Green36DoubleProductInvolution

/-! # Equivalence of the full existential statements and a fixed-witness distinction -/

open Finset Filter Green36 Green36DoubleProductInvolution
open scoped Classical Pointwise

namespace Green36CanonicalWitnessTransfer

def greenClaim : Prop :=
  ∀ ε > (0 : ℝ), ∃ᶠ n in atTop,
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
      (n : ℝ)^(2-ε) ≤ Nat.card H ∧ Nat.card H ≤ (n : ℝ)^(2+ε) ∧
      (∀ i, (n : ℝ)^(2-ε) ≤ (A i).card*(B i).card) ∧ Green36Property A B

def cksuClaim : Prop :=
  ∀ ε > (0 : ℝ), ∃ᶠ n in atTop,
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
      (n : ℝ)^(2-ε) ≤ Nat.card H ∧ Nat.card H ≤ (n : ℝ)^(2+ε) ∧
      (∀ i, (n : ℝ)^(2-ε) ≤ (A i).card*(B i).card) ∧ SimultaneousDoubleProduct A B

theorem canonical_iff : greenClaim ↔ cksuClaim := by
  constructor
  · intro h ε hp
    apply (h ε hp).mono
    intro n w
    obtain ⟨H,group,fin,A,B,lower,upper,products,avoid⟩ := w
    exact ⟨H,group,fin,A,(fun i => -B i),lower,upper,by simpa using products,(transfer A B).mp avoid⟩
  · intro h ε hp
    apply (h ε hp).mono
    intro n w
    obtain ⟨H,group,fin,A,B,lower,upper,products,avoid⟩ := w
    exact ⟨H,group,fin,A,(fun i => -B i),lower,upper,by simpa using products,(reverse_transfer A B).mp avoid⟩

theorem singletons (H : Type*) [AddCommGroup H] :
    Green36Property (fun i : H => ({i} : Finset H)) (fun i => {-i}) := by
  constructor
  · intro i
    simp
  · intro i j k ne
    apply disjoint_left.mpr
    intro t first second
    obtain ⟨a,ha,b,hb,e⟩ := mem_add.mp first
    obtain ⟨c,hc,d,hd,f⟩ := mem_add.mp second
    rw [mem_singleton.mp ha,mem_singleton.mp hb,add_neg_cancel] at e
    rw [mem_singleton.mp hc,mem_singleton.mp hd,←e,←sub_eq_add_neg] at f
    exact ne (sub_eq_zero.mp f)

theorem fixed_witness : ∃ A B : ZMod 3 → Finset (ZMod 3),
    Green36Property A B ∧ ¬ SimultaneousDoubleProduct A B := by
  refine ⟨fun i => {i},fun i => {-i},singletons _,?_⟩
  intro h
  have impossible := h.2 0 1 2 (by decide)
  have left : (2 : ZMod 3) ∈ ({0} : Finset (ZMod 3)) + {-1} :=
    mem_add.mpr ⟨0,mem_singleton_self _, -1,mem_singleton_self _,by decide⟩
  have right : (2 : ZMod 3) ∈ ({1} : Finset (ZMod 3)) + {-2} :=
    mem_add.mpr ⟨1,mem_singleton_self _, -2,mem_singleton_self _,by decide⟩
  exact disjoint_left.mp impossible left right

#print axioms canonical_iff
#print axioms singletons
#print axioms fixed_witness

end Green36CanonicalWitnessTransfer
