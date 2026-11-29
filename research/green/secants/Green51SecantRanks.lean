import Green51SecantProjection

/-! # Size and rank at the end of the reduction -/

namespace Green51SecantProjection
open Finset Green53ParityThreshold Green51Nullity
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

theorem closed_size {D : Finset G} (nz : 0 ∉ D)
    (full : ∀ x∈Submodule.span F (D:Set G),x≠0 → x∈D) :
    D.card+1=2^rank D := by
  classical
  let U := Submodule.span F (D:Set G)
  letI : Fintype U := Fintype.ofFinite _
  let e : U ↪ G := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : D=(univ.erase (0:U)).map e := by
    ext x
    constructor
    · intro h
      let u : U := ⟨x,Submodule.subset_span h⟩
      exact mem_map.mpr ⟨u,mem_erase.mpr ⟨fun z => nz ((show x=0 from congrArg Subtype.val z) ▸ h),mem_univ _⟩,rfl⟩
    · rintro h
      obtain ⟨u,hu,rfl⟩ := mem_map.mp h
      exact full _ u.property (fun z => (mem_erase.mp hu).1 (Subtype.ext z))
  have count := card_erase_add_one (s:=(univ:Finset U)) (mem_univ (0:U))
  rw [card_univ,Module.card_eq_pow_finrank (K:=F),ZMod.card] at count
  calc D.card+1 = ((univ.erase (0:U)).map e).card+1 := congrArg (fun S : Finset G => S.card+1) eq
       _ = 2^rank D := by rw [card_map];exact count

theorem power_gap {a b:ℕ} (h:a≤b) : 2^a+b ≤ 2^b+a := by
  induction b,h using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    rw [pow_succ]
    have hp : 0<(2:ℕ)^n := by positivity
    omega
end Green51SecantProjection

#print axioms Green51SecantProjection.closed_size
#print axioms Green51SecantProjection.power_gap
