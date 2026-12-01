import CunninghamJonesQuinticGaloisOrders

/-! Restrict a faithful action fixing one point to the four other roots. -/
namespace CunninghamChain.QuinticRunge
noncomputable section

theorem four_letters_of_fixed {G α : Type*} [Group G] [Finite G] [Fintype α]
    (five : Fintype.card α=5) (h : G →* Equiv.Perm α) (inj : Function.Injective h)
    (r : α) (fixed : ∀ g,h g r=r) (three : 3∣Nat.card G) {s : G} (four : 4∣orderOf s) :
    Nonempty (G ≃* Equiv.Perm (Fin 4)) := by
  classical
  let T := {x : α // x≠r}
  have stable (g : G) (x : α) : h g x≠r ↔ x≠r := by
    nth_rw 1 [←fixed g]
    exact not_congr (h g).injective.eq_iff
  let k : G →* Equiv.Perm T := {
    toFun := fun g => (h g).subtypePerm (stable g)
    map_one' := by ext x; change (h 1) _ = _; rw [map_one];rfl
    map_mul' := by intro g j; ext x;change h (g*j) _ = h g (h j _);rw [map_mul];rfl }
  have kinj : Function.Injective k := by
    intro a b eq
    apply inj
    ext x
    by_cases e : x=r
    · rw [e,fixed,fixed]
    · exact congrArg (fun u : Equiv.Perm T => (u ⟨x,e⟩).val) eq
  have card : Fintype.card T=4 := by
    change Fintype.card {x : α // ¬ x=r}=4
    rw [Fintype.card_subtype_compl,five]
    simp
  exact ⟨(MulEquiv.ofBijective k (full_four_action card k kinj three four)).trans
    (Fintype.equivFinOfCardEq card).permCongrHom⟩

#print axioms four_letters_of_fixed
end
end CunninghamChain.QuinticRunge
