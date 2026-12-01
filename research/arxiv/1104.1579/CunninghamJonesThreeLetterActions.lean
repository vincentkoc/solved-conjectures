import CunninghamJonesCubicRotationIsolation

/-! Transport the sign and rotation criterion to arbitrary labelled three-element root sets. -/
namespace CunninghamChain.JonesCubicShifts
noncomputable section
variable {ι G : Type*} [Fintype ι] [Group G] {α : ι → Type*}

theorem from_three_letter_actions (f : G →* ((i : ι) → Equiv.Perm (α i)))
    (e : ∀ i, α i ≃ Fin 3) (inj : Function.Injective f)
    (power : 2^Fintype.card ι ∣ Nat.card G) (exc : ∀ i,∃ v : G,(f v i)^2≠1) :
    Function.Bijective f ∧ Nat.card G=6^Fintype.card ι := by
  classical
  let E : ((i : ι) → Equiv.Perm (α i)) ≃* (ι → S3) := MulEquiv.piCongrRight (fun i => (e i).permCongrHom)
  let h := E.toMonoidHom.comp f
  have lifted (i : ι) : ∃ v : G,(h v i)^2≠1 := by
    obtain ⟨v,hv⟩ := exc i
    refine ⟨v,fun eq => hv ((e i).permCongrHom.injective ?_)⟩
    change ((e i).permCongrHom (f v i))^2=1 at eq
    simpa only [map_one,map_pow] using eq
  have both := full_cubic_action h (E.injective.comp inj) power lifted
  have order := Nat.card_congr (Equiv.ofBijective h both)
  have six : Nat.card S3=6 := by rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin];decide
  refine ⟨⟨inj,fun y => ?_⟩,by simpa only [Nat.card_pi,six,Finset.prod_const,Finset.card_univ] using order⟩
  obtain ⟨v,hv⟩ := both.2 (E y)
  exact ⟨v,E.injective hv⟩

theorem moved_by_square {H D K : Type*} [Group H] [Group D] [Group K] [Finite H]
    (lift : D →* H) (onto : Function.Surjective lift)
    (act : H →* K) (faith : Function.Injective act) (three : 3 ∣ Nat.card H) :
    ∃ g : D,(act (lift g))^2≠1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 3 three
  obtain ⟨g,rfl⟩ := onto x
  refine ⟨g,fun eq => ?_⟩
  have inner : (lift g)^2=1 := faith (by simpa only [map_pow,map_one] using eq)
  have dv := orderOf_dvd_of_pow_eq_one inner
  rw [hx] at dv
  exact (by decide : ¬ 3 ∣ 2) dv

#print axioms from_three_letter_actions
#print axioms moved_by_square
end
end CunninghamChain.JonesCubicShifts
