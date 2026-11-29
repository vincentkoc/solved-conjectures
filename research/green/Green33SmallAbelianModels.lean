import Green33DefectOneCoprimeProduct
import Green33SquareOrderPrimeQuotients

/-! Models of the abelian groups supporting the two smallest positive
dimensions at the Lee bound and one below. -/
namespace Green33SmallCayley
open Green33SquareOrder Green33FiniteDefectOne
variable {G : Type} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
theorem prime_model (p : ℕ) [Fact p.Prime] (order : Nat.card G=p) : Nonempty (G ≃+ ZMod p) := by
  have cyclic : IsAddCyclic G := isAddCyclic_of_prime_card order
  exact ⟨(zmodAddCyclicAddEquiv cyclic).symm.trans (ZMod.ringEquivCongr order).toAddEquiv⟩

theorem four_models (order : Nat.card G=4) :
    Nonempty (G ≃+ ZMod 4) ∨ Nonempty (G ≃+ (ZMod 2 × ZMod 2)) := by
  classical
  by_cases cyclic : IsAddCyclic G
  · exact Or.inl ⟨(zmodAddCyclicAddEquiv cyclic).symm.trans (ZMod.ringEquivCongr order).toAddEquiv⟩
  have exponent := (not_isAddCyclic_iff_exponent_eq_prime (α:=G) Nat.prime_two order).mp cyclic
  let _ : IsAddKleinFour G := ⟨order,exponent⟩
  exact Or.inr IsAddKleinFour.nonempty_addEquiv

theorem twelve_models (order : Fintype.card G=12) :
    Nonempty (G ≃+ ZMod 12) ∨ Nonempty (G ≃+ ((ZMod 2 × ZMod 2) × ZMod 3)) := by
  classical
  obtain ⟨U,cu⟩ := quotient_of_size 4 G (by rw [order];decide)
  obtain ⟨V,cv⟩ := quotient_of_size 3 G (by rw [order];decide)
  let E := G⧸U
  let F := G⧸V
  let _ : Fintype E := Fintype.ofFinite _
  let _ : Fintype F := Fintype.ofFinite _
  have ecard : Fintype.card E=4 := (Nat.card_eq_fintype_card.symm).trans cu
  have fcard : Fintype.card F=3 := (Nat.card_eq_fintype_card.symm).trans cv
  let π : G →+ E := QuotientAddGroup.mk' U
  let ρ : G →+ F := QuotientAddGroup.mk' V
  have onto := coprime_product π ρ (QuotientAddGroup.mk'_surjective U) (QuotientAddGroup.mk'_surjective V)
    (show (Fintype.card E).Coprime (Fintype.card F) by rw [ecard,fcard];decide)
  let e := AddEquiv.ofBijective (π.prod ρ) ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨onto,by rw [Fintype.card_prod,ecard,fcard,order]⟩)
  obtain ⟨g⟩ := prime_model (G:=F) 3 cv
  rcases four_models (G:=E) cu with e4|e4
  · obtain ⟨h⟩ := e4
    exact Or.inl ⟨(e.trans (h.prodCongr g)).trans (ZMod.chineseRemainder (show (4:ℕ).Coprime 3 by decide)).symm.toAddEquiv⟩
  obtain ⟨h⟩ := e4
  exact Or.inr ⟨e.trans (h.prodCongr g)⟩

#print axioms prime_model
#print axioms four_models
#print axioms twelve_models
end Green33SmallCayley
