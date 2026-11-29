import Green33RecoveryPhysical

/-! Independent choices on occupied quotient layers and on individual points. -/
open Finset Green33LayerSlides Green33KernelLaw
open scoped BigOperators Pointwise
namespace Green33LiftRecovery
variable {n m : ℕ+}

def restrictLayers (π : ZMod n →+ ZMod m) (T : Finset (ZMod n))
    (f : T.image π → π.ker) (a : T) := f ⟨π a.val,mem_image_of_mem _ a.property⟩

theorem restrict_injective (π : ZMod n →+ ZMod m) (T : Finset (ZMod n)) : Function.Injective (restrictLayers π T) := by
  intro f g eq
  funext y
  obtain ⟨a,ha,eq'⟩ := mem_image.mp y.property
  have i : (⟨π a,mem_image_of_mem π ha⟩ : T.image π)=y := Subtype.ext eq'
  rw [←i]
  exact congrFun eq ⟨a,ha⟩

def occupiedPhases (π : ZMod n →+ ZMod m) (T : Finset (ZMod n)) (h : ℕ) :=
  univ.filter fun f : T.image π → π.ker => restrictLayers π T f∈phases π T h

theorem occupied_le_points (π : ZMod n →+ ZMod m) (T : Finset (ZMod n)) (h : ℕ) :
    (occupiedPhases π T h).card ≤ (phases π T h).card := by
  rw [←card_image_of_injective _ (restrict_injective π T)]
  apply card_le_card
  rintro _ hx
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hf).2

theorem projected_deficit (π : ZMod n →+ ZMod m) (T : Finset (ZMod n)) :
    T.card-(T.image π).card ≤ (active π T)ᶜ.card := by
  have sub : (active π T).image (π ∘ baseMap T) ⊆ T.image π := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem _ a.property
  have le := card_le_card sub
  rw [card_image_of_injOn (active_inj _ _)] at le
  have h := card_add_card_compl (active π T)
  rw [Fintype.card_coe] at h
  omega

noncomputable def layerProbability (π : ZMod n →+ ZMod m) (T : Finset (ZMod n)) (h : ℕ) : ℝ :=
  ((univ.filter fun g : ZMod m → π.ker => (displaced π T g+displaced π T g)ᶜ.card≤h).card : ℝ)/
    (Fintype.card π.ker : ℝ)^m.val

private theorem all_shift_sums (π : ZMod n →+ ZMod m) (T : Finset (ZMod n)) (g : ZMod m → π.ker) :
    allSums (shifted π (baseMap T) (restrictLayers π T fun c => g c.val)) =
      displaced π T g+displaced π T g := by
  have eq : univ.image (shifted π (baseMap T) (restrictLayers π T fun c => g c.val)) = displaced π T g := by
    ext y
    simp [shifted,restrictLayers,displaced,baseMap]
  rw [allSums,eq]

/-- Unoccupied quotient coordinates cancel from the uniform probability. -/
theorem layer_probability_eq (π : ZMod n →+ ZMod m) (T : Finset (ZMod n)) (h : ℕ) :
    layerProbability π T h = ((occupiedPhases π T h).card:ℝ)/(Fintype.card π.ker : ℝ)^(T.image π).card := by
  classical
  let S := T.image π
  let A := occupiedPhases π T h
  let F := univ.filter fun g : ZMod m → π.ker => (displaced π T g+displaced π T g)ᶜ.card≤h
  let e := Equiv.piEquivPiSubtypeProd (fun c => c∈S) (fun _ => π.ker)
  have eq : F.image e = A ×ˢ univ := by
    ext v
    have pre : v∈F.image e ↔ e.symm v∈F := by
      constructor
      · intro hv; obtain ⟨a,ha,rfl⟩ := mem_image.mp hv; simpa using ha
      · intro hv; exact mem_image.mpr ⟨e.symm v,hv,e.apply_symm_apply v⟩
    rw [pre]
    simp only [F,mem_filter,mem_product,mem_univ,and_true,true_and]
    have iff' (g : ZMod m → π.ker) : (displaced π T g+displaced π T g)ᶜ.card ≤ h ↔ (e g).1∈A := by
      simp only [A,occupiedPhases,phases,mem_filter,mem_univ,true_and]
      change _ ↔ (allSums (shifted π (baseMap T) (restrictLayers π T fun c => g c.val)))ᶜ.card ≤ h
      rw [all_shift_sums]
    simpa only [Equiv.apply_symm_apply] using iff' (e.symm v)
  have counts := congrArg Finset.card eq
  simp only [card_image_of_injective _ e.injective,card_product,card_univ,Fintype.card_fun,Fintype.card_subtype_compl,
    Fintype.card_coe,ZMod.card] at counts
  have sc : S.card ≤ m.val := by simpa only [ZMod.card] using card_le_univ S
  have split : (Fintype.card π.ker : ℝ)^m.val =
      (Fintype.card π.ker : ℝ)^(m.val-S.card)*(Fintype.card π.ker : ℝ)^S.card := by
    rw [←pow_add,Nat.sub_add_cancel sc]
  change (F.card:ℝ)/_=(A.card:ℝ)/_
  rw [counts,Nat.cast_mul,Nat.cast_pow,split]
  field_simp
  rfl
#print axioms layer_probability_eq
#print axioms projected_deficit
end Green33LiftRecovery
