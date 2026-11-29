import Green33MultiplicityGraphLift

/-! # Finite repair cost for signed multiple bases -/

namespace Green33PowerPatch

open Finset Green33MultiplicityGraphLift

variable {H V W U : Type*} [AddCommGroup H] [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
  [DecidableEq H] [DecidableEq V] [DecidableEq W] [DecidableEq U]

/-- The `g` prescribed representations are ordered and may include the diagonal. -/
def Basis (d : Bool) (g : ℕ) (S : Finset H) : Prop :=
  ∀ h, g ≤ (pairs d S S h).card

/-- Transport preserves the individual signed representation fibres. -/
theorem card_pairs_map (d : Bool) (e : H ≃+ V) (P Q : Finset H) (h : H) :
    (pairs d (P.map e.toEquiv.toEmbedding) (Q.map e.toEquiv.toEmbedding) (e h)).card =
      (pairs d P Q h).card := by
  symm
  apply card_equiv (e.toEquiv.prodCongr e.toEquiv)
  rintro ⟨a,b⟩
  change (a,b) ∈ pairs d P Q h ↔ (e a,e b) ∈ pairs d _ _ (e h)
  simp only [mem_pairs]
  have hs : e (sign d b) = sign d (e b) := map_sign d e.toAddMonoidHom b
  constructor
  · rintro ⟨ha,hb,he⟩
    refine ⟨mem_map.mpr ⟨a,ha,rfl⟩,mem_map.mpr ⟨b,hb,rfl⟩,?_⟩
    simpa only [map_add,hs] using congrArg e he
  · rintro ⟨ha,hb,he⟩
    obtain ⟨a',ha',he'⟩ := mem_map.mp ha
    obtain ⟨b',hb',hf'⟩ := mem_map.mp hb
    exact ⟨(e.injective he') ▸ ha',(e.injective hf') ▸ hb', e.injective (by
      simpa only [map_add,hs] using he)⟩

lemma transport_basis (d : Bool) {g : ℕ} {S : Finset H} (h : Basis d g S) (e : H ≃+ V) :
    Basis d g (S.map e.toEquiv.toEmbedding) := by
  intro v
  obtain ⟨x,rfl⟩ := e.surjective v
  rw [card_pairs_map]
  exact h x

/-- A rectangle with `g` vertical lines gives `g` ordered representations of
every target using one horizontal line and this set of vertical lines. -/
theorem rectangle (d : Bool) [Fintype U] [Fintype W] (g : ℕ) (hg : g ≤ Fintype.card U) :
    ∃ P Q : Finset (U × W), P.card = Fintype.card U ∧ Q.card = g * Fintype.card W ∧
      ∀ w, g ≤ (pairs d P Q w).card := by
  obtain ⟨D,_,hD⟩ := exists_subset_card_eq (s := (univ : Finset U)) (by simpa using hg)
  refine ⟨univ ×ˢ {0}, D ×ˢ univ, by simp, by simp [hD], ?_⟩
  rintro ⟨x,y⟩
  rw [← hD]
  refine card_le_card_of_injOn (fun c => ((x-sign d c,0),(c,sign d y))) ?_ ?_
  · intro c hc
    apply mem_pairs.mpr
    refine ⟨by simp,by simpa using hc,?_⟩
    simp only [sign_prod,sign_twice]
    exact Prod.ext (sub_add_cancel _ _) (zero_add _)
  · intro a _ b _ he
    exact congrArg (fun z => z.2.1) he

/-- Attach one graph per seed label, one common patch, and one second patch per
exceptional output. The patch size is charged only once per output. -/
theorem repaired_graphs [Fintype V] (d : Bool) {g : ℕ} (S E : Finset H) (f : H → V →+ V)
    (hs : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Function.Surjective (f a - f b))
    (hd : ∀ a ∈ S, a + sign d a ∈ E) (hS : Basis d g S) (P Q : Finset (V × V))
    (hPQ : ∀ w, g ≤ (pairs d P Q w).card) :
    ∃ B : Finset (H × V × V), Basis d g B ∧
      B.card ≤ S.card * Fintype.card V + P.card + E.card * Q.card := by
  let C := graphs S f
  let D := ({0} : Finset H) ×ˢ P
  let F := (E.image (sign d)) ×ˢ Q
  let B := C ∪ D ∪ F
  have hC : C ⊆ B := (subset_union_left).trans subset_union_left
  have hD : D ⊆ B := (subset_union_right).trans subset_union_left
  have hF : F ⊆ B := subset_union_right
  refine ⟨B,?_,?_⟩
  · rintro ⟨h,x,y⟩
    by_cases hh : h ∈ E
    · exact (hPQ _).trans (patch_le d (fun u hu => hD (by simpa [D] using hu))
        (fun v hv => hF (mem_product.mpr ⟨mem_image_of_mem _ hh,hv⟩)) (x,y))
    · have heq : ((pairs d S S h).filter fun p => p.1 ≠ p.2) = pairs d S S h := by
        apply filter_eq_self.mpr
        rintro ⟨a,b⟩ hab he
        change a = b at he
        subst b
        obtain ⟨ha,_,rfl⟩ := mem_pairs.mp hab
        exact hh (hd a ha)
      have h := offdiagonal_le d hs hC h x y
      rw [heq] at h
      exact (hS _).trans h
  · calc
      B.card ≤ (C ∪ D).card + F.card := card_union_le _ _
      _ ≤ C.card + D.card + F.card := Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ _ := by
        simp only [C,D,F,card_graphs,card_product,card_singleton,one_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ card_image_le) _

#print axioms Green33PowerPatch.Basis
#print axioms Green33PowerPatch.card_pairs_map
#print axioms Green33PowerPatch.transport_basis
#print axioms Green33PowerPatch.rectangle
#print axioms Green33PowerPatch.repaired_graphs

end Green33PowerPatch
