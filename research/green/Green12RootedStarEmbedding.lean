import Green12RootedTripleMarginals

/-! # A five-star subfamily of Green's ordered Möbius-ladder tuples -/

namespace Green12RootedStarEmbedding

open Finset Green12CommonProfileMass Green12RootedTripleMarginals

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G)

def tuples : Finset ((Fin 5 → G) × (Fin 5 → G)) := univ.filter fun t =>
  ∀ i : Fin 5, ∀ j ∈ ({i,i+1,i+2} : Finset (Fin 5)), t.1 i+t.2 j ∈ A

def rooted := (tuples A).filter fun t => ∀ i : Fin 5, t.1 i+t.2 0 ∈ A

def encode (w : G × ((_v : (Fin 5 → A)) × (Fin 4 → G))) :
    (Fin 5 → G) × (Fin 5 → G) :=
  (fun i => (w.2.1 i:G)-w.1, Fin.cases w.1 (fun j => w.1+w.2.2 j))

omit [Fintype G] [DecidableEq G] in
theorem encode_injective : Function.Injective (encode A) := by
  rintro ⟨u,⟨v,h⟩⟩ ⟨u',⟨v',h'⟩⟩ eq
  have first := congrArg (fun z : (Fin 5 → G) × (Fin 5 → G) => z.2 0) eq
  change u=u' at first
  subst u'
  have vf : v=v' := funext fun i => Subtype.ext (sub_left_inj.mp (congrArg
    (fun z : (Fin 5 → G) × (Fin 5 → G) => z.1 i) eq))
  subst v'
  have hf : h=h' := funext fun j => add_left_cancel (congrArg
    (fun z : (Fin 5 → G) × (Fin 5 → G) => z.2 j.succ) eq)
  subst h'
  rfl

theorem root_lower : Fintype.card G * (∑ v : Fin 5 → A, (choices A v).card) ≤ (rooted A).card := by
  classical
  let S := (univ : Finset G) ×ˢ ((univ : Finset (Fin 5 → A)).sigma fun v => choices A v)
  have maps : Set.MapsTo (encode A) S (rooted A) := by
    rintro ⟨u,⟨v,h⟩⟩ hw
    have data := mem_sigma.mp (mem_product.mp hw).2
    have picks := Fintype.mem_piFinset.mp data.2
    have anchor (i : Fin 5) : (v i:G)-u+u ∈ A := by simp
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,anchor⟩
    intro i j hj
    induction j using Fin.cases with
    | zero => exact anchor i
    | succ j =>
      obtain ⟨t,ht⟩ : ∃ t : Fin 3, row j.succ t=i := by
        simp only [mem_insert,mem_singleton] at hj
        rcases hj with eq|eq|eq
        · exact ⟨0,by simpa [row] using eq⟩
        · refine ⟨1,?_⟩
          change j.succ-1=i
          rw [eq]; simp
        · refine ⟨2,?_⟩
          change j.succ-2=i
          rw [eq]; simp
      have ok := (mem_filter.mp (picks j)).2 t
      change (v (row j.succ t):G)+h j ∈ A at ok
      rw [ht] at ok
      change (v i:G)-u+(u+h j) ∈ A
      rwa [← add_assoc,sub_add_cancel]
  have le := card_le_card_of_injOn _ maps (encode_injective A).injOn
  simpa [S,card_sigma] using le

theorem profile_lower :
    Fintype.card G*A.card^17 ≤ (rooted A).card*(realized A).card^4 := by
  calc
    _ ≤ Fintype.card G*((∑ v : Fin 5 → A, (choices A v).card)*(realized A).card^4) :=
      Nat.mul_le_mul_left _ (completion_bound A)
    _ = _ := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (root_lower A)

end Green12RootedStarEmbedding

#print axioms Green12RootedStarEmbedding.tuples
#print axioms Green12RootedStarEmbedding.rooted
#print axioms Green12RootedStarEmbedding.encode
#print axioms Green12RootedStarEmbedding.encode_injective
#print axioms Green12RootedStarEmbedding.root_lower
#print axioms Green12RootedStarEmbedding.profile_lower
