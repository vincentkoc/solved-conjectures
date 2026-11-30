import Green12PuncturedStarFibres

/-! # Ternary closure, cosets and two-coordinate difference profiles -/

namespace Green12TernaryClosureProfiles

open Finset Green12CommonProfileMass Green12PuncturedStarFibres

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G)

def Closed : Prop := ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x-y+z ∈ A

omit [Fintype G] [DecidableEq G] in
theorem coset_iff (hn : A.Nonempty) : Closed A ↔
    ∃ u : G, ∃ H : AddSubgroup G, ∀ x, x ∈ A ↔ x-u ∈ H := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := hn
    let H : AddSubgroup G := {
      carrier := {d | u+d ∈ A}
      zero_mem' := by simpa using hu
      add_mem' := by
        intro a b ha hb
        change u+a ∈ A at ha
        change u+b ∈ A at hb
        change u+(a+b) ∈ A
        convert h (u+a) ha u hu (u+b) hb using 1
        abel
      neg_mem' := by
        intro a ha
        change u+a ∈ A at ha
        change u+-a ∈ A
        convert h u hu (u+a) ha u hu using 1
        abel }
    refine ⟨u,H,fun x => ?_⟩
    change x ∈ A ↔ u+(x-u) ∈ A
    rw [add_comm,sub_add_cancel]
  · rintro ⟨u,H,h⟩ x hx y hy z hz
    apply (h _).mpr
    have hs := H.add_mem (H.sub_mem ((h x).mp hx) ((h y).mp hy)) ((h z).mp hz)
    convert hs using 1
    abel

omit [Fintype G] in
theorem small_profile (hn : A.Nonempty) (cl : Closed A) : (realized A).card ≤ A.card^2 := by
  obtain ⟨u,hu⟩ := hn
  let f (p : G × G) := (p.1-u,p.2-u)
  have sub : realized A ⊆ (A ×ˢ A).image f := by
    intro w hw
    obtain ⟨t,_,rfl⟩ := mem_image.mp hw
    refine mem_image.mpr ⟨((t 1:G)-(t 0:G)+u,(t 2:G)-(t 0:G)+u),mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact cl _ (t 1).property _ (t 0).property _ hu
    · exact cl _ (t 2).property _ (t 0).property _ hu
    · simp [f,profile]
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ (A ×ˢ A).card := card_image_le
    _ = _ := by simp [sq]

omit [Fintype G] in
theorem partial_shift (hn : ¬Closed A) : ∃ d : G, 0 < (common A d).card ∧ (common A d).card < A.card := by
  classical
  unfold Closed at hn
  push Not at hn
  obtain ⟨x,hx,y,hy,z,hz,hbad⟩ := hn
  let d := z-y
  have ry : y ∈ common A d := mem_filter.mpr ⟨hy,by simpa [d,add_comm] using hz⟩
  have rx : x ∉ common A d := by
    intro hh
    have eq : x+d=x-y+z := by dsimp [d]; abel
    exact hbad (eq ▸ (mem_filter.mp hh).2)
  exact ⟨d,card_pos.mpr ⟨_,ry⟩,card_lt_card (ssubset_of_subset_of_ne (filter_subset ..)
    (fun hh => rx (by rw [hh]; exact hx)))⟩

end Green12TernaryClosureProfiles

#print axioms Green12TernaryClosureProfiles.Closed
#print axioms Green12TernaryClosureProfiles.coset_iff
#print axioms Green12TernaryClosureProfiles.small_profile
#print axioms Green12TernaryClosureProfiles.partial_shift
