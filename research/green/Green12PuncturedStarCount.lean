import Green12PuncturedStarFibres

/-! # A disjoint contribution from tuples with four coincident columns -/

namespace Green12PuncturedStarCount

open Finset Green12RootedStarEmbedding Green12PuncturedStarFibres Green12CommonProfileMass

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G)

def place (w : G × ((_d : G) × (Fin 5 → G))) : (Fin 5 → G) × (Fin 5 → G) :=
  (fun i => w.2.2 i-w.1,Fin.cases (w.1+w.2.1) (fun _ => w.1))

omit [Fintype G] [DecidableEq G] in
theorem place_injective : Function.Injective (place (G:=G)) := by
  rintro ⟨u,⟨d,v⟩⟩ ⟨u',⟨d',v'⟩⟩ eq
  have hu : u=u' := congrArg (fun z : (Fin 5 → G) × (Fin 5 → G) => z.2 1) eq
  subst u'
  have hd : d=d' := add_left_cancel (congrArg (fun z : (Fin 5 → G) × (Fin 5 → G) => z.2 0) eq)
  subst d'
  have hv : v=v' := funext fun i => sub_left_inj.mp (congrArg
    (fun z : (Fin 5 → G) × (Fin 5 → G) => z.1 i) eq)
  subst v'
  rfl

theorem counts : Fintype.card G * (∑ d : G, (outside A d).card) + (rooted A).card ≤ (tuples A).card := by
  classical
  let S := (univ : Finset G) ×ˢ ((univ : Finset G).sigma fun d => outside A d)
  let U := tuples A \ rooted A
  have maps : Set.MapsTo (place (G:=G)) S U := by
    rintro ⟨u,⟨d,v⟩⟩ hw
    have hv := mem_sdiff.mp (mem_sigma.mp (mem_product.mp hw).2).2
    have hi := mem_candidate A hv.1
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · intro i j hij
      induction j using Fin.cases with
      | zero =>
        change v i-u+(u+d) ∈ A
        rw [← add_assoc,sub_add_cancel]
        exact (hi i).2 hij
      | succ j =>
        change v i-u+u ∈ A
        simpa using (hi i).1
    · intro hr
      apply hv.2
      refine Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨(hi i).1,?_⟩
      have ha := (mem_filter.mp hr).2 i
      change v i-u+(u+d) ∈ A at ha
      simpa only [← add_assoc,sub_add_cancel] using ha
  have le := card_le_card_of_injOn _ maps (place_injective (G:=G)).injOn
  have size : Fintype.card G*(∑ d : G, (outside A d).card) ≤ (tuples A \ rooted A).card := by
    simpa [S,card_sigma] using le
  rw [← card_sdiff_add_card_eq_card (show rooted A ⊆ tuples A from filter_subset ..)]
  exact Nat.add_le_add_right size _

def defect := ∑ d : G, ((common A d).card^3*A.card^2-(common A d).card^5)

/-- The profile estimate with the explicit non-star remainder. -/
theorem profile :
    Fintype.card G*A.card^17 + Fintype.card G*defect A*(realized A).card^4 ≤
      (tuples A).card*(realized A).card^4 := by
  have h := counts A
  simp only [outside_card] at h
  change Fintype.card G*defect A+(rooted A).card ≤ _ at h
  calc
    _ ≤ (rooted A).card*(realized A).card^4+Fintype.card G*defect A*(realized A).card^4 :=
      Nat.add_le_add_right (profile_lower A) _
    _ = (Fintype.card G*defect A+(rooted A).card)*(realized A).card^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

end Green12PuncturedStarCount

#print axioms Green12PuncturedStarCount.place
#print axioms Green12PuncturedStarCount.place_injective
#print axioms Green12PuncturedStarCount.counts
#print axioms Green12PuncturedStarCount.defect
#print axioms Green12PuncturedStarCount.profile
