import Green39IndependentSliceProbability

/-! # Forbidden pairs from maps of the sampled set into its translate centres -/

open Finset Green39SliceExtensions Green39ForbiddenPairExtensions Green39IndependentSliceProbability
open scoped Classical Pointwise

namespace Green39SampledCentreMaps

variable {G : Type*} [Fintype G] [AddCommGroup G] {c : ℕ}

noncomputable def images (F : Fin c → G ≃ G) (A : Finset G) :=
  univ.biUnion fun i => A.map (F i).toEmbedding

noncomputable def loops (F : Fin c → G ≃ G) (x : G) : Finset G :=
  univ.filter fun a => ∃ i, a+F i a=x

noncomputable def neighbours (F : Fin c → G ≃ G) (x a : G) : Finset G :=
  univ.image (fun i => x-F i a) ∪ univ.image (fun i => (F i).symm (x-a))

omit [Fintype G] in
private theorem neighbours_iff {F : Fin c → G ≃ G} {x a b : G} :
    b ∈ neighbours F x a ↔ ∃ i, b+F i a=x ∨ a+F i b=x := by
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ⟨i,Or.inl (sub_add_cancel ..)⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ⟨i,Or.inr (by simp)⟩
  · rintro ⟨i,h|h⟩
    · exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,(eq_sub_iff_add_eq.mpr h).symm⟩)
    · apply mem_union_right
      apply mem_image.mpr
      refine ⟨i,mem_univ _,?_⟩
      apply (F i).injective
      rw [Equiv.apply_symm_apply,←h]
      abel

omit [Fintype G] in
theorem symmetric (F : Fin c → G ≃ G) (x a b : G) :
    b ∈ neighbours F x a ↔ a ∈ neighbours F x b := by
  simp only [neighbours_iff,or_comm]

omit [Fintype G] in
theorem degree (F : Fin c → G ≃ G) (x a : G) : (neighbours F x a).card ≤ 2*c := by
  unfold neighbours
  apply (card_union_le ..).trans
  rw [two_mul]
  apply Nat.add_le_add <;> exact card_image_le.trans_eq (by simp)

omit [Fintype G] in
private theorem hit_iff {F : Fin c → G ≃ G} {x : G} {A : Finset G} :
    x ∈ A+images F A ↔ ∃ a∈A, ∃ b∈A, ∃ i, a+F i b=x := by
  constructor
  · intro hit
    obtain ⟨a,ha,v,hv,eq⟩ := mem_add.mp hit
    obtain ⟨i,_,mem⟩ := mem_biUnion.mp hv
    obtain ⟨b,hb,rfl⟩ := mem_map.mp mem
    exact ⟨a,ha,b,hb,i,eq⟩
  · rintro ⟨a,ha,b,hb,i,eq⟩
    exact mem_add.mpr ⟨a,ha,F i b,mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr ⟨b,hb,rfl⟩⟩,eq⟩

theorem misses_iff (F : Fin c → G ≃ G) (x : G) (A : Finset G) :
    x ∉ A+images F A ↔ safe (loops F x) (neighbours F x) A := by
  rw [hit_iff]
  constructor
  · intro h
    refine ⟨disjoint_left.mpr ?_,?_⟩
    · intro a ha hl
      obtain ⟨i,eq⟩ := (mem_filter.mp hl).2
      exact h ⟨a,ha,a,ha,i,eq⟩
    · intro a ha b hb _ e
      obtain ⟨i,eq|eq⟩ := neighbours_iff.mp e
      · exact h ⟨b,hb,a,ha,i,eq⟩
      · exact h ⟨a,ha,b,hb,i,eq⟩
  · rintro ⟨hl,hn⟩ ⟨a,ha,b,hb,i,eq⟩
    by_cases ab : a=b
    · subst b
      exact disjoint_left.mp hl ha (mem_filter.mpr ⟨mem_univ _,⟨i,eq⟩⟩)
    · exact hn a ha b hb ab (neighbours_iff.mpr ⟨i,Or.inr eq⟩)

theorem finite_miss (F : Fin c → G ≃ G) (x : G) (k : ℕ)
    (room : k+(loops F x).card+k*(2*c)<Fintype.card G) :
    Real.exp (-(k*(loops F x).card+(k:ℝ)*(k-1)*c) /
      (Fintype.card G - k - (loops F x).card - k*(2*c) : ℝ)) ≤
        chance (fun A => x ∉ A+images F A) k := by
  have eq : (fun A => x ∉ A+images F A) = safe (loops F x) (neighbours F x) :=
    funext fun A => propext (misses_iff F x A)
  rw [eq]
  convert probability_lower _ _ _ k (symmetric F x) (degree F x) room using 1
  push_cast
  ring_nf

#print axioms misses_iff
#print axioms finite_miss

end Green39SampledCentreMaps
