import Green51LowRankCubicShears

/-! # The finite number of vertical and degenerate rows in a perturbed graph family -/

open scoped Pointwise

open Finset Green51TwistedGraphs Green51FibreBalance Green51CubicOmissions
open scoped Classical

namespace Green51CompressedCubicRows

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I]

theorem exceptional_rows (u : I → K) (P : I → K → K) (O : K×K → (I → F)) (B : Finset (K×K))
    (hit : ∀ {h t : K},h≠0 → O (h,t)=0 → (∀ i,u i=0 → t*h^3≠P i h) → (h,t*h^3)∈B) :
    (univ.filter (fun p : K×K => O p=0)).card ≤ B.card+(Fintype.card I+1)*Fintype.card K := by
  classical
  let S := univ.filter (fun p : K×K => O p=0)
  let V₀ := univ.image (fun t : K => ((0:K),t))
  let edge (p : K×I) : K×K := (p.1,P p.2 p.1/p.1^3)
  let bad := V₀ ∪ univ.image edge
  have non (h t : K) (avoid : (h,t)∉bad) : h≠0 := by
    rintro rfl
    exact avoid (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
  have clean : (S\bad).card ≤ B.card := by
    apply card_le_card_of_injOn (fun p : K×K => (p.1,p.2*p.1^3))
    · rintro ⟨h,t⟩ inside
      obtain ⟨ins,out⟩ := mem_sdiff.mp inside
      have nh := non h t out
      apply hit nh (mem_filter.mp ins).2
      intro i _ eq
      have ht : t=P i h/h^3 := (eq_div_iff (pow_ne_zero 3 nh)).mpr eq
      exact out (mem_union_right _ (mem_image.mpr ⟨(h,i),mem_univ _,Prod.ext rfl ht.symm⟩))
    · rintro ⟨h,t⟩ inside ⟨v,w⟩ _ eq
      obtain rfl : h=v := congrArg Prod.fst eq
      have nh := non h t (mem_sdiff.mp inside).2
      exact Prod.ext rfl (mul_right_cancel₀ (pow_ne_zero 3 nh) (congrArg Prod.snd eq))
  have bad_card : bad.card ≤ (Fintype.card I+1)*Fintype.card K := by
    calc _ ≤ V₀.card+(univ.image edge).card := card_union_le ..
         _ ≤ (univ : Finset K).card+(univ : Finset (K×I)).card := Nat.add_le_add card_image_le card_image_le
         _ = _ := by simp only [card_univ,Fintype.card_prod];ring
  have cut : S⊆(S\bad) ∪ bad := by
    intro p hp
    by_cases h : p∈bad
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
  exact (card_le_card cut).trans ((card_union_le ..).trans (Nat.add_le_add clean bad_card))

theorem scaled_omissions (r : ℕ) (u a b : I → K) (c : ℕ → I → K) (L : K →ₗ[F] (I → K)) (z : I → K) (odd : Algebra.trace F K 1=1) :
    mass (observed r u a b c L) 0-(Fintype.card I+1:ℝ)/(Fintype.card K:ℝ) ≤
      ((missed (family r u a b c L z)).card:ℝ)/(Fintype.card K:ℝ)^2 := by
  have count := exceptional_rows u (fun i => perturbed r (a i) (b i) (fun j => c j i) L i)
    (observed r u a b c L) (missed (family r u a b c L z)) (fun nh zero avoid => missed_row r u a b c L z nh odd zero avoid)
  have q : 0 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos
  have meq : mass (observed r u a b c L) 0 =
      ((univ.filter (fun p : K×K => observed r u a b c L p=0)).card:ℝ)/(Fintype.card K:ℝ)^2 := by
    unfold mass
    rw [Fintype.card_prod,Nat.cast_mul,←pow_two]
    apply congrArg (fun n : ℕ => (n:ℝ)/(Fintype.card K:ℝ)^2)
    apply congrArg Finset.card
    ext p
    simp only [mem_filter]
  rw [meq]
  have cr : ((univ.filter (fun p : K×K => observed r u a b c L p=0)).card:ℝ) ≤
      ((missed (family r u a b c L z)).card:ℝ)+((Fintype.card I:ℝ)+1)*(Fintype.card K:ℝ) := by exact_mod_cast count
  rw [sub_le_iff_le_add]
  calc _ ≤ (((missed (family r u a b c L z)).card:ℝ)+((Fintype.card I:ℝ)+1)*(Fintype.card K:ℝ))/(Fintype.card K:ℝ)^2 := by gcongr
       _ = _ := by field_simp [q.ne'] <;> ring


end Green51CompressedCubicRows

#print axioms Green51CompressedCubicRows.exceptional_rows
#print axioms Green51CompressedCubicRows.scaled_omissions
