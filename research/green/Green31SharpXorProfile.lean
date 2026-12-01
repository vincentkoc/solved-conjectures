import Green31EqualityGeometry

/-! # All equality cases of the coordinate-bias bound -/

open Green31XorOrientations Green31XorBiasProfile Green31ProfileEquality
open Green31EqualityGeometry

namespace Green31SharpXorProfile

variable {n : ℕ}

theorem exchange {a b c d : 𝔽₂ n} (h : a+b=c+d) : a+c=b+d ∧ a+d=b+c := by
  have bits : ∀ a b c d : ZMod 2, a+b=c+d → a+c=b+d ∧ a+d=b+c := by decide
  exact ⟨funext (fun i => (bits _ _ _ _ (congrFun h i)).1),
    funext (fun i => (bits _ _ _ _ (congrFun h i)).2)⟩

theorem saturation_of_card {S : Finset (𝔽₂ n)} {k : ℕ} (he : Equidistant S k)
    (hS : Green31.IsBinarySidon (S : Set (𝔽₂ n)))
    (hcard : (xors S).card * 2^k ≤ S.card*(S.card-1)) :
    ∀ u ∈ xors S, Function.Surjective (orientation S u) := by
  have hwt {u} (hu : u ∈ xors S) : (support u).card = k := by
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨ha,hb,hne⟩ := Finset.mem_offDiag.1 hab
    exact he _ ha _ hb hne
  have hcap (u) (hu : u ∈ xors S) : (fibre S u).card ≤ 2^k :=
    hwt hu ▸ capacity hS u
  have hsum : ∑ u ∈ xors S, (fibre S u).card = ∑ _u ∈ xors S, 2^k :=
    le_antisymm (Finset.sum_le_sum hcap) (by simpa [fibre_mass] using hcard)
  intro u hu
  apply (saturated hS u).1
  rw [hwt hu]
  exact (Finset.sum_eq_sum_iff_of_le hcap).1 hsum u hu

theorem xors_plane_subset {a b c d : 𝔽₂ n} (h : a+b=c+d) :
    xors {a,b,c,d} ⊆ {a+b,a+c,a+d} := by
  have h' := exchange h
  rintro _ hu
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.1 hp
  change x ≠ y at hne
  change x ∈ ({a,b,c,d} : Finset _) at hx
  change y ∈ ({a,b,c,d} : Finset _) at hy
  change x+y ∈ ({a+b,a+c,a+d} : Finset _)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy ⊢
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
    grind [add_comm]

theorem sharp_iff {S : Finset (𝔽₂ n)} (hS : Green31.IsBinarySidon (S : Set (𝔽₂ n)))
    (hs : 2 ≤ S.card) :
    let m := S.card*(S.card-1)
    (m:ℝ)*Real.exp (-(Real.log 2)*(totalDistance S:ℝ)/m) = (xors S).card ↔ EdgeOrPlane S := by
  refine (equality_data hS hs).trans ⟨fun ⟨he,hc⟩ => edge_or_plane hs he hc,?_⟩
  intro h
  have finish {k : ℕ} (he : Equidistant S k) (hb : (xors S).card*2^k ≤ S.card*(S.card-1)) :=
    And.intro (fun a ha b hb' hab c hc d hd hcd => (he a ha b hb' hab).trans (he c hc d hd hcd).symm)
      (saturation_of_card he hS hb)
  rcases h with ⟨a,b,hab,rfl,he⟩ | ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl,hpar,he⟩
  · apply finish he
    have hsub : xors {a,b} ⊆ {a+b} := by
      rintro _ hu
      obtain ⟨⟨x,y⟩,hp,rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.1 hp
      change x≠y at hne
      change x ∈ ({a,b} : Finset _) at hx
      change y ∈ ({a,b} : Finset _) at hy
      change x+y ∈ ({a+b} : Finset _)
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy ⊢
      grind [add_comm]
    have hbound := Finset.card_le_card hsub
    simp [hab] at hbound ⊢
    omega
  · apply finish he
    have hbound := Finset.card_le_card (xors_plane_subset hpar)
    have hthree : ({a+b,a+c,a+d} : Finset _).card ≤ 3 := by
      calc
        _ ≤ ({a+c,a+d} : Finset _).card+1 := Finset.card_insert_le ..
        _ ≤ (({a+d} : Finset _).card+1)+1 := Nat.add_le_add_right (Finset.card_insert_le ..) _
        _ = _ := by simp
    have hfour : ({a,b,c,d} : Finset _).card = 4 := by simp [hab,hac,had,hbc,hbd,hcd]
    rw [hfour]
    omega

#print axioms sharp_iff
end Green31SharpXorProfile
