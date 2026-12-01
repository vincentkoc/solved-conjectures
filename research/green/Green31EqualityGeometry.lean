import Green31OrientationFlip

/-! # Rigidity of equality in the nonzero XOR profile -/

open Green31ProfileEquality Green31EquidistantParallelogram Green31XorOrientations
open Green31XorBiasProfile Green31OrientationFlip Green31UnrestrictedDoubling

namespace Green31EqualityGeometry

variable {n : ℕ}

def Equidistant (S : Finset (𝔽₂ n)) (k : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x≠y → hd x y = k

def EdgeOrPlane (S : Finset (𝔽₂ n)) : Prop :=
  (∃ a b, a≠b ∧ S={a,b} ∧ Equidistant S 1) ∨
  (∃ a b c d, a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
    S={a,b,c,d} ∧ a+b=c+d ∧ Equidistant S 2)

theorem hd_self (x : 𝔽₂ n) : hd x x = 0 := by simp [hd_sum,bitDist]

theorem triangle_even (a b c : 𝔽₂ n) : 2 ∣ hd a b+hd a c+hd b c := by
  let q (i : Fin n) : ℕ := if a i=b i ∧ b i=c i then 0 else 1
  have hb : ∀ a b c : ZMod 2, bitDist a b+bitDist a c+bitDist b c =
      2*(if a=b ∧ b=c then 0 else 1) := by decide
  have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => hb (a i) (b i) (c i))
  exact ⟨∑ i, q i,by
    simpa only [Finset.sum_add_distrib,← Finset.mul_sum,← hd_sum,q] using h⟩

theorem edge_or_plane {S : Finset (𝔽₂ n)} (hs : 2 ≤ S.card)
    (he : ∀ a ∈ S, ∀ b ∈ S, a≠b → ∀ c ∈ S, ∀ d ∈ S, c≠d → hd a b=hd c d)
    (hsat : ∀ u ∈ xors S, Function.Surjective (orientation S u)) : EdgeOrPlane S := by
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.1 hs
  obtain ⟨i,hi⟩ := Function.ne_iff.1 hab
  have hu : a+b ∈ xors S :=
    Finset.mem_image.2 ⟨(a,b),Finset.mem_offDiag.2 ⟨ha,hb,hab⟩,rfl⟩
  obtain ⟨c,hc,d,hd',hcd,hpar,hac,hbal,_⟩ := choose_flip hi (hsat _ hu)
  have hdist : Equidistant S (hd a b) := fun x hx y hy hne => he x hx y hy hne a ha b hb hab
  have h₁ := hdist a ha c hc hac
  by_cases had : a=d
  · have h₀ : hd a d=0 := had ▸ hd_self d
    have hk : hd a b=1 := by omega
    left
    refine ⟨a,b,hab,?_,hk ▸ hdist⟩
    refine Finset.Subset.antisymm ?_ (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
    intro z hz
    by_contra! hnot
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hnot
    obtain ⟨hza,hzb⟩ := hnot
    have h₂ := hdist a ha z hz (Ne.symm hza)
    have h₃ := hdist b hb z hz (Ne.symm hzb)
    have := triangle_even a b z
    omega
  · have h₂ := hdist a ha d hd' had
    have hk : hd a b = 2 := by omega
    have hbc : b≠c := by
      rintro rfl
      rw [add_comm a b] at hpar
      exact had (add_left_cancel hpar)
    have hbd : b≠d := by
      rintro rfl
      exact hac (add_right_cancel hpar)
    rw [hk] at hdist
    right
    refine ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,?_,hpar,hdist⟩
    refine Finset.Subset.antisymm ?_ (Finset.insert_subset ha (Finset.insert_subset hb
      (Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hd'))))
    intro z hz
    by_contra! hnot
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hnot
    obtain ⟨hza,hzb,hzc,hzd⟩ := hnot
    have bad := equidistant_fifth_dvd_four hpar hk (hdist _ ha _ hc hac)
      (hdist _ ha _ hd' had) (hdist _ hb _ hc hbc) (hdist _ hb _ hd' hbd)
      (hdist _ hc _ hd' hcd) (hdist _ ha _ hz (Ne.symm hza))
      (hdist _ hb _ hz (Ne.symm hzb)) (hdist _ hc _ hz (Ne.symm hzc))
      (hdist _ hd' _ hz (Ne.symm hzd))
    omega

#print axioms edge_or_plane
end Green31EqualityGeometry
