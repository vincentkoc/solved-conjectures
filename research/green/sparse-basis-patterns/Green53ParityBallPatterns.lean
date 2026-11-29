import Green53BoundedFramePatterns

/-! # The last colour doubles to the cube under sparse Hamming coverings -/

open scoped Pointwise

namespace Green53SparseFrameReadings
open Finset Green53AlignedBallPatterns
open scoped Classical Pointwise
variable {I J : Type*} [Fintype I] [Fintype J]

theorem sparse_differences (b : I → (J → F) ≃ₗ[F] (J → F)) (B D : ℕ)
    (width : ∀ e, (frameSupport b e).card ≤ B)
    (degree : ∀ j, (incidents (frameSupport b) j).card ≤ D)
    (c : I → J → F) (T : Finset (J → F)) (R : ℕ)
    (room : 2*R+(D*B+1)*signed_bound (Fintype.card I*2) D < Fintype.card J)
    (small : signDen (Fintype.card I*2) D (Fintype.card J)^(D*B+1)*(2*T.card) < 2^Fintype.card J) :
    (outside b c R \ T)+(outside b c R \ T)=univ := by
  classical
  apply eq_univ_of_forall
  intro y
  let p (v : Bool) : J → F := if v then y else 0
  have h := bounded_patterns b B D width degree c p T R (by simpa using room)
  simp only [Fintype.card_prod,Fintype.card_bool] at h
  have non : (univ.filter (fun x : J → F => ∀ v, x+p v ∈ outside b c R \ T)).Nonempty := by
    by_contra empty
    have no (x : J → F) : ¬∀ v, x+p v∈outside b c R \ T := fun ok => empty ⟨x,mem_filter.mpr ⟨mem_univ x,ok⟩⟩
    simp only [no,filter_false,card_empty,zero_add] at h
    exact (not_lt_of_ge h) small
  obtain ⟨x,hx⟩ := non
  have values := (mem_filter.mp hx).2
  have a : x∈outside b c R \ T := by simpa [p] using values false
  have b' : x+y∈outside b c R \ T := by simpa [p] using values true
  exact mem_add.mpr ⟨x,a,x+y,b',by rw [←add_assoc,ZModModule.add_self,zero_add]⟩

theorem last_colour (b : I → (J → F) ≃ₗ[F] (J → F)) (B D : ℕ)
    (width : ∀ e, (frameSupport b e).card ≤ B)
    (degree : ∀ j, (incidents (frameSupport b) j).card ≤ D)
    (c : I → J → F) (T A : Finset (J → F)) (R : ℕ)
    (cover : ∀ x, x∈A ∨ x∈T ∨ ∃ i, hammingDist (b i x) (c i)≤R)
    (room : 2*R+(D*B+1)*signed_bound (Fintype.card I*2) D < Fintype.card J)
    (small : signDen (Fintype.card I*2) D (Fintype.card J)^(D*B+1)*(2*T.card) < 2^Fintype.card J) :
    A+A=univ := by
  classical
  have sub : outside b c R \ T ⊆ A := by
    intro x hx
    rcases cover x with good|erased|⟨i,inside⟩
    · exact good
    · exact ((mem_sdiff.mp hx).2 erased).elim
    · exact (not_lt_of_ge inside ((mem_filter.mp (mem_sdiff.mp hx).1).2 i)).elim
  apply eq_univ_of_forall
  intro x
  have inSum : x∈(outside b c R \ T)+(outside b c R \ T) := by rw [sparse_differences b B D width degree c T R room small]; exact mem_univ x
  obtain ⟨a,ha,b',hb,eq⟩ := mem_add.mp inSum
  exact mem_add.mpr ⟨a,sub ha,b',sub hb,eq⟩
end Green53SparseFrameReadings

#print axioms Green53SparseFrameReadings.sparse_differences
#print axioms Green53SparseFrameReadings.last_colour
