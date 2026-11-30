import Green51OddShellRealizations

/-! # Smallest complements meeting every affine hyperplane -/

open scoped Pointwise

open Finset Module Submodule Green53ParityThreshold Green51TopLayers Green50Sharp
open scoped Classical Pointwise
namespace Green51ShellCompletions

theorem small_complement {n : ℕ} (D : Finset (𝔽₂ n)) (small : D.card ≤ n) :
    ∃ S : AffineSubspace F (𝔽₂ n),(S : Set (𝔽₂ n)) ⊆ (Dᶜ : Finset (𝔽₂ n)) ∧
      n ≤ finrank F S.direction + 1 := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
  · exact ⟨⊤,by simp,by rw [AffineSubspace.direction_top,finrank_top];simp [𝔽₂,𝔽]⟩
  let B := (D.erase v).image fun x => x - v
  let W := span F (B : Set (𝔽₂ n))
  have bound : finrank F W < n := by
    have rk : finrank F W ≤ B.card := by simpa [W] using (finrank_span_le_card (R := F) (B : Set (𝔽₂ n)))
    have bc : B.card ≤ (D.erase v).card := card_image_le
    have er := card_erase_of_mem hv
    have pos := card_pos.mpr (show D.Nonempty from ⟨v,hv⟩)
    omega
  have witness : ∃ y : 𝔽₂ n,y ∉ W := by
    by_contra! full
    have eq : W = ⊤ := eq_top_iff.mpr (fun y _ => full y)
    rw [eq,finrank_top] at bound
    simpa [𝔽₂,𝔽] using bound
  obtain ⟨y,hy⟩ := witness
  obtain ⟨f,nz,ann⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
  have vanish {x : 𝔽₂ n} (hx : x ∈ D) : f (x - v) = 0 := by
    have mem : x - v ∈ W := by
      by_cases h : x = v
      · simpa [h] using W.zero_mem
      · exact subset_span (mem_image_of_mem _ (mem_erase.mpr ⟨h,hx⟩) : x - v ∈ B)
    have m : f (x - v) ∈ W.map f := ⟨_,mem,rfl⟩
    rwa [ann] at m
  refine ⟨AffineSubspace.mk' (v+y) f.ker,?_,?_⟩
  · intro x hx
    apply mem_compl.mpr
    intro hd
    have m : f (x - (v+y)) = 0 := LinearMap.mem_ker.mp (AffineSubspace.mem_mk'.mp hx)
    have eq : x - (v+y) = (x-v)-y := by abel
    rw [eq,map_sub,vanish hd,zero_sub,neg_eq_zero] at m
    exact nz m
  · rw [AffineSubspace.direction_mk']
    have a := f.finrank_range_add_finrank_ker
    have b := Submodule.finrank_le f.range
    simp [𝔽₂,𝔽] at a b
    omega

theorem shell_count (n : ℕ) (hn : 2 ≤ n) :
    (ball n (n - 2))ᶜ.card = n + 1 := by
  classical
  let T := (univ : Finset (Fin n)).image (fun i => off {i})
  have same : (ball n (n - 2))ᶜ = insert (off ∅) T := by
    ext x
    have m : x ∈ (ball n (n - 2))ᶜ ↔ (zeros x).card ≤ 1 := by
      simp only [mem_compl,ball,mem_filter,mem_univ,true_and,supp_eq_compl,card_compl,Fintype.card_fin]
      omega
    rw [m,mem_insert]
    constructor
    · intro h
      by_cases e : zeros x = ∅
      · left;rw [←off_zeros x,e]
      · have one : (zeros x).card = 1 := by have := card_pos.mpr (nonempty_iff_ne_empty.mpr e);omega
        obtain ⟨i,hi⟩ := card_eq_one.mp one
        right
        exact mem_image.mpr ⟨i,mem_univ _,by rw [←hi,off_zeros]⟩
    · rintro (rfl | mem)
      · simp
      · obtain ⟨i,_,rfl⟩ := mem_image.mp mem
        simp
  have miss : off (∅ : Finset (Fin n)) ∉ T := by
    rintro h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    simpa using congrArg zeros eq
  have distinct : Function.Injective (fun i : Fin n => off {i}) := by
    intro i j h
    simpa using congrArg zeros h
  rw [same,card_insert_of_notMem miss,card_image_of_injective _ distinct,card_univ,Fintype.card_fin]

theorem blocking_minimum (k : ℕ) (hk : 4 ≤ k) :
    IsLeast {d : ℕ | ∃ A : Finset (𝔽₂ (2 * k + 1)),
      2 ^ (2 * k) ≤ A.card + (2 * k).choose k + 3 * k ∧
      maxCosetDim F (𝔽₂ (2 * k + 1)) ↑(A + A) ≤ 2 * k - 1 ∧
      (A + A)ᶜ.card = d} (2 * k + 2) := by
  classical
  constructor
  · obtain ⟨A,eq,dense⟩ := odd_shell k hk
    have pow : 2 * k + 1 - 2 = 2 * k - 1 := by omega
    refine ⟨A,dense,?_,?_⟩
    · rw [eq,Green51TopLayers.ball_dimension];exact min_le_right ..
    · rw [eq,←pow,shell_count _ (by omega)]
  · rintro d ⟨A,_,low,rfl⟩
    by_contra! small
    obtain ⟨S,sub,hi⟩ := small_complement (A+A)ᶜ (by omega)
    have bound : finrank F S.direction ≤ maxCosetDim F (𝔽₂ (2 * k + 1)) ↑(A+A) := by
      apply le_csSup
      · refine ⟨2 * k + 1,?_⟩
        rintro _ ⟨P,_,rfl⟩
        simpa [𝔽₂,𝔽] using Submodule.finrank_le P.direction
      · exact ⟨S,by simpa using sub,rfl⟩
    omega

end Green51ShellCompletions

#print axioms Green51ShellCompletions.small_complement
#print axioms Green51ShellCompletions.shell_count
#print axioms Green51ShellCompletions.blocking_minimum
