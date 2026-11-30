import Green51LayerSupportDistances

/-! # When an intersecting layer completes a Hamming ball -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51TopLayers Green50Sharp
open scoped Classical symmDiff Pointwise
namespace Green51ShellCompletions

def root (n k : ℕ) (C : Finset (Finset (Fin n))) : Finset (𝔽₂ n) :=
  univ.filter fun x => (supp x).card < k ∨ supp x ∈ C

theorem root_mem {n k : ℕ} {C : Finset (Finset (Fin n))} {x : 𝔽₂ n} :
    x ∈ root n k C ↔ (supp x).card < k ∨ supp x ∈ C := by simp [root]

theorem sum_mem {n k : ℕ} {C : Finset (Finset (Fin n))} {x : 𝔽₂ n} :
    x ∈ root n k C + root n k C ↔ ∃ S T : Finset (Fin n),
      (S.card < k ∨ S ∈ C) ∧ (T.card < k ∨ T ∈ C) ∧ S ∆ T = supp x := by
  constructor
  · rintro h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp h
    exact ⟨_,_,root_mem.mp ha,root_mem.mp hb,(support_model a b).symm⟩
  · rintro ⟨S,T,hs,ht,eq⟩
    let e := supportEquiv n
    have val (S : Finset (Fin n)) : supp (e.symm S) = S := e.apply_symm_apply S
    refine mem_add.mpr ⟨e.symm S,root_mem.mpr (by rwa [val]),e.symm T,root_mem.mpr (by rwa [val]),?_⟩
    apply e.injective
    change supp _ = supp _
    rwa [support_model,val,val]

theorem complete_iff {n k : ℕ} (shape : n = 2 * k + 1) (pos : 0 < k)
    (C : Finset (Finset (Fin n))) (pure : ∀ S ∈ C,S.card = k) :
    root n k C + root n k C = ball n (2 * k - 1) ↔
      (∀ S ∈ C,∀ T ∈ C,(S ∩ T).Nonempty) ∧
      (∀ Q : Finset (Fin n),Q.card = 2 → ∃ S ∈ C,Disjoint S Q) := by
  classical
  let e := supportEquiv n
  have val (S : Finset (Fin n)) : supp (e.symm S) = S := e.apply_symm_apply S
  have inside {S : Finset (Fin n)} (hs : S.card < k ∨ S ∈ C) : S.card ≤ k := hs.elim Nat.le_of_lt (fun h => (pure _ h).le)
  constructor
  · intro eq
    constructor
    · intro S hs T ht
      by_contra no
      obtain cap := distance_count S T
      have z : (S ∩ T).card = 0 := by have h := mt card_pos.mp no;omega
      have h : e.symm (S ∆ T) ∈ root n k C + root n k C := sum_mem.mpr ⟨S,T,.inr hs,.inr ht,(val _).symm⟩
      rw [eq] at h
      have bound := (mem_filter.mp h).2
      change (supp _).card ≤ _ at bound
      rw [val] at bound
      have := pure S hs
      have := pure T ht
      omega
    · intro Q hq
      have size : Qᶜ.card = 2 * k - 1 := by rw [card_compl,Fintype.card_fin];omega
      have h : e.symm Qᶜ ∈ root n k C + root n k C := by
        rw [eq];exact mem_filter.mpr ⟨mem_univ _,(by rw [val];exact size.le : (supp (e.symm Qᶜ)).card ≤ _)⟩
      obtain ⟨S,T,hs,ht,repr⟩ := sum_mem.mp h
      rw [val] at repr
      have cap := distance_count S T
      rw [repr,size] at cap
      have bs := inside hs
      have bt := inside ht
      have empty : S ∩ T = ∅ := card_eq_zero.mp (by omega)
      have dis : Disjoint S T := disjoint_iff_inter_eq_empty.mpr empty
      rw [symmDiff_eq_union dis] at repr
      have sa : Disjoint S Q := disjoint_left.mpr (fun i hi h => (mem_compl.mp (repr ▸ mem_union_left T hi)) h)
      have ta : Disjoint T Q := disjoint_left.mpr (fun i hi h => (mem_compl.mp (repr ▸ mem_union_right S hi)) h)
      by_cases a : S.card < k
      · exact ⟨T,ht.resolve_left (by omega),ta⟩
      · exact ⟨S,hs.resolve_left a,sa⟩
  · rintro ⟨meets,escapes⟩
    ext x
    constructor
    · intro h
      obtain ⟨S,T,hs,ht,eq⟩ := sum_mem.mp h
      have cap := distance_count S T
      have bs := inside hs
      have bt := inside ht
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change (supp x).card ≤ 2 * k - 1
      rw [←eq]
      by_cases a : S.card < k
      · omega
      by_cases b : T.card < k
      · omega
      have p := card_pos.mpr (meets S (hs.resolve_left a) T (ht.resolve_left b))
      omega
    · intro h
      have bound : (supp x).card ≤ 2 * k - 1 := (mem_filter.mp h).2
      by_cases lo : (supp x).card ≤ 2 * (k - 1)
      · have sm : x ∈ ball n (k - 1) + ball n (k - 1) := by
          rw [ball_double];exact mem_filter.mpr ⟨mem_univ _,lo⟩
        obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp sm
        have incl (v : 𝔽₂ n) (hv : v ∈ ball n (k - 1)) : v ∈ root n k C := by
          have s : (supp v).card ≤ k - 1 := (mem_filter.mp hv).2
          exact root_mem.mpr (.inl (by omega))
        exact mem_add.mpr ⟨a,incl a ha,b,incl b hb,rfl⟩
      · have q : (supp x)ᶜ.card = 2 := by rw [card_compl,Fintype.card_fin];omega
        obtain ⟨S,hs,dis⟩ := escapes _ q
        have sub : S ⊆ supp x := by intro i hi;by_contra no;exact disjoint_left.mp dis hi (mem_compl.mpr no)
        have sz := pure S hs
        exact sum_mem.mpr ⟨S,supp x \ S,.inr hs,.inl (by rw [card_sdiff_of_subset sub];omega),
          by rw [symmDiff_eq_union disjoint_sdiff,union_sdiff_of_subset sub]⟩

end Green51ShellCompletions

#print axioms Green51ShellCompletions.root
#print axioms Green51ShellCompletions.root_mem
#print axioms Green51ShellCompletions.sum_mem
#print axioms Green51ShellCompletions.complete_iff
