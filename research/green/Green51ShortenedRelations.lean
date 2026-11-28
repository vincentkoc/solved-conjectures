import Green51SixteenOrbits

/-! # Shortening the binary affine relation code on a chosen set of labels -/

open Finset Green50Downsets Green50Sharp Green51SimplexSection Green51PairedTypes
open scoped Classical Pointwise
namespace Green51ShortenedRelations
local notation "F" => ZMod 2
variable {n k : ℕ}

private noncomputable def pad (e : Fin k ↪ Fin n) (z : Cube k) (i : Fin n) : F :=
  if h : ∃ j, e j = i then z h.choose else 0

private theorem pad_on (e : Fin k ↪ Fin n) (z : Cube k) (i : Fin k) :
    pad e z (e i) = z i := by
  have h : ∃ j, e j = e i := ⟨i,rfl⟩
  simp only [pad,dif_pos h]
  exact congrArg z (e.injective h.choose_spec)

private theorem pad_off (e : Fin k ↪ Fin n) (z : Cube k) (i : Fin n) (off : i ∉ univ.image e) :
    pad e z i = 0 := by
  have h : ¬∃ j, e j = i := by
    rintro ⟨j,rfl⟩
    exact off (mem_image_of_mem e (mem_univ j))
  exact dif_neg h

variable {G : Type*} [AddCommGroup G] [Module F G]

private theorem pad_sum (a : Fin n → G) (e : Fin k ↪ Fin n) (z : Cube k) :
    augmented a (pad e z) = augmented (fun j => a (e j)) z := by
  classical
  change (∑ i, pad e z i • ((1:F),a i)) = ∑ j,z j • ((1:F),a (e j))
  rw [←sum_subset (subset_univ (univ.image e)) (fun i _ off => by rw [pad_off e z i off,zero_smul]),
    sum_image e.injective.injOn]
  simp only [pad_on]

/-- A relation on the retained columns is exactly a relation on all columns
whose omitted coefficients vanish. -/
noncomputable def restrictEquiv (a : Fin n → G) (e : Fin k ↪ Fin n) :
    (augmented (fun j => a (e j))).ker ≃
      {z : (augmented a).ker // ∀ i ∉ univ.image e, z.val i = 0} where
  toFun z := ⟨⟨pad e z.val,(pad_sum a e z.val).trans z.property⟩,pad_off e z.val⟩
  invFun x := ⟨fun j => x.val.val (e j),by
    have eq : pad e (fun j => x.val.val (e j)) = x.val.val := by
      funext i
      by_cases h : i ∈ univ.image e
      · obtain ⟨j,_,rfl⟩ := mem_image.mp h
        exact pad_on _ _ _
      · exact (pad_off _ _ i h).trans (x.property i h).symm
    change augmented _ _ = 0
    rw [←pad_sum,eq]
    exact x.val.property⟩
  left_inv z := Subtype.ext (funext (fun j => pad_on _ _ j))
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases h : i ∈ univ.image e
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact pad_on _ _ _
    · exact (pad_off _ _ i h).trans (x.property i h).symm

/-- The cardinality of the shortened relation code determines the affine
rank of the selected labels, including when labels repeat. -/
theorem count [Fintype G] [DecidableEq G] (o : Fin k) (a : Fin n → G) (e : Fin k ↪ Fin n) :
    Nat.card {z : (augmented a).ker // ∀ i ∉ univ.image e, z.val i = 0} =
      2 ^ (k - 1 - Module.finrank F (directions (univ.image (fun j => a (e j))))) := by
  classical
  let b := fun j => a (e j)
  rw [←Nat.card_congr (restrictEquiv a e),Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=F),ZMod.card]
  have dims := (augmented b).finrank_range_add_finrank_ker
  have rank := Green51SixteenOrbits.augmented_rank o b
  rw [show Module.finrank F (Cube k) = k by simp [Cube]] at dims
  change 2 ^ Module.finrank F (augmented b).ker = 2 ^ (k-1-Module.finrank F (directions (univ.image b)))
  congr 1
  omega

/-- Count the words supported on a specified subset of the original labels. -/
noncomputable def contained (C : Submodule F (Cube n)) (s : Finset (Fin n)) : ℕ :=
  Nat.card {z : C // ∀ i ∉ s, z.val i = 0}

theorem contained_count [Fintype G] [DecidableEq G] (a : Fin n → G)
    (s : Finset (Fin n)) (ne : s.Nonempty) :
    contained (augmented a).ker s =
      2 ^ (s.card - 1 - Module.finrank F (directions (s.image a))) := by
  classical
  let e : Fin s.card ↪ Fin n :=
    s.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have im : univ.image e = s := by
    ext i
    constructor
    · rintro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact (s.equivFin.symm j).property
    · intro h
      refine mem_image.mpr ⟨s.equivFin ⟨i,h⟩,mem_univ _,?_⟩
      change (s.equivFin.symm (s.equivFin ⟨i,h⟩)).val=i
      simp
  obtain ⟨o,ho⟩ := ne
  have h := count (s.equivFin ⟨o,ho⟩) a e
  have sites : univ.image (fun j => a (e j)) = s.image a := by
    calc
      _ = (univ.image e).image a := by rw [image_image]; rfl
      _ = _ := congrArg (Finset.image a) im
  rw [im,sites] at h
  exact h

theorem support_sum (a : Fin n → G) (z : Cube n) :
    augmented a z = ∑ i ∈ supp z, ((1:F),a i) := by
  classical
  simp only [augmented,Fintype.linearCombination_apply,supp,sum_filter]
  apply sum_congr rfl
  intro i _
  rcases (show ∀ u:F,u=0 ∨ u=1 from by decide) (z i) with h|h <;> simp [h]

private def mask (s : Finset (Fin n)) : Cube n := fun i => if i∈s then 1 else 0

private theorem mask_supp (s : Finset (Fin n)) : supp (mask s) = s := by
  ext i
  by_cases h : i ∈ s <;> simp [supp,mask,h]

/-- An affine three-space in a double with no linear three-space is detected by
a weight-sixteen relation containing at least sixteen relations on its support. -/
theorem affine_test [Fintype G] [DecidableEq G] (a : Fin n → G) (inj : Function.Injective a)
    (large : 5 ≤ n) (free : ¬Green51TenDimensions.FlatAt (univ.image a) 0) :
    (∃ p, Green51TenDimensions.FlatAt (univ.image a) p) ↔
      ∃ z : (augmented a).ker, (supp z.val).card = 16 ∧
        16 ≤ contained (augmented a).ker (supp z.val) := by
  classical
  let A := univ.image a
  have card : A.card = n := by simp [A,card_image_of_injective _ inj]
  have iffRank := Green51AffineRankTest.affine_iff A (by omega)
  have short : ¬∃ T ⊆ A, (T.card=4 ∨ T.card=6) ∧ (∑ t ∈ T,t)=0 := by
    intro ex
    exact free ((Green51TenDimensions.flat_zero A).mpr
      ((Green51SparseDimensions.linear_three_iff A (by omega)).mpr ex))
  constructor
  · intro hit
    obtain ⟨T,sub,sz,zero,rank⟩ := (iffRank.mp hit).resolve_left short
    let s := univ.filter (fun i => a i ∈ T)
    have ids : s.image a = T := by
      ext x
      constructor
      · rintro h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hi).2
      · intro hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp (sub hx)
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
    have ss : s.card=16 := by
      rw [←sz,←ids,card_image_of_injective _ inj]
    have aw : augmented a (mask s) = 0 := by
      rw [support_sum,mask_supp]
      apply Prod.ext
      · simp only [Prod.fst_sum,Prod.fst_zero,sum_const,ss]; decide
      · simp only [Prod.snd_sum,Prod.snd_zero]
        rwa [←ids,sum_image inj.injOn] at zero
    refine ⟨⟨_,aw⟩,by simpa only [mask_supp],?_⟩
    change 16 ≤ contained (augmented a).ker (supp (mask s))
    rw [mask_supp,contained_count a s (card_pos.mp (by omega)),ss,ids]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 16-1-Module.finrank F (directions T) by omega)
  · rintro ⟨z,sz,many⟩
    let s := supp z.val
    have counted := contained_count a s (card_pos.mp (show 0<s.card by dsimp [s];omega))
    have cap : Module.finrank F (directions (s.image a)) ≤ 11 := by
      change 16 ≤ contained (augmented a).ker s at many
      rw [counted,show s.card=16 from sz] at many
      by_contra! high
      have low := Nat.pow_le_pow_right (by decide : 0<2) (show 16-1-Module.finrank F (directions (s.image a)) ≤ 3 by omega)
      omega
    have az : augmented a z.val=0 := z.property
    rw [support_sum] at az
    have zero : (∑ i ∈ s, a i) = 0 := by simpa only [Prod.snd_sum,Prod.snd_zero,s] using congrArg Prod.snd az
    apply iffRank.mpr
    exact Or.inr ⟨s.image a,image_subset_image (subset_univ _),
      (card_image_of_injective _ inj).trans sz,by rwa [sum_image inj.injOn],cap⟩


end Green51ShortenedRelations
#print axioms Green51ShortenedRelations.restrictEquiv
#print axioms Green51ShortenedRelations.count

#print axioms Green51ShortenedRelations.contained_count
#print axioms Green51ShortenedRelations.affine_test
