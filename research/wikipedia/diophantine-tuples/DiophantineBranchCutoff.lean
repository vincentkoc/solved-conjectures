import DiophantinePairEnumeration

/-! # Counting initial segments on the disjoint branches -/

namespace DiophantineTuple.RegularDescent

open Finset

theorem branch_strictMono {a b : ℕ} (ha : 0 < a) (e : ℕ) :
    StrictMono (fun k : ℕ => (regularExtension a b)^[k] e) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [Function.iterate_succ_apply']
  unfold regularExtension
  omega

private theorem reaches {a b : ℕ} (ha : 0 < a) (e N : ℕ) :
    ∃ k : ℕ, N ≤ (regularExtension a b)^[k] e :=
  ⟨N,(branch_strictMono (b:=b) ha e).id_le N⟩

noncomputable def indexAt {a b : ℕ} (ha : 0 < a) (e N : ℕ) :=
  Nat.find (reaches (b:=b) ha e N)

theorem threshold_spec {a b : ℕ} (ha : 0 < a) (e N k : ℕ) :
    (regularExtension a b)^[k] e < N ↔ k < indexAt (b:=b) ha e N := by
  constructor
  · intro h
    by_contra! h'
    exact (not_le_of_gt h) ((Nat.find_spec (reaches (b:=b) ha e N)).trans
      ((branch_strictMono (b:=b) ha e).monotone h'))
  · intro h
    exact lt_of_not_ge (Nat.find_min (reaches (b:=b) ha e N) h)

theorem full_count {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hr : IsSquare (a*b+1)) (N : ℕ) :
    (entries a b N).card = ∑ e ∈ seeds a b, indexAt (b:=b) ha e N := by
  classical
  let domain := (seeds a b).sigma (fun e => range (indexAt (b:=b) ha e N))
  let f := fun z : (Σ _ : ℕ, ℕ) => (regularExtension a b)^[z.2] z.1
  have him : domain.image f = entries a b N := by
    ext c
    constructor
    · intro hc
      obtain ⟨⟨e,k⟩,hz,rfl⟩ := mem_image.mp hc
      obtain ⟨he,hk⟩ := mem_sigma.mp hz
      obtain ⟨hb,hce⟩ := mem_filter.mp (show e ∈ seeds a b from he)
      have he' := mem_range.mp hb
      exact mem_filter.mpr ⟨mem_range.mpr ((threshold_spec ha e N k).mpr (mem_range.mp hk)),
        (orbit_iff ha hab hr _).mpr ⟨e,by omega,hce,k,rfl⟩⟩
    · intro hc
      obtain ⟨hN,hh⟩ := mem_filter.mp (show c ∈ entries a b N from hc)
      obtain ⟨e,he,hce,k,hk⟩ := (orbit_iff ha hab hr c).mp hh
      apply mem_image.mpr
      refine ⟨⟨e,k⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (show e < b+1 by omega),hce⟩,
        mem_range.mpr ((threshold_spec ha e N k).mp ?_)⟩,hk⟩
      rw [hk]
      exact mem_range.mp hN
  have hinj : Set.InjOn f domain := by
    rintro ⟨e,k⟩ he ⟨g,l⟩ hg h
    have he' := mem_range.mp (mem_filter.mp (show e ∈ seeds a b from (mem_sigma.mp he).1)).1
    have hg' := mem_range.mp (mem_filter.mp (show g ∈ seeds a b from (mem_sigma.mp hg).1)).1
    obtain ⟨rfl,rfl⟩ := orbit_unique ha (by omega : e ≤ b) (by omega : g ≤ b) k l h
    rfl
  rw [← him,card_image_of_injOn hinj]
  simp [domain,card_sigma]

end DiophantineTuple.RegularDescent
#print axioms DiophantineTuple.RegularDescent.branch_strictMono
#print axioms DiophantineTuple.RegularDescent.threshold_spec
#print axioms DiophantineTuple.RegularDescent.full_count
