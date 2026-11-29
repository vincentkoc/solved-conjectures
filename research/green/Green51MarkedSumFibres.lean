import Green51OrientedSlotPairs

/-! # Reading quotient fibre sizes from the marks on distinct summands -/

open Finset Module
open scoped Classical Pointwise
namespace Green51SlopeFibres
local notation "F" => ZMod 2

variable {I H V : Type*} [Fintype I] [LinearOrder I]
  [AddCommGroup H] [Module F H] [DecidableEq H]
  [AddCommGroup V] [Module F V] [DecidableEq V]

/-- Size of the actual fibre of the upstairs sumset at one output. -/
def fibre (A : Finset V) (P : V →ₗ[F] H) (w : H) := ((A+A).filter (fun z => P z=w)).card

theorem fibre_pairs (a : I ↪ V) (P : V →ₗ[F] H) (f : I → H) (mark : ∀ i,P (a i)=f i)
    (large : 5≤Fintype.card I) (w : H)
    (cap : ∀ (W : Submodule F V) (x : V),
      x +ᵥ (W:Set V) ⊆ ↑(univ.image a+univ.image a) → finrank F W≤2) :
    fibre (univ.image a) P w = (oriented f w).card + if w=0 then 1 else 0 := by
  classical
  let A := univ.image a
  let B := oriented f w
  let key := fun t : I×I => a t.1+a t.2
  have size : A.card=Fintype.card I := (card_image_of_injective _ a.injective).trans card_univ
  have sa (i) : a i∈A := mem_image_of_mem _ (mem_univ _)
  have no : ¬∃ W : Submodule F V, finrank F W=3 ∧ ∀ z∈W,z∈A+A := by
    rintro ⟨W,r,sub⟩
    have rank := cap W 0 (by simpa only [zero_vadd] using (show (W:Set V) ⊆ ↑(A+A) from fun z hz => sub z hz))
    omega
  have pairs := Green51QuotientExamples.pair_sum_inj A (size ▸ large) no
  have good {i j : I} (lt : i<j) : ({a i,a j}:Finset V)∈A.powersetCard 2 := by
    exact mem_powersetCard.mpr ⟨insert_subset (sa i) (singleton_subset_iff.mpr (sa j)),
      by simp [a.injective.ne lt.ne]⟩
  have inj : Set.InjOn key (B:Set (I×I)) := by
    rintro ⟨i,j⟩ h₁ ⟨k,l⟩ h₂ eq
    have h := (mem_filter.mp h₁).2.1
    have g := (mem_filter.mp h₂).2.1
    have same : ({a i,a j}:Finset V)={a k,a l} := pairs (good h) (good g) (by
      simpa [key,a.injective.ne h.ne,a.injective.ne g.ne] using eq)
    have asSet : ({a i,a j}:Set V)={a k,a l} := by
      simpa only [Finset.coe_insert,Finset.coe_singleton] using congrArg (fun T : Finset V => (T:Set V)) same
    rcases Set.pair_eq_pair_iff.mp asSet with eq | rev
    · exact Prod.ext (a.injective eq.1) (a.injective eq.2)
    · have hi := a.injective rev.1
      have hj := a.injective rev.2
      exact (False.elim (by order))
  have nz : 0∉B.image key := by
    rintro hit
    obtain ⟨⟨i,j⟩,hb,e⟩ := mem_image.mp hit
    have h := (mem_filter.mp hb).2.1
    exact h.ne (a.injective (add_right_cancel (e.trans (ZModModule.add_self (a j)).symm)))
  have live : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have zeroA : (0:V)∈A+A := (ZModModule.add_self (a live.some)) ▸ add_mem_add (sa _) (sa _)
  have desc : (A+A).filter (fun z => P z=w) =
      if w=0 then insert 0 (B.image key) else B.image key := by
    ext z
    constructor
    · intro hz
      obtain ⟨sum,markz⟩ := mem_filter.mp hz
      obtain ⟨_,ha,_,hb,rfl⟩ := mem_add.mp sum
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      have e : f i+f j=w := by simpa [mark] using markz
      by_cases eq : i=j
      · subst j
        simp [ZModModule.add_self] at markz ⊢
        simp [←markz]
      · have hit : a i+a j∈B.image key := by
          rcases lt_or_gt_of_ne eq with lt | gt
          · exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,lt,e⟩,rfl⟩
          · exact mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_univ _,gt,by rwa [add_comm]⟩,add_comm ..⟩
        split <;> simp [hit]
    · intro hz
      have step {y : V} (h : y∈B.image key) : y∈(A+A).filter (fun z => P z=w) := by
        obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp h
        have atPair : i<j ∧ f i+f j=w := (mem_filter.mp hij).2
        exact mem_filter.mpr ⟨add_mem_add (sa i) (sa j),by
          change P (a i+a j)=w
          rw [map_add,mark,mark]
          exact atPair.2⟩
      split at hz
      · rcases mem_insert.mp hz with rfl | h
        · exact mem_filter.mpr ⟨zeroA,by simp_all⟩
        · exact step h
      · exact step hz
  change ((A+A).filter (fun z => P z=w)).card=_
  rw [desc]
  by_cases zero : w=0
  · rw [if_pos zero,if_pos zero,card_insert_of_notMem nz,card_image_iff.mpr inj]
  · rw [if_neg zero,if_neg zero,card_image_iff.mpr inj,add_zero]

end Green51SlopeFibres
#print axioms Green51SlopeFibres.fibre_pairs
