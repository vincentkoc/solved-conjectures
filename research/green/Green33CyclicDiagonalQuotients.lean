import Green33IsolatedDoubleBudgets

/-! Transfer across arbitrary cyclic cofactors, with no coprimality hypothesis. -/
namespace Green33DiagonalLift
open Finset Green33ForcedLift
open scoped Classical Pointwise

def reduction (M n : ℕ+) : ZMod (M.val*n.val) →+ ZMod M :=
  (ZMod.castHom (dvd_mul_right M.val n.val) (ZMod M)).toAddMonoidHom

theorem reduction_onto (M n : ℕ+) : Function.Surjective (reduction M n) :=
  ZMod.castHom_surjective (dvd_mul_right M.val n.val)

theorem cofactor_card (M n : ℕ+) : Nat.card (reduction M n).ker=n.val := by
  let π := reduction M n
  have order := fiber_order π (reduction_onto M n)
  rw [ZMod.card,ZMod.card] at order
  have fiber : Fintype.card π.ker=(part π univ 0).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp [part,AddMonoidHom.mem_ker]
  rw [Nat.card_eq_fintype_card,fiber]
  exact Nat.eq_of_mul_eq_mul_left M.property order.symm

noncomputable def cofactor_equiv (M n : ℕ+) : ZMod n ≃+ (reduction M n).ker :=
  (ZMod.ringEquivCongr (cofactor_card M n).symm).toAddEquiv.trans
    (zmodAddCyclicAddEquiv (G:=(reduction M n).ker) inferInstance)

theorem mapped_full {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    [Fintype G] [Fintype H] (e : G ≃+ H) (A : Finset G) (full : A+A=univ) :
    A.map e.toEmbedding+A.map e.toEmbedding=univ := by
  apply eq_univ_of_forall
  intro x
  have hit : e.symm x∈A+A := by rw [full];exact mem_univ _
  obtain ⟨a,ha,b,hb,sum⟩ := mem_add.mp hit
  exact mem_add.mpr ⟨e a,mem_map.mpr ⟨a,ha,rfl⟩,e b,mem_map.mpr ⟨b,hb,rfl⟩,by rw [←map_add,sum,e.apply_symm_apply]⟩

theorem cyclic_diagonal_budget (M n : ℕ+) (S : Finset (ZMod M)) (cover : S+S=univ)
    (isolated : isolatedDoubles S) (k : ℕ) :
    (∃ A : Finset (ZMod (M.val*n.val)), A+A=univ ∧ (∀ a∈A, reduction M n a∈S) ∧ A.card≤k) ↔
      ∃ B : Finset (ZMod n), B+B=univ ∧ S.card*B.card≤k := by
  rw [diagonal_budget (reduction M n) (reduction_onto M n) S cover isolated]
  let e := cofactor_equiv M n
  constructor
  · rintro ⟨B,full,small⟩
    exact ⟨B.map e.symm.toEmbedding,mapped_full e.symm B full,by simpa only [card_map] using small⟩
  · rintro ⟨B,full,small⟩
    exact ⟨B.map e.toEmbedding,mapped_full e B full,by simpa only [card_map] using small⟩

theorem omit_ternary_class (n : ℕ+) (c : ZMod 3) (k : ℕ) :
    (∃ A : Finset (ZMod (3*n.val)), A+A=univ ∧ (∀ a∈A, reduction 3 n a≠c) ∧ A.card≤k) ↔
      ∃ B : Finset (ZMod n), B+B=univ ∧ 2*B.card≤k := by
  have data : ∀ c : ZMod 3, let S := (univ : Finset (ZMod 3)).erase c
    S+S=univ ∧ isolatedDoubles S ∧ S.card=2 := by
    unfold isolatedDoubles forced
    decide +kernel
  obtain ⟨cover,iso,sz⟩ := data c
  let S := (univ : Finset (ZMod 3)).erase c
  have h : (∃ A : Finset (ZMod (3*n.val)), A+A=univ ∧ (∀ a∈A,reduction 3 n a∈S) ∧ A.card≤k) ↔
      ∃ B : Finset (ZMod n), B+B=univ ∧ S.card*B.card≤k := cyclic_diagonal_budget 3 n S cover iso k
  rw [show S.card=2 from sz] at h
  constructor
  · rintro ⟨A,full,avoid,small⟩
    exact h.mp ⟨A,full,fun a ha=>mem_erase.mpr ⟨avoid a ha,mem_univ _⟩,small⟩
  · intro rhs
    obtain ⟨A,full,support,small⟩ := h.mpr rhs
    exact ⟨A,full,fun a ha=>(mem_erase.mp (support a ha)).1,small⟩

#print axioms reduction_onto
#print axioms cofactor_card
#print axioms mapped_full
#print axioms cyclic_diagonal_budget
#print axioms omit_ternary_class
end Green33DiagonalLift
