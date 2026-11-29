import Green33CyclicBasisMinimum

/-! Dividing a supported size by the number of seed labels recovers an
attainable kernel size. Conversely, each kernel basis has a supported lift
of exactly the multiplied size. -/
namespace Green33DiagonalLift
open Finset Green33ForcedLift
open scoped Classical Pointwise

/-- Construction retaining the exact size of a specified cyclic kernel basis. -/
theorem exact_copy (M n : ℕ+) (S : Finset (ZMod M)) (cover : S+S=univ) (B : Finset (ZMod n))
    (full : B+B=univ) :
    ∃ A : Finset (ZMod (M.val*n.val)), A+A=univ ∧ (∀ a∈A, reduction M n a∈S) ∧ A.card=S.card*B.card := by
  let e := cofactor_equiv M n
  obtain ⟨A,sum,support,size⟩ := copy_kernel_basis (reduction M n) (reduction_onto M n) S cover
    (B.map e.toEmbedding) (mapped_full e B full)
  exact ⟨A,sum,support,by simpa only [card_map] using size⟩

theorem allowed_card (M n : ℕ+) (S : Finset (ZMod M)) :
    ((univ : Finset (ZMod (M.val*n.val))).filter (fun a => reduction M n a∈S)).card = S.card*n.val := by
  let π := reduction M n
  have order := fiber_order π (reduction_onto M n)
  rw [ZMod.card,ZMod.card] at order
  have ker : (part π univ 0).card=n.val := Nat.eq_of_mul_eq_mul_left M.property order.symm
  have total := sum_card_fiberwise_eq_card_filter (univ : Finset (ZMod (M.val*n.val))) S π
  change (∑ z∈S, (part π univ z).card)=_ at total
  simp_rw [full_fiber π (reduction_onto M n),ker] at total
  simpa [π] using total.symm

theorem cover_positive {H : Type*} [AddCommGroup H] [DecidableEq H] [Fintype H] {S : Finset H}
    (cover : S+S=univ) : 0<S.card := by
  have hit : (0:H)∈S+S := by rw [cover];exact mem_univ _
  obtain ⟨a,ha,_⟩ := mem_add.mp hit
  exact card_pos.mpr ⟨a,ha⟩

theorem extend_full {H : Type*} [AddCommGroup H] [DecidableEq H] [Fintype H] {B D : Finset H}
    (full : B+B=univ) (sub : B⊆D) : D+D=univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨a,ha,b,hb,sum⟩ := mem_add.mp (show z∈B+B by rw [full];exact mem_univ _)
  exact mem_add.mpr ⟨a,sub ha,b,sub hb,sum⟩

theorem exact_size_iff (M n : ℕ+) (S : Finset (ZMod M)) (cover : S+S=univ)
    (diag : isolatedDoubles S) (k : ℕ) :
    (∃ A : Finset (ZMod (M.val*n.val)), A+A=univ ∧ (∀ a∈A, reduction M n a∈S) ∧ A.card=k) ↔
      k≤S.card*n.val ∧ ∃ B : Finset (ZMod n), B+B=univ ∧ B.card=k/S.card := by
  let allowed := (univ : Finset (ZMod (M.val*n.val))).filter fun a => reduction M n a∈S
  have room : allowed.card=S.card*n.val := allowed_card M n S
  have pos := cover_positive cover
  constructor
  · rintro ⟨A,full,support,size⟩
    have sub : A⊆allowed := fun a ha => mem_filter.mpr ⟨mem_univ _,support a ha⟩
    have bound : k≤S.card*n.val := size ▸ (card_le_card sub).trans_eq room
    obtain ⟨F,good,small⟩ := (cyclic_diagonal_budget M n S cover diag k).mp ⟨A,full,support,size.le⟩
    have cut : F.card≤k/S.card := (Nat.le_div_iff_mul_le pos).mpr (by simpa only [Nat.mul_comm F.card] using small)
    have fit : k/S.card ≤ (univ : Finset (ZMod n)).card := by
      rw [card_univ,ZMod.card]
      exact (Nat.div_le_div_right bound).trans_eq (Nat.mul_div_cancel_left _ pos)
    obtain ⟨B,inc,_,sz⟩ := exists_subsuperset_card_eq (subset_univ F) cut fit
    exact ⟨bound,B,extend_full good inc,sz⟩
  · rintro ⟨bound,B,full,size⟩
    obtain ⟨C,good,support,sc⟩ := exact_copy M n S cover B full
    have sub : C⊆allowed := fun a ha => mem_filter.mpr ⟨mem_univ _,support a ha⟩
    have small : C.card≤k := by rw [sc,size,mul_comm];exact Nat.div_mul_le_self k _
    obtain ⟨A,inc,legal,sz⟩ := exists_subsuperset_card_eq sub small (bound.trans_eq room.symm)
    exact ⟨A,extend_full good inc,fun a ha=>(mem_filter.mp (legal ha)).2,sz⟩

#print axioms exact_copy
#print axioms allowed_card
#print axioms exact_size_iff
end Green33DiagonalLift
