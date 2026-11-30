import Green51CouponReplacement

/-! # Negative dependence for observing every prescribed label -/

open scoped Pointwise

open Finset
namespace Green51RectangularGraphFlats
open scoped Classical
variable {I A L : Type*} [Fintype I] [Fintype A] [DecidableEq L]

def lift_words (R : Finset A) : (I→↥R) ↪ (I→A) where
  toFun f i := (f i).val
  inj' _ _ h := funext fun i => Subtype.ext (congrFun h i)

noncomputable def without_label (g : A→L) (z : L) := univ.filter fun a => g a≠z

theorem count_split (g : A→L) (T : Finset L) (z : L) :
    (hits I g (insert z T)).card+(hits I (fun x : ↥(without_label g z) => g x.val) T).card =
      (hits I g T).card := by
  classical
  let R := without_label g z
  let H := hits I g T
  let seen := fun f : I→A => z∈univ.image fun i => g (f i)
  have yes : hits I g (insert z T)=H.filter seen := by
    ext f
    simp [hits,H,seen,Finset.insert_subset_iff,and_comm]
  have no : (hits I (fun x : ↥R => g x.val) T).map (lift_words R)=H.filter (fun f => ¬seen f) := by
    ext f
    constructor
    · intro hf
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hf
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩,?_⟩
      intro bad
      obtain ⟨i,_,eq⟩ := mem_image.mp bad
      exact (mem_filter.mp (w i).property).2 eq
    · intro hf
      obtain ⟨hT,miss⟩ := mem_filter.mp hf
      have good (i : I) : f i∈R := mem_filter.mpr ⟨mem_univ _,fun eq => miss (mem_image.mpr ⟨i,mem_univ _,eq⟩)⟩
      let w : I→↥R := fun i => ⟨f i,good i⟩
      exact mem_map.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hT).2⟩,rfl⟩
  rw [yes]
  change (H.filter seen).card+(hits I (fun x : ↥R => g x.val) T).card=H.card
  rw [←card_map (lift_words R),no]
  exact card_filter_add_card_filter_not ..

theorem coupon_step (g : A→L) (T : Finset L) {z : L} (hz : z∉T) :
    let N := Fintype.card A^Fintype.card I
    (hits I g (insert z T)).card*N ≤ (hits I g T).card*(N-(without_label g z).card^Fintype.card I) := by
  let R := without_label g z
  let N := Fintype.card A^Fintype.card I
  let M := R.card^Fintype.card I
  have mn : M≤N := Nat.pow_le_pow_left (card_le_univ _) _
  have comp := restriction_count (I:=I) g R T (fun x hx => mem_filter.mpr ⟨mem_univ _,fun h => hz (h ▸ hx)⟩)
  have split := count_split (I:=I) g T z
  change (hits I g T).card*M ≤ (hits I (fun x : ↥R => g x.val) T).card*N at comp
  change (hits I g (insert z T)).card*N ≤ (hits I g T).card*(N-M)
  have eq := congrArg (· *N) split
  have eqM := congrArg ((hits I g T).card*·) (Nat.sub_add_cancel mn)
  change _+_=_ at split
  nlinarith only [eq,eqM,comp]

theorem coupon_product (g : A→L) (T : Finset L) (C D : ℕ)
    (pos : 0<Fintype.card A) (each : ∀ z∈T,
      D*(Fintype.card A^Fintype.card I-(without_label g z).card^Fintype.card I) ≤ C*Fintype.card A^Fintype.card I) :
    D^T.card*(hits I g T).card ≤ C^T.card*Fintype.card A^Fintype.card I := by
  classical
  let N := Fintype.card A^Fintype.card I
  have np : 0<N := pow_pos pos _
  induction T using Finset.induction_on with
  | empty => simp [hits,Fintype.card_fun]
  | @insert z T hz ih =>
    have old := ih (fun x hx => each _ (mem_insert_of_mem hx))
    have step := coupon_step (I:=I) g T hz
    have prob := each _ (mem_insert_self ..)
    rw [card_insert_of_notMem hz,pow_succ,pow_succ]
    apply Nat.le_of_mul_le_mul_right _ np
    have a := Nat.mul_le_mul_left (D^T.card*D) step
    have b := Nat.mul_le_mul_left (D^T.card*(hits I g T).card) prob
    have c := Nat.mul_le_mul_right (C*N) old
    dsimp only [N] at *
    nlinarith only [a,b,c]

end Green51RectangularGraphFlats

#print axioms Green51RectangularGraphFlats.lift_words
#print axioms Green51RectangularGraphFlats.without_label
#print axioms Green51RectangularGraphFlats.count_split
#print axioms Green51RectangularGraphFlats.coupon_step
#print axioms Green51RectangularGraphFlats.coupon_product
