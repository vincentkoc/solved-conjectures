import Green51SparseCouponTail
import Green51GraphOutputOccupancy

/-! # Output values appearing in every block of independent words -/

open scoped Pointwise

open Finset Green51RectangularGraphFlats Green51TypicalGraphDoubles
namespace Green51PopularGraphDimensions
open scoped Classical
variable {J I Y : Type*} [Fintype J] [Fintype I] [Fintype Y] [DecidableEq Y]

noncomputable def common_bins (g : J→I→Y) : Finset Y :=
  univ.filter fun y => ∀ j, y∈univ.image (g j)

noncomputable def repeated_hits (J I : Type*) [Fintype J] [Fintype I] (T : Finset Y) : Finset (J→I→Y) :=
  univ.filter fun g => T⊆common_bins g

theorem repeated_count (T : Finset Y) :
    (repeated_hits J I T).card=(hits I id T).card^Fintype.card J := by
  classical
  have ok (g : J→I→Y) : g∈repeated_hits J I T ↔ ∀ j, g j∈hits I id T := by
    simp only [repeated_hits,hits,common_bins,mem_filter,mem_univ,true_and,id_eq,subset_iff]
    constructor <;> intro h
    · intro j y hy;exact h hy j
    · intro y hy j;exact h j hy
  let E : ↥(repeated_hits J I T) ≃ (J→↥(hits I id T)) :=
    { toFun f j := ⟨f.val j,(ok f.val).mp f.property j⟩
      invFun g := ⟨fun j => (g j).val,(ok _).mpr fun j => (g j).property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  simpa only [Fintype.card_fun,Fintype.card_coe] using Fintype.card_congr E

theorem one_hit_count (y : Y) :
    (hits I id {y}).card=Fintype.card Y^Fintype.card I-(Fintype.card Y-1)^Fintype.card I := by
  classical
  have eq : (hits I id {y})ᶜ=avoiding I {y} := by
    ext f
    simp [hits,avoiding]
  have h := congrArg Finset.card eq
  rw [Finset.card_compl,avoiding_card,card_singleton,Fintype.card_fun] at h
  have small := card_le_univ (hits I id {y})
  rw [Fintype.card_fun] at small
  omega

theorem one_repeated_count (y : Y) : (repeated_hits J I {y}).card=
    (Fintype.card Y^Fintype.card I-(Fintype.card Y-1)^Fintype.card I)^Fintype.card J := by
  rw [repeated_count,one_hit_count]

theorem two_repeated_count {u v : Y} (ne : u≠v) :
    (repeated_hits J I {u,v}).card*(Fintype.card Y^Fintype.card I)^Fintype.card J≤
      ((Fintype.card Y^Fintype.card I-(Fintype.card Y-1)^Fintype.card I)^Fintype.card J)^2 := by
  classical
  let N := Fintype.card Y^Fintype.card I
  let h := N-(Fintype.card Y-1)^Fintype.card I
  have eq (z : Y) : (without_label (id : Y→Y) z).card=Fintype.card Y-1 := by
    have e : without_label (id : Y→Y) z=univ.erase z := by ext y;simp [without_label]
    rw [e,card_erase_of_mem (mem_univ z),card_univ]
  have step := coupon_step (I:=I) (fun y : Y => y) {v} (show u∉({v}:Finset Y) by simpa using ne)
  change (hits I id {u,v}).card*N≤(hits I id {v}).card*(N-(without_label id u).card^Fintype.card I) at step
  rw [eq,one_hit_count] at step
  change (hits I id {u,v}).card*N≤h*h at step
  have power := Nat.pow_le_pow_left step (Fintype.card J)
  rw [repeated_count,←mul_pow,pow_two,←mul_pow]
  exact power

end Green51PopularGraphDimensions

#print axioms Green51PopularGraphDimensions.common_bins
#print axioms Green51PopularGraphDimensions.repeated_hits
#print axioms Green51PopularGraphDimensions.repeated_count
#print axioms Green51PopularGraphDimensions.one_hit_count
#print axioms Green51PopularGraphDimensions.one_repeated_count
#print axioms Green51PopularGraphDimensions.two_repeated_count
