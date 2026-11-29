import Green51AffineRankTest
import Green51OddPointRepresentations
import Green51EvenZeroSubsetCount

/-! # Seven-term sums after deleting a point from a sixteen-point relation -/

open Finset Green50Downsets Green51PairedTypes Green51TenDimensions
open scoped Classical Pointwise
namespace Green51SaturationBounds
local notation "F" => ZMod 2
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

private theorem even_min {B S : Finset G} (bs : B.card=16) (free : ¬FlatAt B 0)
    (sub : S⊆B) (par : 2∣S.card) (pos : S.Nonempty) (z : (∑s∈S,s)=0) : 8≤S.card := by
  have four_six : ¬(S.card=4 ∨ S.card=6) := fun n => free ((flat_zero _).mpr
    ((Green51SparseDimensions.linear_three_iff B (by omega)).mpr ⟨S,sub,n,z⟩))
  have no_two : S.card≠2 := by
    intro two
    obtain ⟨a,b,diff,rfl⟩ := card_eq_two.mp two
    rw [sum_pair diff] at z
    exact diff ((add_left_cancel (z.trans (ZModModule.add_self a).symm)).symm)
  have p := card_pos.mpr pos
  omega

theorem proper_eights {B S : Finset G} (bs : B.card=16) (free : ¬FlatAt B 0)
    (total : (∑s∈B,s)=0) (sub : S⊂B) (pos : S.Nonempty) (par : 2∣S.card)
    (zero : (∑s∈S,s)=0) : S.card=8 := by
  have a := even_min bs free sub.le par pos zero
  have size := card_sdiff_of_subset sub.le
  have z := sum_sdiff sub.le (f:=fun x => x)
  rw [total,zero,add_zero] at z
  have outside := card_lt_card sub
  have b := even_min bs free (sdiff_subset : B\S⊆B) (by omega) (card_pos.mp (by omega)) z
  omega

theorem punctured_count {B : Finset G} (size : B.card=16) (free : ¬FlatAt B 0)
    (total : (∑s∈B,s)=0) {x : G} (hit : x∈B) :
    (representations (B.erase x) 7 x).card+1=2^(14-Module.finrank F (directions (B.erase x))) := by
  let D := B.erase x
  have n : D.card=15 := by rw [card_erase_of_mem hit,size]
  have dx : (∑y∈D,y)=x := by
    have eq := B.add_sum_erase id hit
    change x+(∑y∈D,y)=(∑y∈B,y) at eq
    exact add_left_cancel ((eq.trans total).trans (ZModModule.add_self x).symm)
  have bij : ((zeroSets D).erase ∅).card=(representations D 7 x).card := by
    apply card_bij (fun S _ => D\S)
    · intro S h
      obtain ⟨ne,m⟩ := mem_erase.mp h
      obtain ⟨s,par,z⟩ := mem_filter.mp m
      have sub := mem_powerset.mp s
      have strict : S⊂B := sub.trans_ssubset (erase_ssubset hit)
      have eight := proper_eights size free total strict (nonempty_iff_ne_empty.mpr ne) par z
      have eq := sum_sdiff sub (f:=fun y => y)
      rw [z,dx,add_zero] at eq
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset sub,n,eight]⟩,eq⟩
    · intro S h T k eq
      have a := mem_powerset.mp (mem_filter.mp (mem_erase.mp h).2).1
      have b := mem_powerset.mp (mem_filter.mp (mem_erase.mp k).2).1
      simpa only [Finset.sdiff_sdiff_eq_self a,Finset.sdiff_sdiff_eq_self b] using congrArg (D\·) eq
    · intro T h
      obtain ⟨m,z⟩ := mem_filter.mp h
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp m
      have eight : (D\T).card=8 := by rw [card_sdiff_of_subset sub,n,sz]
      have eq := sum_sdiff sub (f:=fun y => y)
      rw [z,dx] at eq
      have zero := add_right_cancel (eq.trans (zero_add x).symm)
      refine ⟨D\T,mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,?_,zero⟩⟩,Finset.sdiff_sdiff_eq_self sub⟩
      · intro e;simp [e] at eight
      · rw [eight];decide
  have empty : ∅∈zeroSets D := by simp [zeroSets]
  have c := card_erase_add_one empty
  rw [bij,zero_count D (card_pos.mp (by omega)),n] at c
  exact c

end Green51SaturationBounds
#print axioms Green51SaturationBounds.punctured_count
