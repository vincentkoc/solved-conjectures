import Green33EvenOrderSurplusProfile
import Green33BinaryQuotientSurplus

/-! Each fiber of doubling has the order of the binary quotient whenever
it is nonempty. Every coset of the doubling image has the same size. -/
namespace Green33EvenOrderDefect
open Finset Green33TorsionDeficit
open scoped Classical
variable {G K:Type} [AddCommGroup G] [AddCommGroup K] [Fintype G] [DecidableEq G] [DecidableEq K]

def groupFiber (π:G→+K) (w:K):Finset G:=univ.filter (fun z=>π z=w)

theorem fiber_at_image (π:G→+K) (a:G):(groupFiber π (π a)).card=(groupFiber π 0).card:=by
  apply card_bij' (fun z _=>z-a) (fun z _=>z+a)
  · intro z hz
    have h:π z=π a:=(mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _,by simp only [map_sub,h,sub_self]⟩
  · intro z hz
    have h:π z=0:=(mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _,by simp only [map_add,h,zero_add]⟩
  · intros; apply sub_add_cancel
  · intros; apply add_sub_cancel_right

theorem equal_fibers [Fintype K] (π:G→+K) (onto:Function.Surjective π) (w:K):
    Fintype.card K*(groupFiber π w).card=Fintype.card G:=by
  have all (v:K):(groupFiber π v).card=(groupFiber π w).card:=by
    obtain ⟨a,rfl⟩:=onto v
    obtain ⟨b,rfl⟩:=onto w
    exact (fiber_at_image π a).trans (fiber_at_image π b).symm
  have sum:(∑ v:K,(groupFiber π v).card)=Fintype.card G:=by
    simpa [groupFiber] using sum_card_fiberwise_eq_card_filter (univ:Finset G) (univ:Finset K) π
  simpa only [all,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] using sum

def doubling (G:Type) [AddCommGroup G]:G→+G:=AddMonoidHom.id G+AddMonoidHom.id G

abbrev DoubleQuot (G:Type) [AddCommGroup G] := G ⧸ (doubling G).range
def projection (G:Type) [AddCommGroup G]:G→+DoubleQuot G:=QuotientAddGroup.mk' _

omit [Fintype G] [DecidableEq G] in
theorem projection_zero (x:G):projection G x=0 ↔ ∃ y:G,y+y=x:=by
  change QuotientAddGroup.mk x=(0:DoubleQuot G) ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  rfl

theorem double_index : Nat.card (DoubleQuot G)=(twoTorsion G).card:=by
  let f:=doubling G
  have eq:f.range.index=Nat.card f.ker:=by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=f.range))
    rw [f.range.card_mul_index,mul_comm,←AddSubgroup.index_ker f,f.ker.card_mul_index]
  change f.range.index=_
  rw [eq,Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype]
  congr 1;ext x;simp [twoTorsion,f,doubling,AddMonoidHom.mem_ker]

theorem doubling_fiber_count (x:G):
    (groupFiber (doubling G) x).card=if projection G x=0 then (twoTorsion G).card else 0:=by
  split_ifs with h
  · obtain ⟨a,eq⟩:=(projection_zero x).mp h
    rw [←eq]
    exact fiber_at_image (doubling G) a
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact h ((projection_zero x).mpr ⟨y,(mem_filter.mp hy).2⟩)

#print axioms equal_fibers
#print axioms double_index
#print axioms doubling_fiber_count
end Green33EvenOrderDefect
