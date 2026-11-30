import Erdos722OffDiagonalUnmarkedCycles
import Erdos722SelectedPowerSpectrum

/-! The complete nontrivial unmarked spectrum, including every input design of order 21. -/
namespace Erdos722.CyclicPacking
open Finset Equiv SubsystemPacking RefinementPacking
open scoped Classical
noncomputable section

theorem odd_doubling_injective {n : ℕ} [NeZero n] (odd : Odd n) :
    Function.Injective (fun a : ZMod n => (2:ℕ) • a) := by
  intro a b eq
  have killed : (2:ℕ) • (a-b)=0 := by rwa [smul_sub,sub_eq_zero]
  have two := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killed
  have group : addOrderOf (a-b)∣n := by simpa using addOrderOf_dvd_card (x:=a-b)
  have one := Nat.dvd_gcd group two
  rw [show n.gcd 2=1 from odd.coprime_two_right] at one
  exact sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp one))

theorem every_unmarked_five_cycle {v : ℕ} {D : DesignFamily v} (des : D.IsBlockDesign 2 5)
    (large : 21≤v) : ExactFreeCycle D ∅ v := by
  by_cases at21 : v=21
  · subst v
    exact unmarked_cycle_order_twenty_one des
  have orders := ((Five.Exact.five_spectrum v).mp ⟨D,des⟩).resolve_left (by omega)
  have odd : Odd v := Nat.odd_iff.mpr (by omega)
  let : NeZero v := ⟨by omega⟩
  obtain ⟨e,all⟩ := one_labelling_for_distinct_doubles des ∅ (by simp : v-(∅ : Finset (Fin v)).card=v) (by omega)
  obtain ⟨inj,pairs⟩ := all Set.univ (odd_doubling_injective odd).injOn
  exact ⟨e,Set.injOn_univ.mp inj,fun a b ne => pairs a trivial b trivial ne⟩

theorem full_unmarked_five_cycle_spectrum (v : ℕ) (two : 2≤v) :
    (∃ (D : DesignFamily v) (e : FreePoints (∅ : Finset (Fin v)) ≃ ZMod v),
      D.IsBlockDesign 2 5 ∧ Function.Injective (copyAt D ∅ e) ∧
      ∀ a b : ZMod v,a≠b → Disjoint (copyAt D ∅ e a) (copyAt D ∅ e b)) ↔
      21≤v ∧ (v%20=1 ∨ v%20=5) := by
  constructor
  · rintro ⟨D,e,des,_,disj⟩
    have orders := ((Five.Exact.five_spectrum v).mp ⟨D,des⟩).resolve_left (by omega)
    refine ⟨?_,orders⟩
    by_contra! small
    have at5 : v=5 := by omega
    subst v
    obtain ⟨B,⟨hb,_⟩,_⟩ := des.2 ({0,1} : Finset (Fin 5)) (by decide)
    have full : B=univ := B.eq_univ_of_card (by rw [des.1 _ hb,Fintype.card_fin])
    have mem (a : ZMod 5) : univ∈copyAt D ∅ e a := by
      refine mem_map.mpr ⟨B,hb,?_⟩
      change B.map (pointTurn ∅ e a).toEmbedding=univ
      simp [full]
    exact disjoint_left.mp (disj 0 1 (by decide)) (mem 0) (mem 1)
  · rintro ⟨large,orders⟩
    obtain ⟨D,des⟩ := (Five.Exact.five_spectrum v).mpr (Or.inr orders)
    obtain ⟨e,inj,pairs⟩ := every_unmarked_five_cycle des large
    have empty : inside D ∅=∅ := filter_eq_empty_iff.mpr (by
      intro B hb h
      have size := des.1 B hb
      have zero := card_le_card h
      simp only [card_empty] at zero
      omega)
    exact ⟨D,e,des,inj,fun a b ne => disjoint_iff_inter_eq_empty.mpr ((pairs a b ne).trans empty)⟩

#print axioms odd_doubling_injective
#print axioms every_unmarked_five_cycle
#print axioms full_unmarked_five_cycle_spectrum
end
end Erdos722.CyclicPacking
