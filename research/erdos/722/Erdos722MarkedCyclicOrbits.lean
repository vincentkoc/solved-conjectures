import Erdos722CyclicCopies
import Erdos722UsableCyclicDifferences
import Erdos722OneFreePackingCapacity

/-! Pack the powers selected from one cycle with a common marked restriction.
All free-order shifts work at rough orders, and a consecutive segment works
at every order. -/
namespace Erdos722.CyclicPacking
open Finset Equiv SubsystemPacking RefinementPacking
open scoped Classical
noncomputable section
variable {v t N k : ℕ} {D : DesignFamily v} {U : Finset (Fin v)}

theorem selected_orbit (design : D.IsBlockDesign t k) {e : FreePoints U ≃ ZMod N}
    (safe : Safe D U t e) (ext : ∃ A∈D,¬A⊆U) (S : Finset (ZMod N)) (zero : 0∈S)
    (apart : ∀ a∈S,∀ b∈S,a≠b → GoodShift D U t (a-b)) :
    let W := S.image (copyAt D U e)
    W.card=S.card ∧ RootedPacking D U W t k := by
  let W := S.image (copyAt D U e)
  have inj : Set.InjOn (copyAt D U e) S := fun a ha b hb eq => by
    by_contra ne
    exact copy_ne safe (apart a ha b hb ne) ext eq
  have id : copyAt D U e 0=D := by
    unfold copyAt pointTurn
    rw [turn_zero,map_one]
    have h : (1 : Perm (Fin v)).finsetCongr=Equiv.refl _ := by
      ext C x
      simp
      rfl
    simp [relabel,h]
  refine ⟨card_image_of_injOn inj,⟨mem_image.mpr ⟨0,zero,id⟩,?_,?_,?_⟩⟩
  · intro H hH
    obtain ⟨a,_,rfl⟩ := mem_image.mp hH
    exact relabel_design design _
  · intro H hH
    obtain ⟨a,_,rfl⟩ := mem_image.mp hH
    exact ⟨pointTurn U e a,fun x hx => pointTurn_fixed _ _ _ hx,rfl⟩
  · intro H hH J hJ diff
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hH
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hJ
    exact copy_inter safe (apart a ha b hb (fun eq => diff (congrArg _ eq)))

theorem rough_full_orbit (design : D.IsBlockDesign t k) (gap : 2*t≤k) (ext : ∃ A∈D,¬A⊆U)
    (room : 4*k≤v-U.card) (free : 0<v-U.card) {a : ℕ} (ap : 0<a) (fraction : v≤a*(v-U.card))
    (budget : (v-U.card)*orbitConstant a t k<v^(k-2*t))
    (rough : ∀ q : ℕ,q.Prime → q∣v-U.card → k<q) :
    ∃ e : FreePoints U ≃ ZMod (v-U.card),∃ W : Finset (DesignFamily v),
      W.card=v-U.card ∧ RootedPacking D U W t k ∧
      ∀ H,H∈W ↔ ∃ z : ZMod (v-U.card),copyAt D U e z=H := by
  let : NeZero (v-U.card) := ⟨free.ne'⟩
  obtain ⟨e,safe⟩ := cyclic_labelling design gap U room free ap fraction budget
  let S := (univ : Finset (ZMod (v-U.card)))
  obtain ⟨size,pack⟩ := selected_orbit design safe ext S (mem_univ _)
    (fun _ _ _ _ ne => goodShift_of_long design _ (by omega) (order_large_of_rough rough (sub_ne_zero.mpr ne)))
  exact ⟨e,S.image _,by simpa [S] using size,pack,fun H => by simp [S]⟩

theorem consecutive_orbit (design : D.IsBlockDesign t k) (gap : 2*t≤k) (ext : ∃ A∈D,¬A⊆U)
    (room : 4*k≤v-U.card) (free : 0<v-U.card) {a : ℕ} (ap : 0<a) (fraction : v≤a*(v-U.card))
    (budget : (v-U.card)*orbitConstant a t k<v^(k-2*t)) (kp : 0<k)
    (m : ℕ) (short : k*m<v-U.card) :
    ∃ e : FreePoints U ≃ ZMod (v-U.card),∃ W : Finset (DesignFamily v),
      W.card=m+1 ∧ RootedPacking D U W t k ∧
      ∀ H,H∈W ↔ ∃ i≤m,copyAt D U e (i:ℕ)=H := by
  let N := v-U.card
  let : NeZero N := ⟨free.ne'⟩
  obtain ⟨e,safe⟩ := cyclic_labelling design gap U room free ap fraction budget
  let S := (range (m+1)).image (fun i : ℕ => (i:ZMod N))
  have mem {z : ZMod N} : z∈S ↔ ∃ i≤m,(i:ZMod N)=z := by
    simp only [S,mem_image,mem_range,Nat.lt_succ_iff]
  have lt : m<N := (Nat.le_mul_of_pos_left m kp).trans_lt short
  have count : S.card=m+1 := by
    rw [show S=(range (m+1)).image _ from rfl,card_image_of_injOn,card_range]
    intro i hi j hj eq
    have si := mem_range.mp hi
    have sj := mem_range.mp hj
    simpa [Nat.mod_eq_of_lt (by omega : i<N),Nat.mod_eq_of_lt (by omega : j<N)] using
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp eq
  have zero : (0:ZMod N)∈S := mem.mpr ⟨0,Nat.zero_le _,Nat.cast_zero⟩
  obtain ⟨size,pack⟩ := selected_orbit design safe ext S zero (by
    intro x hx y hy ne
    obtain ⟨i,hi,rfl⟩ := mem.mp hx
    obtain ⟨j,hj,rfl⟩ := mem.mp hy
    exact goodShift_of_long design _ (by omega) (order_large_of_segment hi hj (fun eq => ne (congrArg _ eq)) short))
  refine ⟨e,S.image _,size.trans count,pack,?_⟩
  intro H
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨i,hi,rfl⟩ := mem.mp hz
    exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact mem_image.mpr ⟨(i:ZMod N),mem.mpr ⟨i,hi,rfl⟩,rfl⟩

#print axioms selected_orbit
#print axioms rough_full_orbit
#print axioms consecutive_orbit
end
end Erdos722.CyclicPacking
