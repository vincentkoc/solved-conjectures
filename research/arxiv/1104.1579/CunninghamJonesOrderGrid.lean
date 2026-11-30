import Mathlib

/-! A short relation between two generators modulo a prime with small joint exponent. -/
namespace CunninghamChain.JonesOrderGrid
open Finset Polynomial
open scoped Classical
noncomputable section

def jointOrder (a b q : ℕ) := Nat.lcm (orderOf (a : ZMod q)) (orderOf (b : ZMod q))

theorem rectangle_collision {a b q R S : ℕ} [Fact q.Prime] (ha : (a:ZMod q) ≠ 0)
    (hb : (b:ZMod q) ≠ 0) (small : jointOrder a b q < (R+1)*(S+1)) :
    ∃ i ≤ R, ∃ k ≤ S, ∃ u ≤ R, ∃ v ≤ S, (i ≠ u ∨ k ≠ v) ∧
      (a:ZMod q)^i*(b:ZMod q)^k = (a:ZMod q)^u*(b:ZMod q)^v := by
  let d := jointOrder a b q
  have dpos : 0 < d := Nat.lcm_pos (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨q-1,Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt,ZMod.pow_card_sub_one_eq_one ha⟩).orderOf_pos
    (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨q-1,Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt,ZMod.pow_card_sub_one_eq_one hb⟩).orderOf_pos
  let box := range (R+1) ×ˢ range (S+1)
  let val := fun e : ℕ×ℕ => (a:ZMod q)^e.1*(b:ZMod q)^e.2
  have size : (nthRootsFinset d (1:ZMod q)).card < box.card := by
    have bd : (nthRootsFinset d (1:ZMod q)).card ≤ d := by
      classical
      rw [nthRootsFinset_def]
      exact (Multiset.toFinset_card_le _).trans (card_nthRoots ..)
    simpa [box] using bd.trans_lt small
  have powA : (a:ZMod q)^d=1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left ..)
  have powB : (b:ZMod q)^d=1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right ..)
  have inside : Set.MapsTo val box (nthRootsFinset d (1:ZMod q)) := by
    intro e _
    apply (mem_nthRootsFinset dpos _).mpr
    simp [val,mul_pow,pow_right_comm _ e.1 d,pow_right_comm _ e.2 d,powA,powB]
  obtain ⟨⟨i,k⟩,ik,⟨u,v⟩,uv,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to size inside
  simp only [box,mem_product,mem_range,Nat.lt_succ_iff] at ik uv
  exact ⟨i,ik.1,k,ik.2,u,uv.1,v,uv.2,by by_contra! h; exact ne (Prod.ext h.1 h.2),eq⟩

theorem rectangle_relation {a b q R S : ℕ} [Fact q.Prime] (ha : (a:ZMod q) ≠ 0)
    (hb : (b:ZMod q) ≠ 0) (small : jointOrder a b q < (R+1)*(S+1)) :
    ∃ i ≤ R, ∃ k ≤ S, (0 < i ∨ 0 < k) ∧
      ((a:ZMod q)^i*(b:ZMod q)^k=1 ∨ (a:ZMod q)^i=(b:ZMod q)^k) := by
  obtain ⟨i,ir,k,kr,u,ur,v,vr,ne,eq⟩ := rectangle_collision ha hb small
  have reduce {i k u v : ℕ} (h : u ≤ i) (eq : (a:ZMod q)^i*(b:ZMod q)^k=(a:ZMod q)^u*(b:ZMod q)^v)
      (neq : i ≠ u ∨ k ≠ v) (ir : i ≤ R) (kr : k ≤ S) (vr : v ≤ S) :
      ∃ e ≤ R, ∃ f ≤ S, (0 < e ∨ 0 < f) ∧
        ((a:ZMod q)^e*(b:ZMod q)^f=1 ∨ (a:ZMod q)^e=(b:ZMod q)^f) := by
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,mul_assoc] at eq
    have step := mul_left_cancel₀ (pow_ne_zero u ha) eq
    rcases le_total v k with h'|h'
    · obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le h'
      rw [pow_add,mul_comm ((b:ZMod q)^v),←mul_assoc] at step
      exact ⟨e,by omega,f,by omega,by omega,Or.inl (mul_right_cancel₀ (pow_ne_zero v hb) (step.trans (one_mul _).symm))⟩
    · obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le h'
      rw [pow_add,mul_comm ((b:ZMod q)^k)] at step
      exact ⟨e,by omega,f,by omega,by omega,Or.inr (mul_right_cancel₀ (pow_ne_zero k hb) step)⟩
  rcases le_total u i with h|h
  · exact reduce h eq ne ir kr vr
  · exact reduce h eq.symm (by omega) ur vr kr

theorem grid_collision {a b q R : ℕ} [Fact q.Prime] (ha : (a:ZMod q) ≠ 0)
    (hb : (b:ZMod q) ≠ 0) (small : jointOrder a b q < (R+1)^2) :
    ∃ i ≤ R, ∃ k ≤ R, ∃ u ≤ R, ∃ v ≤ R, (i ≠ u ∨ k ≠ v) ∧
      (a:ZMod q)^i*(b:ZMod q)^k = (a:ZMod q)^u*(b:ZMod q)^v :=
  rectangle_collision ha hb (by simpa only [pow_two] using small)

theorem grid_relation {a b q R : ℕ} [Fact q.Prime] (ha : (a:ZMod q) ≠ 0)
    (hb : (b:ZMod q) ≠ 0) (small : jointOrder a b q < (R+1)^2) :
    ∃ i ≤ R, ∃ k ≤ R, (0 < i ∨ 0 < k) ∧
      ((a:ZMod q)^i*(b:ZMod q)^k=1 ∨ (a:ZMod q)^i=(b:ZMod q)^k) :=
  rectangle_relation ha hb (by simpa only [pow_two] using small)

#print axioms rectangle_collision
#print axioms rectangle_relation
#print axioms grid_collision
#print axioms grid_relation
end
end CunninghamChain.JonesOrderGrid
