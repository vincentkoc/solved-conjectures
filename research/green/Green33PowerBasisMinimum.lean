import Green33PowerSeedTransfer
import Mathlib.Order.Lattice.Nat

/-! # Minimum multiple basis sizes in Cartesian powers -/

namespace Green33PowerBasisMinimum

open Finset Filter Green33PowerSlopes Green33MultiplicityGraphLift Green33PowerPatch
  Green33PowerSeedTransfer

variable {H G : Type*} [AddCommGroup H] [DecidableEq H] [Fintype H]
  [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- Minimum size among signed multiple bases. The infimum of the empty set in
the naturals is zero; once the group order reaches `g` the full group qualifies. -/
noncomputable def minimum (H : Type*) [AddCommGroup H] [DecidableEq H] (d : Bool) (g : ℕ) : ℕ :=
  sInf {n | ∃ S : Finset H, Basis d g S ∧ S.card = n}

omit [Fintype H] in
lemma minimum_le {d : Bool} {g : ℕ} {S : Finset H} (h : Basis d g S) :
    minimum H d g ≤ S.card := Nat.sInf_le ⟨S,h,rfl⟩

lemma full_basis (d : Bool) {g : ℕ} (hg : g ≤ Fintype.card H) : Basis d g (univ : Finset H) := by
  intro h
  apply hg.trans
  rw [← card_univ]
  apply card_le_card_of_injOn (fun a : H => (h-sign d a,a))
  · intro a _
    exact mem_pairs.mpr ⟨mem_univ _,mem_univ _,sub_add_cancel _ _⟩
  · intro a _ b _ hh
    exact congrArg Prod.snd hh

theorem exists_minimum (d : Bool) {g : ℕ} (hg : g ≤ Fintype.card H) :
    ∃ S : Finset H, Basis d g S ∧ S.card = minimum H d g := by
  exact Nat.sInf_mem (s := {n | ∃ S : Finset H, Basis d g S ∧ S.card = n})
    ⟨_,univ,full_basis d hg,rfl⟩

omit [Fintype H] [Fintype G] in
theorem minimum_equiv (e : H ≃+ G) (d : Bool) (g : ℕ) : minimum H d g = minimum G d g := by
  unfold minimum
  congr 1
  ext n
  constructor
  · rintro ⟨S,hS,rfl⟩
    exact ⟨_,transport_basis d hS e,card_map _⟩
  · rintro ⟨S,hS,rfl⟩
    exact ⟨_,transport_basis d hS e.symm,card_map _⟩

/-- The two equal blocks let a threshold theorem apply to every later stage. -/
abbrev Tower (H G : Type*) (n : ℕ) := H × Power G n × Power G n

def advance (H G : Type*) [AddCommGroup H] [AddCommGroup G] (n m : ℕ) :
    (Tower H G n × Power G m × Power G m) ≃+ Tower H G (n+m) where
  toFun z := (z.1.1,(splitPower G n m).symm (z.1.2.1,z.2.1),
    (splitPower G n m).symm (z.1.2.2,z.2.2))
  invFun z := ((z.1,((splitPower G n m) z.2.1).1,((splitPower G n m) z.2.2).1),
    ((splitPower G n m) z.2.1).2,((splitPower G n m) z.2.2).2)
  left_inv := by rintro ⟨⟨a,x,y⟩,u,v⟩; simp
  right_inv := by rintro ⟨a,x,y⟩; simp
  map_add' := by
    rintro ⟨⟨a,x,y⟩,u,v⟩ ⟨⟨b,z,w⟩,s,t⟩
    exact Prod.ext rfl (Prod.ext (map_add _ (x,u) (z,s)) (map_add _ (y,v) (w,t)))

omit [DecidableEq H] [AddCommGroup G] [DecidableEq G] in
theorem tower_large (hG : 1 < Fintype.card G) (g n : ℕ) (hn : g ≤ n) :
    g ≤ Fintype.card (Tower H G n) := by
  have hg : 1 ≤ Fintype.card H := Fintype.card_pos
  have hQ := Nat.lt_pow_self (n := n) hG
  have hq : 0 < Fintype.card G ^ n := pow_pos (by omega) _
  simp only [Tower,Power,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  calc
    g ≤ Fintype.card G ^ n := by omega
    _ ≤ Fintype.card G ^ n * Fintype.card G ^ n := Nat.le_mul_of_pos_right _ hq
    _ ≤ Fintype.card H * _ := Nat.le_mul_of_pos_left _ hg

/-- A seed size at stage `n` bounds the minimum at every sufficiently large
later stage. The extra diagonal cost is at most one patch per seed element. -/
theorem transfer (H G : Type*) [AddCommGroup H] [DecidableEq H] [Fintype H]
    [AddCommGroup G] [DecidableEq G] [Fintype G] (hG : 1 < Fintype.card G)
    (d : Bool) (g n j : ℕ) (hn : g ≤ n) :
    ∀ᶠ m in atTop, minimum (Tower H G (n+m)) d g ≤
      minimum (Tower H G n) d g * Fintype.card G ^ m + Fintype.card G ^ (m+j) +
        minimum (Tower H G n) d g * (g * Fintype.card G ^ (m-j)) := by
  obtain ⟨S,hS,hnS⟩ := exists_minimum d (tower_large (H := H) hG g n hn)
  let E := S.image (fun a => a + sign d a)
  have hcard : E.card ≤ S.card := card_image_le
  filter_upwards [eventually_lift G hG d S E hS (fun a ha => mem_image_of_mem _ ha) j]
    with m hm
  obtain ⟨B,hB,hc⟩ := hm
  rw [← minimum_equiv (advance H G n m) d g, ← hnS]
  exact (minimum_le hB).trans (hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcard) _))

#print axioms Green33PowerBasisMinimum.minimum
#print axioms Green33PowerBasisMinimum.minimum_le
#print axioms Green33PowerBasisMinimum.full_basis
#print axioms Green33PowerBasisMinimum.exists_minimum
#print axioms Green33PowerBasisMinimum.minimum_equiv
#print axioms Green33PowerBasisMinimum.advance
#print axioms Green33PowerBasisMinimum.tower_large
#print axioms Green33PowerBasisMinimum.transfer

end Green33PowerBasisMinimum
