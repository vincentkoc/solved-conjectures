import Erdos722MarkedDirectionTables
import Erdos722CriticalBlockPairRows

/-! Ordered source-pair counts for a partial Steiner family. The single-point
and global estimates have compatible leading coefficients. -/
namespace Erdos722.CriticalOrbitPacking
open Finset Equiv HigherRegularPacking OddRegularPoisson
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X] [Fintype X]

def pairs (F D : Finset (Finset X)) (t : ℕ) : Finset (Mark X) :=
  F.biUnion (fun A => (D.filter (fun B => (B∩A).card=t)).image (fun B => (A,B)))

def diagonal (D : Finset (Finset X)) : Finset (Mark X) := D.image (fun U => (U,U))

def degrees (D : Finset (Finset X)) (x : X) := D.filter (fun U => x∈U)

omit [Fintype X] in
theorem mem_pairs (F D : Finset (Finset X)) (t : ℕ) (A B : Finset X) :
    (A,B)∈pairs F D t ↔ A∈F ∧ B∈D ∧ (B∩A).card=t := by simp [pairs,and_assoc]

omit [Fintype X] in
theorem pair_count {F D : Finset (Finset X)} {t V : ℕ}
    (h : ∀ A∈F,(D.filter (fun B => (B∩A).card=t)).card≤V) :
    (pairs F D t).card≤F.card*V := by
  calc
    _ ≤ ∑ A∈F,((D.filter (fun B => (B∩A).card=t)).image (fun B => (A,B))).card := card_biUnion_le
    _ ≤ ∑ _A∈F,V := sum_le_sum (fun A ha => card_image_le.trans (h A ha))
    _ = _ := by simp

omit [Fintype X] in
theorem pair_point_count {D : Finset (Finset X)} {t V : ℕ} (x : X)
    (h : ∀ A∈D,(D.filter (fun B => (B∩A).card=t)).card≤V) :
    (through (pairs D D t) x).card≤2*(degrees D x).card*V := by
  let F := pairs (degrees D x) D t
  have cover : through (pairs D D t) x ⊆ F ∪ F.image Prod.swap := by
    rintro ⟨A,B⟩ hz
    obtain ⟨inside,hx⟩ := mem_filter.mp hz
    obtain ⟨ha,hb,ht⟩ := (mem_pairs ..).mp inside
    rcases mem_union.mp hx with ax|bx
    · exact mem_union_left _ ((mem_pairs ..).mpr ⟨mem_filter.mpr ⟨ha,ax⟩,hb,ht⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(B,A),(mem_pairs ..).mpr
        ⟨mem_filter.mpr ⟨hb,bx⟩,ha,by rwa [inter_comm]⟩,rfl⟩)
  have b : F.card≤(degrees D x).card*V := pair_count (fun A ha => h A (mem_filter.mp ha).1)
  exact (card_le_card cover).trans ((card_union_le ..).trans
    ((Nat.add_le_add b (card_image_le.trans b)).trans_eq (by ring)))

omit [Fintype X] in
theorem diagonal_count (D : Finset (Finset X)) : (diagonal D).card≤D.card := card_image_le

omit [Fintype X] in
theorem diagonal_point (D : Finset (Finset X)) (x : X) :
    (through (diagonal D) x).card≤(degrees D x).card := by
  apply le_trans _ (diagonal_count (degrees D x))
  apply card_le_card
  intro z hz
  obtain ⟨hm,hx⟩ := mem_filter.mp hz
  obtain ⟨U,hU,rfl⟩ := mem_image.mp hm
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hU,by simpa [support] using hx⟩)

def capacity (v k r : ℕ) : ℝ := (v.choose r:ℝ)/k.choose r

theorem sharp_capacity {r k : ℕ} (hr : 1≤r) (rk : r≤k) (D : Finset (Finset X))
    (u : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) :
    (D.card:ℝ)≤capacity (Fintype.card X) k r ∧
      ∀ x : X,(Fintype.card X:ℝ)*(degrees D x).card≤k*capacity (Fintype.card X) k r := by
  let v := Fintype.card X
  have bp : (0:ℝ)<k.choose r := by exact_mod_cast Nat.choose_pos rk
  have allD := star_rank_count D u thin ∅ (card_empty (α:=X)) (Nat.zero_le r)
  have cnt : D.card*k.choose r≤v.choose r := by simpa [HigherRegularPacking.star,v] using allD
  refine ⟨(le_div_iff₀ bp).mpr (by exact_mod_cast cnt),?_⟩
  intro x
  have link := star_rank_count D u thin {x} (card_singleton x) hr
  have deg : (degrees D x).card*(k-1).choose (r-1)≤(v-1).choose (r-1) := by
    simpa [degrees,HigherRegularPacking.star,v] using link
  have id (n : ℕ) : n.choose r*r=n*(n-1).choose (r-1) := by
    simpa using (Nat.choose_mul (n:=n) (k:=r) (s:=1) hr)
  have scaled : v*(degrees D x).card*k.choose r*r≤k*v.choose r*r := by
    calc
      _ = k*(v*((degrees D x).card*(k-1).choose (r-1))) := by rw [mul_assoc _ (k.choose r) r,id];ring
      _ ≤ k*(v*((v-1).choose (r-1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ deg)
      _ = _ := by rw [←id];ring
  have base : v*(degrees D x).card*k.choose r≤k*v.choose r :=
    Nat.le_of_mul_le_mul_right scaled (by omega)
  rw [capacity,←mul_div_assoc,le_div_iff₀ bp]
  exact_mod_cast base

theorem middle_neighbours {r k t : ℕ} (rk : r≤k) (D : Finset (Finset X))
    (u : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) :
    ∀ A∈D,(D.filter (fun B => (B∩A).card=t)).card≤2^k*(Fintype.card X)^(r-t) := by
  intro A ha
  have cnt := exposed_block_count D u thin rk A t
  rw [u A ha] at cnt
  exact cnt.trans (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow ..))

#print axioms pair_count
#print axioms pair_point_count
#print axioms diagonal_point
#print axioms sharp_capacity
#print axioms middle_neighbours
end
end Erdos722.CriticalOrbitPacking
