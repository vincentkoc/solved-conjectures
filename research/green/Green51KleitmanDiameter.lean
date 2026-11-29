import Green51KleitmanOperator

/-! # Kleitman’s diametric theorem for the binary cube -/

open Finset Green53Threshold Green53FoldedCube
open scoped Classical
namespace Green51DiametricSpectrum

/-- Kleitman's even-diameter bound on an arbitrary binary family. -/
theorem even_count {n r : ℕ} (hr : 2 * r < n) (A : Finset (BinaryCube n))
    (diam : ∀ x ∈ A, ∀ y ∈ A, hammingDist x y ≤ 2 * r) :
    A.card ≤ ∑ i ∈ range (r + 1), n.choose i := by
  classical
  let d := n - 2 * r - 1
  have hn : n = 2 * r + d + 1 := by dsimp [d]; omega
  let pos := univ.filter (fun S : Finset (Fin n) => 0 < weight r d S.card)
  have nullform (f : BinaryCube n → ℝ) (out : ∀ x ∉ A, f x = 0) :
      (∑ x, f x * operator n r d f x) = 0 := by
    apply sum_eq_zero
    intro x _
    by_cases hx : x ∈ A
    · apply mul_eq_zero_of_right
      apply operator_local
      intro y hy
      apply out
      intro mem
      have both := diam _ hx _ mem
      have total := antipodal_dist x y
      omega
    · rw [out _ hx, zero_mul]
  have lower := inertia_bound (I:=pos) A (operator n r d) (fun S => character S.val)
    (Fintype.card (BinaryCube n)) (by positivity) (fun S => weight r d S.val.card)
    (fun S => (mem_filter.mp S.property).2)
    (fun S T => by simpa only [Subtype.coe_inj] using orthogonal S.val T.val)
    (fun S => operator_character n r d S.val) nullform
  have common : Fintype.card (Finset (Fin n)) = Fintype.card (BinaryCube n) := by
    simp [BinaryCube, Fintype.card_pi]
  have bad : posᶜ = univ.filter (fun S : Finset (Fin n) => weight r d S.card ≤ 0) := by
    ext S; simp [pos, not_lt]
  have upper : (univ.filter (fun S : Finset (Fin n) => weight r d S.card ≤ 0)).card ≤
      ∑ i ∈ range (r + 1), n.choose i := by
    convert nonpositive_count r d using 0 <;> rw [←hn]
  rw [←bad, card_compl, common] at upper
  rw [Fintype.card_coe, card_compl] at lower
  have hc := A.card_le_univ
  omega

def parity {n : ℕ} (x : BinaryCube n) : ZMod 2 := ∑ i, x i

theorem distance_parity {n : ℕ} (x y : BinaryCube n) :
    (hammingDist x y : ZMod 2) = parity x + parity y := by
  rw [hammingDist, card_filter, Nat.cast_sum, parity, parity, ←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  exact (show ∀ a b : ZMod 2, ((if a ≠ b then 1 else 0 : ℕ) : ZMod 2) = a + b by decide) _ _

/-- Splitting by parity and puncturing gives the sharp odd-diameter bound. -/
theorem odd_count {n r : ℕ} (hr : 2 * r + 1 < n + 1) (A : Finset (BinaryCube (n + 1)))
    (diam : ∀ x ∈ A, ∀ y ∈ A, hammingDist x y ≤ 2 * r + 1) :
    A.card ≤ 2*∑ i ∈ range (r + 1), n.choose i := by
  classical
  let B (b : ZMod 2) := A.filter (fun x => parity x = b)
  have split (x : BinaryCube (n + 1)) : parity x = x 0 + parity (Fin.tail x) := by
    simp [parity, Fin.sum_univ_succ, Fin.tail]
  have puncture (x y : BinaryCube (n + 1)) :
      hammingDist x y = (if x 0 ≠ y 0 then 1 else 0) + hammingDist (Fin.tail x) (Fin.tail y) := by
    change hammingDist x y = _ + hammingDist (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ)
    simp [hammingDist, card_filter, Fin.sum_univ_succ]
  have bound (b : ZMod 2) : (B b).card ≤ ∑ i ∈ range (r + 1), n.choose i := by
    have inj : (B b : Set (BinaryCube (n + 1))).InjOn Fin.tail := by
      intro x hx y hy tails
      have eq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      rw [split x, split y, tails] at eq
      have head := add_right_cancel eq
      rw [←Fin.cons_self_tail x, ←Fin.cons_self_tail y, head, tails]
    rw [←card_image_of_injOn inj]
    apply even_count (by omega)
    intro u hu v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    have zero : (hammingDist x y : ZMod 2) = 0 := by
      rw [distance_parity, (mem_filter.mp hx).2, (mem_filter.mp hy).2]
      exact (show ∀ a : ZMod 2, a + a = 0 by decide) _
    have dvd := (ZMod.natCast_eq_zero_iff _ _).mp zero
    have dt := diam x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
    have cut := puncture x y
    omega
  have partition : A.card = (B 0).card + (B 1).card := by
    have eq : B 0 ∪ B 1 = A := by
      ext x
      rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (parity x) with h|h <;> simp [B, h]
    have dis : Disjoint (B 0) (B 1) := by
      rw [disjoint_left]
      intro x hx hy
      have h := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
      exact zero_ne_one h
    rw [←eq, card_union_of_disjoint dis]
  have h0 := bound 0
  have h1 := bound 1
  omega

end Green51DiametricSpectrum

#print axioms Green51DiametricSpectrum.even_count
#print axioms Green51DiametricSpectrum.parity
#print axioms Green51DiametricSpectrum.distance_parity
#print axioms Green51DiametricSpectrum.odd_count
