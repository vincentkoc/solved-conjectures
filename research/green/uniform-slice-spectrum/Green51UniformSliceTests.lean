import Green51JointSliceCoefficients

/-! # Integrating arbitrary representation tests on a fixed-size slice -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers
namespace Green51UniformSliceSpectrum
open scoped Classical Pointwise

noncomputable def slice (n s : ℕ) : Finset (Finset (Cube n)) :=
  (univ : Finset (Cube n)).powersetCard s

theorem slice_card (n s : ℕ) : (slice n s).card=(Fintype.card (Cube n)).choose s := by simp [slice]

noncomputable def pair_tests (N s : ℕ) (f : ℕ→ℕ→ℝ) : ℝ :=
  ∑ p ∈ (range (s+1))×ˢ(range (s+1)),
    ((slice_polynomial N).coeff (s,p.1,p.2):ℝ)*f p.1 p.2

theorem test_sum {n : ℕ} {a b : Cube n} (ha : a≠0) (hb : b≠0) (ne : a≠b) (s : ℕ) (f : ℕ→ℕ→ℝ) :
    (∑ A∈slice n s, f (representatives A a).card (representatives A b).card)=
      pair_tests (Fintype.card (Cube n)) s f := by
  classical
  let h (A : Finset (Cube n)) := ((representatives A a).card,(representatives A b).card)
  let box := range (s+1)×ˢrange (s+1)
  have maps (A : Finset (Cube n)) (hm : A∈slice n s) : h A∈box := by
    have eq := (mem_powersetCard.mp hm).2
    have bound (z : Cube n) : (representatives A z).card≤ s :=
      eq ▸ card_le_card (filter_subset _ _)
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bound a)),
      mem_range.mpr (Nat.lt_succ_of_le (bound b))⟩
  have sums := sum_fiberwise_of_maps_to' (s:=slice n s) (t:=box) (g:=h) maps (Function.uncurry f)
  change (∑ A∈slice n s, Function.uncurry f (h A))=_
  rw [←sums]
  apply sum_congr rfl
  intro p _
  have set_eq : (slice n s).filter (fun A => h A=p)=
      univ.filter (fun A : Finset (Cube n) => A.card=s ∧ (representatives A a).card=p.1 ∧ (representatives A b).card=p.2) := by
    ext A
    simp [slice,h,Prod.ext_iff,and_assoc]
  rw [sum_const,set_eq,nsmul_eq_mul]
  change (slice_count a b s p.1 p.2:ℝ)*_=_
  rw [joint_count ha hb ne]
  rfl

theorem other_direction {n : ℕ} (large : 3≤Fintype.card (Cube n)) {a : Cube n} (ha : a≠0) :
    ∃ b : Cube n, b≠0 ∧ a≠b := by
  classical
  let S := (univ : Finset (Cube n)).erase 0
  have mem : a∈S := mem_erase.mpr ⟨ha,mem_univ _⟩
  have count : 0<(S.erase a).card := by
    rw [card_erase_of_mem mem]
    simp only [S,card_erase_of_mem (mem_univ _),card_univ]
    omega
  obtain ⟨b,hb⟩ := card_pos.mp count
  exact ⟨b,(mem_erase.mp (mem_of_mem_erase hb)).1,(ne_of_mem_erase hb).symm⟩

end Green51UniformSliceSpectrum

#print axioms Green51UniformSliceSpectrum.slice
#print axioms Green51UniformSliceSpectrum.slice_card
#print axioms Green51UniformSliceSpectrum.pair_tests
#print axioms Green51UniformSliceSpectrum.test_sum
#print axioms Green51UniformSliceSpectrum.other_direction
