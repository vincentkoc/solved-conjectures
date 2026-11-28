import Green33MixedSlideDistribution
import Green33GrowingCrossDensity

/-! Removing points with a companion in the same quotient fibre. -/
open Finset Green33LayerSlides Green33TailEnergy
open scoped Pointwise
namespace Green33KernelLaw
variable {H C : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
  [AddCommGroup C] [DecidableEq C]

/-- Keep the original points whose quotient fibre is a singleton. -/
def singleCore (π : H →+ C) (T : Finset H) : Finset H :=
  T.filter fun a => ∀ b ∈ T, π b = π a → b = a

theorem core_inj (π : H →+ C) (T : Finset H) : Set.InjOn π (singleCore π T : Set H) := by
  intro a ha b hb eq
  exact (mem_filter.mp hb).2 a (mem_filter.mp ha).1 eq

/-- All discarded points have a nonzero kernel difference to a second
point of the original set. Count ordered pairs at each such difference. -/
theorem discarded_bound (π : H →+ C) (T : Finset H) (D : ℕ)
    (cap : ∀ d : π.ker, d ≠ 0 → diffReps T (d : H) ≤ D) :
    (T \ singleCore π T).card ≤ (Fintype.card π.ker - 1) * D := by
  classical
  let shifts : Finset π.ker := univ.erase 0
  let S (d : π.ker) := T.filter fun a => a + (d : H) ∈ T
  have sub : T \ singleCore π T ⊆ shifts.biUnion S := by
    intro a ha
    obtain ⟨ha,out⟩ := mem_sdiff.mp ha
    have ex : ∃ b ∈ T, π b = π a ∧ b ≠ a := by
      by_contra! no
      exact out (mem_filter.mpr ⟨ha,no⟩)
    obtain ⟨b,hb,eq,ne⟩ := ex
    let d : π.ker := ⟨b-a, by simp [AddMonoidHom.mem_ker,eq]⟩
    have dn : d ≠ 0 := fun e => ne (sub_eq_zero.mp (congrArg Subtype.val e))
    apply mem_biUnion.mpr
    refine ⟨d, mem_erase.mpr ⟨dn,mem_univ _⟩, mem_filter.mpr ⟨ha,?_⟩⟩
    change a+(b-a) ∈ T
    simpa only [show a+(b-a)=b by abel] using hb
  have count (d : π.ker) : (S d).card ≤ diffReps T (d : H) := by
    apply card_le_card_of_injOn (fun a => (a+(d : H),a))
    · intro a ha
      obtain ⟨h,h'⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h',h⟩,by dsimp; abel⟩
    · intro a _ b _ eq
      exact congrArg Prod.snd eq
  calc
    _ ≤ ∑ d ∈ shifts, (S d).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _d ∈ shifts, D := sum_le_sum fun d hd => (count d).trans (cap d (mem_erase.mp hd).1)
    _ = _ := by simp [shifts]
#print axioms core_inj
#print axioms discarded_bound

section Cyclic
variable {m : ℕ+}
open Green33SlideFloor Green33SlideProfile

/-- Number of unordered pairs of distinct occupied quotient labels in a row. -/
def singlesRow (π : H →+ ZMod m) (B : Finset H) (c : ZMod m) : Finset (ZMod m) :=
  (lowerLabels c).filter fun i => (layer π B i).Nonempty ∧ (layer π B (c-i)).Nonempty

omit [Fintype H] [DecidableEq H] in
private theorem layer_subsingle (π : H →+ ZMod m) (B : Finset H) (one : Set.InjOn π B)
    (i : ZMod m) : (layer π B i).card ≤ 1 := by
  apply card_le_one_iff_subsingleton.mpr
  intro a ha b hb
  exact one (mem_filter.mp ha).1 (mem_filter.mp hb).1 ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

theorem cell_single (π : H →+ ZMod m) (B : Finset H) (one : Set.InjOn π B) (c i : ZMod m) :
    cellDensity π B c i = if i ∈ singlesRow π B c then 1/(Fintype.card π.ker : ℝ) else 0 := by
  classical
  by_cases hi : i ∈ lowerLabels c
  · rw [cellDensity,if_pos hi]
    by_cases active : i ∈ singlesRow π B c
    · obtain ⟨ha,hb⟩ := (mem_filter.mp active).2
      have sa := card_le_one.mp (layer_subsingle π B one i)
      have sb := card_le_one.mp (layer_subsingle π B one (c-i))
      obtain ⟨a,ha'⟩ := ha
      obtain ⟨b,hb'⟩ := hb
      have aeq : layer π B i = {a} := singleton_subset_iff.mpr ha' |>.antisymm' (fun _ hx => mem_singleton.mpr (sa _ hx _ ha'))
      have beq : layer π B (c-i) = {b} := singleton_subset_iff.mpr hb' |>.antisymm' (fun _ hx => mem_singleton.mpr (sb _ hx _ hb'))
      simp [active,aeq,beq]
    · have empty : layer π B i = ∅ ∨ layer π B (c-i) = ∅ := by
        by_contra! both
        exact active (mem_filter.mpr ⟨hi,both.1,both.2⟩)
      rcases empty with h|h <;> simp [active,h]
  · have no : i ∉ singlesRow π B c := fun h => hi (mem_filter.mp h).1
    simp [cellDensity,hi,no]

/-- In an injectively projected basis the mixed pairs hitting a fixed
target are independent Bernoulli trials of parameter 1/K. -/
theorem singles_miss (π : H →+ ZMod m) (B : Finset H) (one : Set.InjOn π B) (y : H) :
    ((univ.filter fun h : ZMod m → π.ker => y ∉ crossSet π (displaced π B h)).card : ℝ) /
        (Fintype.card π.ker : ℝ)^m.val =
      (1 - 1/(Fintype.card π.ker : ℝ))^(singlesRow π B (π y)).card := by
  rw [cross_miss]
  simp_rw [cell_single π B one]
  simp only [sub_ite,sub_zero,prod_ite_mem,univ_inter,prod_const]
#print axioms singles_miss

/-- Before any translation, each occupied mixed label pair in an
injectively projected set supplies at most one target in its row. -/
theorem singles_row_capacity (π : H →+ ZMod m) (B : Finset H) (one : Set.InjOn π B) (c : ZMod m) :
    (layer π (crossSet π B) c).card ≤ (singlesRow π B c).card := by
  classical
  let d : ZMod m → π.ker := 0
  have identity : displaced π B d = B := by simp [displaced,d]
  let S (i : ZMod m) := layer π B i + layer π B (c-i)
  have sub : layer π (crossSet π B) c ⊆ (singlesRow π B c).biUnion S := by
    intro y hy
    obtain ⟨hx,cy⟩ := mem_filter.mp hy
    obtain ⟨i,hi,hit⟩ := (ordered_hit π B d y).mp (identity.symm ▸ hx)
    rw [block,if_pos hi] at hit
    have ht := (mem_filter.mp hit).2
    simp only [d,Pi.zero_apply,add_zero,sub_zero,AddSubgroup.coe_zero,cy] at ht
    rw [cy] at hi
    obtain ⟨a,ha,b,hb,_⟩ := mem_add.mp ht
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,⟨a,ha⟩,⟨b,hb⟩⟩,ht⟩
  calc
    _ ≤ ∑ i ∈ singlesRow π B c, (S i).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _i ∈ singlesRow π B c, 1 := by
      apply sum_le_sum
      intro i _
      exact card_add_le.trans ((Nat.mul_le_mul (layer_subsingle π B one i) (layer_subsingle π B one (c-i))).trans_eq (by decide))
    _ = _ := by simp
#print axioms singles_row_capacity

end Cyclic
end Green33KernelLaw
