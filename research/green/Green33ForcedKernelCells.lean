import Green33KernelSingletons
open Finset Green33LayerSlides
open scoped Pointwise
namespace Green33RobustKernel

/-- A target survives every tuple of shifts exactly when one unordered
label pair hits it under all shifts allowed to that pair. At a fixed
label the two shifts are the same. -/
theorem forced_block {C G : Type*} [Fintype C] [DecidableEq C] [AddCommMonoid G]
    (mate : C → C) (inv : Function.Involutive mate) (P : C → G → Prop)
    (symm : ∀ i t, P (mate i) t ↔ P i t) :
    (∀ h : C → G, ∃ i, P i (h i+h (mate i))) ↔
      ∃ i, ∀ t, P i (if mate i=i then t+t else t) := by
  classical
  constructor
  · intro all
    by_contra! none
    choose g bad using none
    let rank := Fintype.equivFin C
    let h (i : C) := if rank i ≤ rank (mate i) then g i else 0
    obtain ⟨i,hit⟩ := all h
    rcases lt_trichotomy (rank i) (rank (mate i)) with lo|eq|hi
    · have ne : mate i ≠ i := fun e => lo.ne (congrArg rank e.symm)
      have nlo : ¬rank (mate i) ≤ rank (mate (mate i)) := by rw [inv i]; exact not_le.mpr lo
      have impossible := bad i
      rw [if_neg ne] at impossible
      simp only [h,if_pos lo.le,if_neg nlo,add_zero] at hit
      exact impossible hit
    · have fixed := (rank.injective eq).symm
      have impossible := bad i
      rw [if_pos fixed] at impossible
      apply impossible
      simpa [h,fixed] using hit
    · have back : rank (mate i) ≤ rank (mate (mate i)) := by rw [inv i]; exact hi.le
      have distinct : mate (mate i) ≠ mate i := by rw [inv i]; exact fun e => hi.ne (congrArg rank e.symm)
      have impossible := bad (mate i)
      rw [if_neg distinct] at impossible
      simp only [h,if_neg (not_le.mpr hi),if_pos back,zero_add] at hit
      exact impossible ((symm i _).mpr hit)
  · rintro ⟨i,forces⟩ h
    refine ⟨i,?_⟩
    by_cases fixed : mate i=i
    · simpa only [fixed,if_true] using forces (h i)
    · simpa only [if_neg fixed] using forces (h i+h (mate i))
#print axioms forced_block

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ+}

omit [Fintype H] in
theorem robust_at (π : H →+ ZMod m) (T : Finset H) (y : H) :
    (∀ h, y ∈ displaced π T h + displaced π T h) ↔
      ∃ i : ZMod m, ∀ t : π.ker,
        y - ((if π y-i=i then t+t else t : π.ker) : H) ∈
          layer π T i + layer π T (π y-i) := by
  let f (i : ZMod m) := π y-i
  let P (i : ZMod m) (t : π.ker) := y-(t : H) ∈ layer π T i + layer π T (f i)
  have inv : Function.Involutive f := fun i => sub_sub_cancel _ _
  have symm (i : ZMod m) (t : π.ker) : P (f i) t ↔ P i t := by
    dsimp only [P]
    rw [inv i,add_comm]
  have eq (h : ZMod m → π.ker) : y ∈ displaced π T h + displaced π T h ↔ ∃ i, P i (h i+h (f i)) := by
    have e := displaced_sum π T h y (0 : π.ker)
    simp only [AddSubgroup.coe_zero,add_zero,zero_sub,AddSubgroup.coe_neg,←sub_eq_add_neg] at e
    rw [e]
    constructor
    · rintro ⟨i,j,ij,hit⟩
      have eq : f i=j := by dsimp [f];rw [←ij];abel
      exact ⟨i,by simpa only [P,eq] using hit⟩
    · rintro ⟨i,hit⟩
      exact ⟨i,f i,by dsimp [f]; abel,hit⟩
  exact (forall_congr' eq).trans (forced_block f inv P symm)
#print axioms robust_at

theorem forced_capacity (π : H →+ ZMod m) (T : Finset H) (y : H)
    (all : ∀ h, y ∈ displaced π T h + displaced π T h) :
    (∃ i : ZMod m, π y-i ≠ i ∧ Fintype.card π.ker ≤
        (layer π T i).card * (layer π T (π y-i)).card) ∨
    ∃ i : ZMod m, i+i=π y ∧ ∀ t : π.ker,
      y-((t+t : π.ker) : H) ∈ layer π T i + layer π T i := by
  obtain ⟨i,forced⟩ := (robust_at π T y).mp all
  by_cases fixed : π y-i=i
  · right
    have row : i+i=π y := by linear_combination (norm := abel) -fixed
    exact ⟨i,row,fun t => by simpa [fixed] using forced t⟩
  · left
    have full : rowSupport π T y i (π y-i)=univ := by
      apply eq_univ_of_forall
      intro z
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simpa only [if_neg fixed,AddSubgroup.coe_neg,sub_neg_eq_add] using forced (-z)
    have sz := rowSupport_card π T y i (π y-i) (by abel)
    rw [full,card_univ] at sz
    exact ⟨i,fixed,sz.le.trans card_add_le⟩
#print axioms forced_capacity

open Green33SlideFloor Green33SlideProfile Green33KernelLaw

/-- When no mixed pair fills the row, R occupied mixed pairs leave a
fixed target unrepresented by them with probability at least K^(-R). -/
theorem miss_if_no_full_cell (π : H →+ ZMod m) (T : Finset H) (y : H) (R : ℕ)
    (no : ∀ i ∈ lowerLabels (π y), (layer π T i+layer π T (π y-i)).card < Fintype.card π.ker)
    (few : (singlesRow π T (π y)).card ≤ R) :
    (1 / (Fintype.card π.ker : ℝ))^R ≤
      ((univ.filter fun h : ZMod m → π.ker => y ∉ crossSet π (displaced π T h)).card : ℝ) /
        (Fintype.card π.ker : ℝ)^m.val := by
  classical
  let K : ℝ := Fintype.card π.ker
  let S := singlesRow π T (π y)
  have kp : 0 < K := by dsimp [K]; positivity
  have k1 : (1 : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty π.ker)
  have beta (i : ZMod m) : (if i ∈ S then 1/K else 1) ≤ 1 - cellDensity π T (π y) i := by
    by_cases active : i ∈ S
    · have lo := (mem_filter.mp active).1
      have cap : ((layer π T i+layer π T (π y-i)).card : ℝ)+1 ≤ K := by dsimp only [K]; exact_mod_cast Nat.succ_le_of_lt (no i lo)
      rw [if_pos active,cellDensity,if_pos lo]
      change 1/K ≤ 1-_/K
      field_simp [kp.ne']
      linarith
    · rw [if_neg active]
      by_cases lo : i ∈ lowerLabels (π y)
      · have empty : layer π T i=∅ ∨ layer π T (π y-i)=∅ := by
          by_contra! both
          exact active (mem_filter.mpr ⟨lo,both.1,both.2⟩)
        rcases empty with e|e <;> simp [cellDensity,lo,e]
      · simp [cellDensity,lo]
  calc
    _ ≤ (1/K)^S.card := pow_le_pow_of_le_one (by positivity) ((div_le_one kp).mpr k1) few
    _ = ∏ i : ZMod m, (if i ∈ S then 1/K else 1) := by simp only [prod_ite_mem,univ_inter,prod_const]
    _ ≤ ∏ i : ZMod m, (1-cellDensity π T (π y) i) := prod_le_prod (fun i _ => by split <;> positivity) (fun i _ => beta i)
    _ = _ := (cross_miss π T y).symm
#print axioms miss_if_no_full_cell


/-- Optimizing the number of pairs involving a two-element layer
at kernel order two, with the exact stability deficit. -/
theorem double_slot_identity (a d : ℝ) :
    (a+2*d)^2 - 6*(a*d+d^2/2) = (a-d)^2 := by ring

/-- At order three a mixed pair can fill a row only if it involves
a full layer or two layers of size two. The deficit controls the
numbers of singleton and full layers simultaneously. -/
theorem triple_slot_identity (a b c : ℝ) :
    (a+2*b+3*c)^2 - 8*(a*c+(b+c)^2/2) =
      (a-c)^2+4*c^2+4*b*(a+c) := by ring

end Green33RobustKernel
