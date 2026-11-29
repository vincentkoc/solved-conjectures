import Green33TernaryCoefficientSpectrum
import Green33CyclicRowCriterion

/-! For one omitted ternary class the finite real-profile benchmark is
attainable asymptotically by ordinary bases exactly when Green 33 holds. -/
namespace Green33DiagonalLift
open Finset Filter Green33ForcedLift
open scoped Pointwise

/-- For these quotient supports every diagonal row consists of its one
ordered pair. The full real feasible region is a coordinatewise bound. -/
theorem diagonal_profile_iff (M:ℕ+) (S:Finset (ZMod M)) (cover:S+S=univ)
    (isolated:isolatedDoubles S) (w:S→ℝ) :
    Green33CycleProfiles.Feasible (Green33ForcedCycles.sumRows (fun i:S=>(i:ZMod M))) w ↔
      ∀ i,Real.sqrt 2≤w i := by
  let ℓ (i:S) : ZMod M := i
  have root : Real.sqrt 2 * Real.sqrt 2=2 := Real.mul_self_sqrt (by norm_num)
  constructor
  · intro fit i
    have single : Green33ForcedCycles.sumRows ℓ (ℓ i+ℓ i)={(i,i)} := by
      ext p
      simp only [Green33ForcedCycles.sumRows,mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · intro e
        obtain h|h:=isolated i i.property p.1 p.1.property p.2 p.2.property e <;>
          exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
      · rintro rfl
        rfl
    have h:=fit.2 (ℓ i+ℓ i)
    change 2≤∑ p∈Green33ForcedCycles.sumRows ℓ (ℓ i+ℓ i),w p.1*w p.2 at h
    rw [single,sum_singleton] at h
    exact Real.sqrt_le_iff.mpr ⟨fit.1 i,by simpa only [sq] using h⟩
  · intro lower
    have nonneg (i) : 0≤w i := (Real.sqrt_nonneg _).trans (lower i)
    refine ⟨nonneg,fun z=>?_⟩
    obtain ⟨a,ha,b,hb,ab⟩:=mem_add.mp (show z∈S+S by rw [cover];exact mem_univ _)
    let i:S:=⟨a,ha⟩
    let j:S:=⟨b,hb⟩
    have pair : (i,j)∈Green33ForcedCycles.sumRows ℓ z := mem_filter.mpr ⟨mem_univ _,ab⟩
    calc
      _ = Real.sqrt 2*Real.sqrt 2 := root.symm
      _ ≤ w i*w j := mul_le_mul (lower i) (lower j) (Real.sqrt_nonneg _) (nonneg i)
      _ ≤ _ := single_le_sum (f:=fun q:S×S=>w q.1*w q.2)
        (fun q _=>mul_nonneg (nonneg q.1) (nonneg q.2)) pair

theorem diagonal_profile_minimum (M:ℕ+) (S:Finset (ZMod M)) (cover:S+S=univ)
    (isolated:isolatedDoubles S) :
    IsLeast {v:ℝ | ∃ w:S→ℝ,Green33CycleProfiles.Feasible
      (Green33ForcedCycles.sumRows (fun i:S=>(i:ZMod M))) w ∧ ∑ i,w i=v}
      ((S.card:ℝ)*Real.sqrt 2) := by
  constructor
  · refine ⟨fun _=>Real.sqrt 2,(diagonal_profile_iff M S cover isolated _).mpr (fun _=>le_rfl),?_⟩
    simp
  · rintro v ⟨w,fit,rfl⟩
    have bound:=(diagonal_profile_iff M S cover isolated w).mp fit
    simpa using (sum_le_sum (s:=(univ:Finset S)) (fun i _=>bound i))

#print axioms diagonal_profile_iff
#print axioms diagonal_profile_minimum

theorem ternary_profile_attainment (c : ZMod 3) :
    Green33StrictReduction.OrdinaryLimit ↔
      ∀ ε:ℝ,0<ε → ∃ᶠ n:ℕ+ in atTop,∃ A:Finset (ZMod (3*n.val)),
        A+A=univ ∧ (∀ x∈A,reduction 3 n x≠c) ∧
          |(A.card:ℝ)/Real.sqrt (3*n.val:ℝ)-Real.sqrt (8/3)|<ε := by
  let S:Finset (ZMod 3):=univ.erase c
  have all : ∀ a:ZMod 3,let T:Finset (ZMod 3):=univ.erase a
      T+T=univ ∧ isolatedDoubles T ∧ T.card=2 := by
    unfold isolatedDoubles forced
    decide +kernel
  obtain ⟨cover,iso,size⟩:=all c
  have factor : ((S.card:ℝ)/Real.sqrt (3:ℕ+))*Real.sqrt 2=Real.sqrt (8/3) := by
    change (S.card:ℝ)/Real.sqrt (3:ℝ)*Real.sqrt 2=Real.sqrt (8/3)
    rw [show S.card=2 from size]
    norm_num only [Nat.cast_ofNat]
    rw [Real.sqrt_div (by norm_num)]
    have root : Real.sqrt 8=2*Real.sqrt 2 := by
      rw [show (8:ℝ)=4*2 by norm_num,Real.sqrt_mul (by norm_num)]
      norm_num
    rw [root]
    ring
  have eq:=green_iff_masked (3:ℕ+) S cover iso
  have goal : Green33StrictReduction.OrdinaryLimit ↔ maskedCoefficient 3 S (Real.sqrt (8/3)) :=
    eq.trans (congrArg (maskedCoefficient 3 S) factor).to_iff
  have support {n:ℕ+} (A:Finset (ZMod (3*n.val))) :
      (∀ x∈A,reduction 3 n x∈S) ↔ (∀ x∈A,reduction 3 n x≠c) :=
    ⟨fun h x hx=>(mem_erase.mp (h x hx)).1,fun h x hx=>mem_erase.mpr ⟨h x hx,mem_univ _⟩⟩
  apply goal.trans
  constructor <;> intro h ε ep
  · apply (h ε ep).mono
    rintro n ⟨A,full,mask,near⟩
    exact ⟨A,full,(support A).mp mask,near⟩
  · apply (h ε ep).mono
    rintro n ⟨A,full,hole,near⟩
    exact ⟨A,full,(support A).mpr hole,near⟩

/-- Two kernel bases need not cover the mixed quotient row. -/
theorem mixed_row_example :
    let X:Finset (ZMod 8):={0,1,2,5}
    let Y:Finset (ZMod 8):={0,1,3,4}
    X+X=univ ∧ Y+Y=univ ∧ X+Y=univ.erase 7 := by decide +kernel

#print axioms mixed_row_example
#print axioms ternary_profile_attainment
end Green33DiagonalLift
