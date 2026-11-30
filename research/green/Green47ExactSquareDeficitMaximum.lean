import Green47PrimeDeficitRealization
import Green47OptimalOutlierPatterns

/-! Exact maximum number of global nonsquares under the eventual local
half-residue cap and a uniform bound on missing nonzero square classes. -/

namespace Green47ExactSquareDeficitMaximum

open Finset Filter Green47SparseSquareCompletion Green47AffineQuadraticOutliers
  Green47LocalSquareDeficit Green47ProgressionDeficits Green47BinaryAnticodeLength
  Green47OptimalOutlierPatterns Green47PrimeDeficitRealization

def deficitBound (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ pp : p.Prime,
    ((@squares p ⟨pp.ne_zero⟩) \ @allCells A p ⟨pp.ne_zero⟩).card ≤ h

theorem ordinary_cells (A : Set ℕ) (p : ℕ) [NeZero p] :
    footprint (labels 1 0 A) p=allCells A p := by
  ext x
  rw [mem_footprint,mem_all]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨a,ha,by simp⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨1*(a:ℤ)+0,⟨a,ha,rfl⟩,by simp⟩

theorem upper (A : Set ℕ) (h : ℕ) (cap : localCondition A) (budget : deficitBound A h) :
    {a∈A | ¬IsSquare a}.Finite ∧ {a∈A | ¬IsSquare a}.ncard ≤ capacity (h+1) := by
  have small : meets (labels 1 0 A) h := by
    apply meets_of_eventually
    filter_upwards [budget] with p ok pp
    let : NeZero p := ⟨pp.ne_zero⟩
    simpa only [missing,ordinary_cells] using ok pp
  obtain ⟨_,fin,sz⟩ := explicit A cap (u := 1) (by decide) 0 h small
  have rep (a : ℕ) : (∃ z : ℤ, (a:ℚ)=(model 1 0).eval (z:ℚ)) ↔ IsSquare a := by
    rw [represented (by decide : (1:ℤ)≠0)]; simp [Int.isSquare_natCast_iff]
  simp only [rep] at fin sz
  exact ⟨fin,by have := binary_formula (h+1); omega⟩

theorem sharp (h : ℕ) (g : ℕ → ℕ) (grow : Monotone g) :
    ∃ A : Set ℕ, localCondition A ∧ deficitBound A h ∧
      {a∈A | ¬IsSquare a}.Finite ∧ {a∈A | ¬IsSquare a}.ncard=capacity (h+1) ∧
      ∀ n, (A ∩ Set.Iic (g n)).ncard ≤ capacity (h+1)+1+n := by
  obtain ⟨E,size,ns,cap⟩ := attain (h+1)
  obtain ⟨A,hA,exc,slow,localShape⟩ := realize E ns g grow
  refine ⟨A,hA,?_,exc ▸ E.finite_toSet,?_,?_⟩
  · filter_upwards [localShape] with p eq pp
    rw [eq pp]
    have := cap p pp
    omega
  · rw [exc,Set.ncard_coe_finset,size]
  · intro n
    exact (slow n).trans (Nat.add_le_add_right (by simpa only [←size] using card_insert_le 1 E) n)

theorem optimal (h k : ℕ) :
    (∀ A : Set ℕ, localCondition A → deficitBound A h → {a∈A | ¬IsSquare a}.ncard ≤ k) ↔
      2*(h+1) ≤ k+(Nat.digits 2 (h+1)).sum := by
  have len := binary_formula (h+1)
  constructor
  · intro bound
    obtain ⟨A,cap,budget,_,size,_⟩ := sharp h id monotone_id
    have test := bound A cap budget
    omega
  · intro lim A cap budget
    exact (upper A h cap budget).2.trans (by omega)

end Green47ExactSquareDeficitMaximum

#print axioms Green47ExactSquareDeficitMaximum.deficitBound
#print axioms Green47ExactSquareDeficitMaximum.ordinary_cells
#print axioms Green47ExactSquareDeficitMaximum.upper
#print axioms Green47ExactSquareDeficitMaximum.sharp
#print axioms Green47ExactSquareDeficitMaximum.optimal
