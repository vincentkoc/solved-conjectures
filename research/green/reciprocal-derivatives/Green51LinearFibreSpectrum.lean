import Green51LinearFibrePartners
import Green51LeastDerivativeDomain
import Green51FaithfulSumLifts
import Green51OneHoleExtensions

/-! # Necessary separation and sufficient linear range for one-hole root fibres -/

open scoped Pointwise

namespace Green51ReciprocalLabels

open Finset Green50Downsets Green51FibreGraphs Green51BoundaryPairs Green51OneHoleRoots
open Green51PossibleRootFibres Green51SparseRootEntropy
open scoped Classical Pointwise

theorem choose_twice (n : ℕ) : 2*(n.choose 2)+n=n^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

theorem separation {n c d : ℕ} (h : Occurs (Cube n) c d) :
    4*c*d+c+d≤c^2+d^2+4 := by
  obtain ⟨B,u,A,nz,hole,root,hc,hd,less⟩ := h
  obtain ⟨_,cover⟩ := root_rows B u nz hole A root
  have card := root_card_product nz hole root
  have miss : u∉B+B := by simp [hole]
  obtain ⟨J,sub,_,sz⟩ := maximal_row nz miss
  have le := card_le_card sub
  obtain ⟨ac,ad⟩ := root_factors nz hole root less
  have pos {v : ℕ} (good : Allowed v) : 0<v := by rcases good with rfl|rfl|t <;> omega
  obtain ⟨x,hx⟩ := card_pos.mp (pos ac)
  obtain ⟨y,hy⟩ := card_pos.mp (pos ad)
  have zero : 0∈((rows A 0+rows A 0)∩(rows A 1+rows A 1)) := by
    exact mem_inter.mpr ⟨by simpa [ZModModule.add_self] using add_mem_add hx hx,
      by simpa [ZModModule.add_self] using add_mem_add hy hy⟩
  have inter := card_pos.mpr ⟨0,zero⟩
  have union := card_union_add_card_inter (rows A 0+rows A 0) (rows A 1+rows A 1)
  rw [cover] at union
  have erase := card_erase_add_one (s:=univ) (mem_univ u)
  rw [card_univ] at erase
  have left := Green51QuotientLifts.binary_pair_bound (rows A 0)
  have right := Green51QuotientLifts.binary_pair_bound (rows A 1)
  rw [hc] at left
  rw [hd] at right
  rw [hc,hd] at card
  nlinarith [choose_twice c,choose_twice d]

theorem ratio_gap {n c d : ℕ} (h : Occurs (Cube n) c d) (order : c≤d) :
    (2+Real.sqrt 3)*(c:ℝ)<d := by
  have sep := separation h
  obtain ⟨ac,ad⟩ := occurs_allowed h
  have four {v : ℕ} (good : Allowed v) : 4≤v := by rcases good with rfl|rfl|t <;> omega
  have sq : (4:ℝ)*c*d+c+d≤(c:ℝ)^2+(d:ℝ)^2+4 := by exact_mod_cast sep
  have co : (c:ℝ)≤d := by exact_mod_cast order
  have lo : (4:ℝ)≤c := by exact_mod_cast four ac
  have sq' : 3*(c:ℝ)^2<((d:ℝ)-2*c)^2 := by nlinarith
  have high : 2*(c:ℝ)<d := by
    by_contra! neg
    nlinarith [mul_nonneg (sub_nonneg.mpr co) (sub_nonneg.mpr neg)]
  by_contra! neg
  have prod := mul_nonneg (sub_nonneg.mpr neg) (show 0≤(Real.sqrt 3)*c+(d-2*c) by positivity)
  nlinarith [Real.sq_sqrt (by norm_num : 0≤(3:ℝ)),mul_self_nonneg (c:ℝ),
    show (Real.sqrt 3*c)^2=3*(c:ℝ)^2 by rw [mul_pow,Real.sq_sqrt (by norm_num : 0≤(3:ℝ))]]

end Green51ReciprocalLabels

#print axioms Green51ReciprocalLabels.choose_twice
#print axioms Green51ReciprocalLabels.separation
#print axioms Green51ReciprocalLabels.ratio_gap
