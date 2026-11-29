import Green51PopularFlatTransference
import Green51CosetThreshold

/-! # The same coefficient cuts for popular differences, including the exact hyperplane threshold -/

open scoped Pointwise

namespace Green51PopularBlockers

open Finset Filter Real Module Green50Downsets Green50Sharp Green53ParityThreshold
open scoped Classical Pointwise Topology

theorem ordinary_of_popular {c η : ℝ} {b : ℕ} (non : 0 ≤ η) (h : Popular c b η) : Ordinary c b := by
  filter_upwards [h] with n p α dense upper
  let D : Set ℕ := {maxCosetDim F (Cube n) (↑(A+A) : Set (Cube n)) |
    (A : Finset (Cube n)) (_h : A.dens ≥ α)}
  obtain ⟨A,mass,hit⟩ := Nat.sInf_mem (show D.Nonempty from ⟨_,univ,by simpa using upper,rfl⟩)
  change _ = Green51.guaranteedMaxCosetDim n α at hit
  rw [← hit]
  have here := p A 0 (dense.trans_le mass) (by simp; positivity)
  exact here.trans (Nat.add_le_add_right (maxCosetDim_mono F (Cube n) (Green51PopularLayers.frequent_subset A 0)) _)

theorem identical_cuts (c : ℝ) (b : ℕ) :
    (∃ d > c, Ordinary d b) ↔ ∃ d > c, ∃ η > 0, Popular d b η := by
  constructor
  · rintro ⟨d,hd,h⟩
    obtain ⟨e,ce,ed⟩ := exists_between hd
    exact ⟨e,ce,d-e,sub_pos.mpr ed,transfer h⟩
  · rintro ⟨d,cd,η,pos,h⟩
    exact ⟨d,cd,ordinary_of_popular pos.le h⟩

theorem hyperplane_threshold {c : ℝ} (non : 0 ≤ c) :
    (∃ η > 0, Popular c 1 η) ↔ c < 1/sqrt (2*π) := by
  constructor
  · rintro ⟨η,pos,h⟩
    exact (Green51Hyperplane.one_half_codimension_one_iff c non).mp (ordinary_of_popular pos.le h)
  · intro low
    obtain ⟨d,cd,dh⟩ := exists_between low
    exact ⟨d-c,sub_pos.mpr cd,transfer ((Green51Hyperplane.one_half_codimension_one_iff d
      (non.trans cd.le)).mpr dh)⟩

theorem cost_one (n : ℕ) : cost n 1 = n+1 := by simp [cost,sum_range_succ,add_comm]

theorem cost_bound (n b : ℕ) : cost n b ≤ (n+1)^b := by
  induction b with
  | zero => simp [cost]
  | succ b ih =>
    have term := Nat.choose_le_pow n (b+1)
    have scale := Nat.pow_le_pow_left (Nat.le_succ n) b
    calc
      cost n (b+1) = cost n b + n.choose (b+1) := sum_range_succ _ _
      _ ≤ (n+1)^b + n^b*n := Nat.add_le_add ih (by simpa [pow_succ] using term)
      _ ≤ (n+1)^b + (n+1)^b*n := Nat.add_le_add_left (Nat.mul_le_mul_right n scale) _
      _ = _ := by ring

end Green51PopularBlockers

#print axioms Green51PopularBlockers.ordinary_of_popular
#print axioms Green51PopularBlockers.identical_cuts
#print axioms Green51PopularBlockers.hyperplane_threshold
#print axioms Green51PopularBlockers.cost_one
#print axioms Green51PopularBlockers.cost_bound
