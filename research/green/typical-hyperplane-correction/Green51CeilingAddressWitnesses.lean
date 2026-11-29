import Green51DimensionWindowCounts
import Green51AllDimensionAddressBound

/-! # Rounded address dimensions attain the arithmetic scale -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green51UnevenAddresses Green53ParityThreshold
open scoped Classical
namespace Green51CorrectionDistribution

theorem slots_le_iff {Q b w : ℕ} (hq : 0< Q) (hb : 0< b) : slots Q b≤ w ↔ Q≤ w*b := by
  dsimp [slots]
  rw [Nat.add_one_le_iff,Nat.div_lt_iff_lt_mul hb]
  omega

theorem slots_bracket {Q b : ℕ} (hq : 0< Q) (hb : 0< b) :
    (slots Q b-1)*b< Q ∧ Q≤ slots Q b*b := by
  refine ⟨?_,(slots_le_iff hq hb).1 le_rfl⟩
  have le := Nat.div_mul_le_self (Q-1) b
  simp only [slots,Nat.add_sub_cancel]
  omega

theorem address_value (s : ℕ) {b : ℕ} (hb : 0< b) :
    let m := slots (2^s) b
    2*(m-1)*value (m+s) 1≤ 2^(m+s) := by
  let Q := 2^s
  let m := slots Q b
  change 2*(m-1)*value (m+s) 1≤ 2^(m+s)
  have qp : 0< Q := by dsimp [Q];positivity
  have mp : 0< m := Nat.succ_pos _
  have box := slots_bracket qp hb
  change (m-1)*b< Q ∧ Q≤ m*b at box
  have w : slots Q m≤ b := (slots_le_iff qp mp).2 (by rw [Nat.mul_comm];exact box.2)
  let A := input m s rfl mp
  obtain ⟨H,rank,ok⟩ := at_value (m+s) 1 A (half_input m s rfl mp).ge
  obtain ⟨z,hz,cap⟩ := rounded_witness m s rfl mp H rank
  have hit := Nat.mul_le_mul_left (2*(m-1)) (ok z hz)
  have cap' : 2*(representatives A z).card≤ slots Q m*2^m := by simpa [A,Q] using cap
  have mult := Nat.mul_le_mul_left (m-1) cap'
  have charge := Nat.mul_le_mul_left (m-1) w
  have scaled := Nat.mul_le_mul_right (2^m) (charge.trans box.1.le)
  rw [pow_add]
  change _≤ 2^m*Q
  nlinarith only [hit,mult,scaled]

end Green51CorrectionDistribution

#print axioms Green51CorrectionDistribution.slots_le_iff
#print axioms Green51CorrectionDistribution.slots_bracket
#print axioms Green51CorrectionDistribution.address_value
