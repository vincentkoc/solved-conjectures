import ThetaHardyRotationGrid

/-! A rational Dirichlet approximant gives a uniform six-unit bound for a block of half-interval discrepancy. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyRotationBlock
open ThetaHardyRotationGrid

def total (α x : ℝ) (N : ℕ) : ℤ := ∑ j∈range N,⌊x+j*α⌋
def phase (x : ℝ) : ℤ := 1-2*(⌊x+1/2⌋-⌊x⌋)
def block (α x : ℝ) (N : ℕ) : ℤ := ∑ j∈range N,phase (x+j*α)

lemma increasing (q : ℚ) : Monotone (floors q) := by
  intro x y h
  exact sum_le_sum (fun j _ => Int.floor_mono (add_le_add_left h _))

lemma rational (q : ℚ) (x : ℝ) : |q.den-2*(floors q (x+1/2)-floors q x)|≤2 := by
  let b := q.den
  let k := b/2
  have bp : 0<(b:ℝ) := Nat.cast_pos.mpr q.den_pos
  have lo : 2*k≤b := by dsimp [k];omega
  have hi : b≤2*(k+1) := by dsimp [k];omega
  have SM (j : ℕ) : floors q (x+(j:ℝ)/b)=floors q x+j := by
    simpa [div_eq_mul_inv,b] using scale_nat (mesh q) j x
  have lower : floors q (x+(k:ℝ)/b)≤floors q (x+1/2) := by
    apply increasing q
    apply add_le_add_right
    rw [div_le_div_iff₀ bp (by norm_num : (0:ℝ)<2)]
    linarith only [(show 2*(k:ℝ)≤b by exact_mod_cast lo)]
  have upper : floors q (x+1/2)≤floors q (x+(k+1:ℕ)/b) := by
    apply increasing q
    apply add_le_add_right
    rw [div_le_div_iff₀ (by norm_num : (0:ℝ)<2) bp]
    push_cast
    linarith only [(show (b:ℝ)≤2*((k:ℝ)+1) by exact_mod_cast hi)]
  rw [SM] at lower upper
  change |(b:ℤ)-2*(floors q (x+1/2)-floors q x)|≤2
  rw [abs_le];omega

lemma comparison (q : ℚ) {α : ℝ} (h : |α-(q:ℝ)| *(q.den:ℝ)≤1/(q.den:ℝ)) (x : ℝ) :
    |total α x q.den-floors q x|≤1 := by
  let b := q.den
  have dist (j : ℕ) (hj : j∈range b) : |(j:ℝ)*(α-(q:ℝ))|≤1/(b:ℝ) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_comm]
    exact (mul_le_mul_of_nonneg_left (show (j:ℝ)≤b by exact_mod_cast (mem_range.mp hj).le) (abs_nonneg _)).trans h
  have lo : floors q (x-1/b)≤total α x b := by
    apply sum_le_sum
    intro j hj
    exact Int.floor_mono (by linarith only [(abs_le.mp (dist j hj)).1])
  have hi : total α x b≤floors q (x+1/b) := by
    apply sum_le_sum
    intro j hj
    exact Int.floor_mono (by linarith only [(abs_le.mp (dist j hj)).2])
  have a := mesh q (x-1/b)
  change floors q ((x-1/(b:ℝ))+1/b)=_ at a
  rw [sub_add_cancel] at a
  rw [mesh q] at hi
  exact abs_le.mpr ⟨by linarith only [lo,a],by linarith only [hi]⟩

theorem bounded (q : ℚ) {α : ℝ} (h : |α-(q:ℝ)| *(q.den:ℝ)≤1/(q.den:ℝ)) (x : ℝ) :
    |block α x q.den|≤6 := by
  have u := abs_le.mp (comparison q h x)
  have v := abs_le.mp (comparison q h (x+1/2))
  have g := abs_le.mp (rational q x)
  have e : block α x q.den=(q.den:ℤ)-2*(total α (x+1/2) q.den-total α x q.den) := by
    simp only [block,phase,total,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,mul_sub,←mul_sum]
    congr 3
    apply sum_congr rfl
    intro j _
    congr 1
    ring
  rw [e,abs_le]
  constructor <;> linarith only [u.1,u.2,v.1,v.2,g.1,g.2]

end Arxiv.«2501.03234».ThetaHardyRotationBlock
#print axioms Arxiv.«2501.03234».ThetaHardyRotationBlock.bounded
