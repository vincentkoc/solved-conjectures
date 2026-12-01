import SolitaryUnitaryStability
import QuasiperfectOddSquare

/-! A punctured interval below 9/5 and a quantitative isolation criterion for ten. -/
open scoped ArithmeticFunction.sigma
namespace SolitaryNumber.ClubHeight

def tenRadius (K : ℕ) : ℚ := 1/(10*(windowHeight 9 5 K : ℚ))

theorem radius_pos (K : ℕ) : 0 < tenRadius K := by
  have h : 0 < windowBase 9 5 K := Nat.zero_lt_of_lt (le_max_left 1 _)
  unfold tenRadius windowHeight
  positivity

theorem friendly_index {u : ℕ} (h : Friendly u 10) : u.abundancyIndex=9/5 := by
  obtain ⟨pos,eq⟩ := (friendly_ten_iff u).mp h
  have er : 5*(σ 1 u : ℚ)=9*(u : ℚ) := by exact_mod_cast eq
  have nz : (u : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  apply mul_right_cancel₀ nz
  rw [abundancy_ratio pos]
  linarith

theorem ten_near_divisor {n K : ℕ} (ho : Odd n) (sq : IsSquare n) (k : n.primeFactors.card ≤ K)
    (close : |n.abundancyIndex-9/5| < tenRadius K) :
    ∃ u v : ℕ, n=u*v ∧ u.Coprime v ∧ u ≤ windowHeight 9 5 K ∧ Friendly u 10 ∧ u ≠ 10 := by
  have h := radius_pos K
  have hp : 0 < 10*(windowHeight 9 5 K : ℚ) := by
    simpa only [tenRadius,one_div,inv_pos] using h
  rw [tenRadius,lt_div_iff₀ hp] at close
  have fac : |(9 : ℚ)-5*n.abundancyIndex|=5*|n.abundancyIndex-9/5| := by
    rw [show (9 : ℚ)-5*n.abundancyIndex=(-5)*(n.abundancyIndex-9/5) by ring,abs_mul]
    norm_num
  obtain ⟨u,v,factor,cop,pos,le,eq⟩ := near_unitary_divisor (A := 9) (B := 5) ho sq
    (by decide) k (by push_cast; rw [fac]; linarith)
  refine ⟨u,v,factor,cop,le,(friendly_ten_iff u).mpr ⟨pos,eq.symm⟩,?_⟩
  intro same
  rw [factor,same,Nat.odd_mul] at ho
  exact (by decide : ¬Odd (10 : ℕ)) ho.1

theorem lower_gap {n K : ℕ} (ho : Odd n) (sq : IsSquare n) (k : n.primeFactors.card ≤ K)
    (below : n.abundancyIndex < 9/5) : n.abundancyIndex ≤ 9/5-tenRadius K := by
  by_contra! no
  have close : |n.abundancyIndex-9/5| < tenRadius K := by rw [abs_of_neg (by linarith)]; linarith
  obtain ⟨u,v,factor,_,_,fr,_⟩ := ten_near_divisor ho sq k close
  have nz : n ≠ 0 := by intro h; simp [h] at ho
  have le := Nat.abundancyIndex_le_of_dvd nz (show u ∣ n from ⟨v,factor⟩)
  rw [friendly_index fr] at le
  exact below.not_ge le

theorem original_iff_isolated : (type_of% @SolitaryNumber.is_ten_solitary) ↔
    ∀ (K n : ℕ), Odd n → IsSquare n → n.primeFactors.card ≤ K →
      tenRadius K ≤ |n.abundancyIndex-9/5| := by
  constructor
  · intro alone K n ho sq k
    by_contra! near
    obtain ⟨u,_,_,_,_,fr,ne⟩ := ten_near_divisor ho sq k near
    exact ne (alone.2 u fr)
  · intro gap
    refine ⟨by decide,?_⟩
    intro n fr
    by_contra ne
    have ho := Nat.not_even_iff_odd.mp (fun ev => ne (friendly_ten_even fr ev))
    have eq := ((friendly_ten_iff n).mp fr).2
    have os : Odd (σ 1 n) := by obtain ⟨i,hi⟩ := ho; exact Nat.odd_iff.mpr (by omega)
    have sq := QuasiperfectNumbers.DivisorSpacing.square_of_odd_of_odd_sigma n ho os
    have impossible := gap n.primeFactors.card n ho sq le_rfl
    rw [friendly_index fr,sub_self,abs_zero] at impossible
    exact (radius_pos _).not_ge impossible

#print axioms SolitaryNumber.ClubHeight.ten_near_divisor
#print axioms SolitaryNumber.ClubHeight.lower_gap
#print axioms SolitaryNumber.ClubHeight.original_iff_isolated
end SolitaryNumber.ClubHeight
