import Erdos510OddSecantConvexity
import Erdos510OneSidedOddMoments

/-! A centered law on [-b,∞) with second moment v has its odd moments
bounded below by the two-point law supported on -b and v/b. -/

open Finset Erdos510OddSecantConvexity Erdos510OneSidedOddMoments

namespace Erdos510VarianceOddMoment

theorem lower {ι : Type*} (s : Finset ι) (p f : ι → ℝ)
    (hp : ∀ i ∈ s,0≤p i) (mass : ∑ i ∈ s,p i=1) (center : ∑ i ∈ s,p i*f i=0)
    (b : ℝ) (hb : 0<b) (support : ∀ i ∈ s,-b≤f i)
    (v : ℝ) (var : moment s p f 2=v) (r : ℕ) :
    b^2*(v/b)^(2*r+1) ≤ (v+b^2)*moment s p f (2*r+1)+v*b^(2*r+1) := by
  let q i := p i*(f i+b)/b
  have pos i (hi : i∈s) : 0 ≤ q i := div_nonneg (mul_nonneg (hp i hi) (by linarith [support i hi])) hb.le
  have norm : ∑ i ∈ s,q i=1 := by
    simp only [q,← sum_div,mul_add,sum_add_distrib,← sum_mul,mass,center]
    field_simp
    ring
  have tilt (i : ι) : q i*f i = (p i*(f i)^2 + (p i*f i)*b)/b := by dsimp [q]; ring
  have avg : ∑ i ∈ s,q i*f i=v/b := by
    simp only [tilt,← sum_div,sum_add_distrib,← sum_mul,center,zero_mul,add_zero]
    rw [← var]
    rfl
  have h := (convex_secant r b).map_sum_le pos norm (fun i (_ : i∈s) => Set.mem_univ (f i))
  simp only [smul_eq_mul,avg] at h
  have row (i : ι) : b*(q i*secant r b (f i))=p i*((f i)^(2*r+1)+b^(2*r+1)) := by
    rw [← secant_identity]
    dsimp [q]
    field_simp
  have bound := mul_le_mul_of_nonneg_left h hb.le
  rw [mul_sum] at bound
  simp only [row,mul_add,sum_add_distrib,← sum_mul,mass,one_mul] at bound
  change b*secant r b (v/b) ≤ moment s p f (2*r+1)+b^(2*r+1) at bound
  have vn : 0≤v := var ▸ sum_nonneg (fun i hi => mul_nonneg (hp i hi) (sq_nonneg (f i)))
  have hpos : 0≤v/b+b := by positivity
  have res := mul_le_mul_of_nonneg_left bound hpos
  rw [show (v/b+b)*(b*secant r b (v/b))=b*((v/b+b)*secant r b (v/b)) by ring,secant_identity] at res
  have z := mul_le_mul_of_nonneg_left res hb.le
  have vb : b*(v/b+b)=v+b^2 := by field_simp
  rw [← mul_assoc b (v/b+b),vb] at z
  linarith only [z]

theorem two_point (a b : ℝ) (ha : 0≤a) (hb : 0<b) (r : ℕ) :
    let p := fun i : Bool => if i then b/(a+b) else a/(a+b)
    let f := fun i : Bool => if i then a else -b
    (∑ i,p i)=1 ∧ moment univ p f 1=0 ∧ moment univ p f 2=a*b ∧
    b^2*a^(2*r+1)=(a*b+b^2)*moment univ p f (2*r+1)+a*b*b^(2*r+1) := by
  have den : a+b ≠ 0 := by positivity
  simp [moment,(show Odd (2*r+1) from ⟨r,rfl⟩).neg_pow]
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  constructor <;> field_simp
  all_goals ring

end Erdos510VarianceOddMoment
