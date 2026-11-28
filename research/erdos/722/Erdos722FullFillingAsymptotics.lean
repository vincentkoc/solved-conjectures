import Erdos722UnmarkedClassError
import Erdos722FullFillingBurnside

/-! # Asymptotic class counts on the full independent filling space -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

private theorem pencil_lower {d : ℕ} (hd : 4≤d) : 2^d≤pencilSize d := by
  rw [pencilSize,Nat.choose_two_right,Nat.div_div_eq_div_mul]
  apply (Nat.le_div_iff_mul_le (by decide : 0<2*3)).mpr
  have pos : 16≤2^d := Nat.pow_le_pow_right (by decide : 0<2) hd
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le pos
  rw [eq]
  simp only [show 16+j-1=15+j by omega,show 15+j-1=14+j by omega]
  nlinarith only [Nat.zero_le j,Nat.zero_le (j^2)]

private theorem symmetry_scale {d : ℕ} (hd : 4≤d) : 2^(d+1)*4^(2^d)≤3^blockLoss d := by
  have ex : d+1≤2^d := Nat.lt_two_pow_self
  calc
    _=2^((d+1)+2*2^d) := by rw [show 4=2^2 by decide,← pow_mul,← pow_add]
    _≤2^blockLoss d := Nat.pow_le_pow_right (by decide) ((by omega : d+1+2*2^d≤3*2^d).trans
      (cubic_loss_lower hd))
    _≤3^blockLoss d := Nat.pow_le_pow_left (by decide) _

private theorem star_scale {d : ℕ} (hd : 4≤d) : 2^(d+1)*2^d≤64^pencilSize d := by
  rw [← pow_add,show 64=2^6 by decide,← pow_mul]
  have p := pencil_lower hd
  have le : d+1≤2^d := Nat.lt_two_pow_self
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem ratio_range {t x d : ℕ} (ht : 0<t)
    (below : 2^d*(t-x)≤t) (above : 2^d*(x-t)≤t) :
    1-(1/2:ℝ)^d≤(x:ℝ)/t ∧ (x:ℝ)/t≤1+(1/2:ℝ)^d := by
  have err (a : ℕ) (h : 2^d*a≤t) : (a:ℝ)≤(1/2:ℝ)^d*t := by
    rw [div_pow,one_pow,one_div,← div_eq_inv_mul]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact_mod_cast h
  have hb := err _ below
  have ha := err _ above
  have low : (t:ℝ)≤x+((t-x:ℕ):ℝ) := by exact_mod_cast (show t≤x+(t-x) by omega)
  have up : (x:ℝ)≤t+((x-t:ℕ):ℝ) := by exact_mod_cast (show x≤t+(x-t) by omega)
  have pos : (0:ℝ)<t := by exact_mod_cast ht
  constructor
  · apply (le_div_iff₀ pos).mpr
    nlinarith only [low,hb]
  · apply (div_le_iff₀ pos).mpr
    nlinarith only [up,ha]

theorem full_and_unmarked_range (d : ℕ) (hd : 4≤d) :
    let a := ((unmarkedClasses d (by omega)).card*4^(2^d) : ℕ)
    let c := ((fillingClasses d (by omega)).card*4^(2^d) : ℕ)
    let t := (55296^blockNumber (2^d) : ℕ)
    1-(1/2:ℝ)^d≤(a:ℝ)/t ∧ (a:ℝ)/t≤1 ∧ 1≤(c:ℝ)/t ∧ (c:ℝ)/t≤1+(1/2:ℝ)^d := by
  let t := 55296^blockNumber (2^d)
  let c := (fillingClasses d (by omega)).card*4^(2^d)
  have a := unmarked_error (by omega : 3≤d) (symmetry_scale hd) (star_scale hd)
  have h := filling_class_excess d (by omega)
  have s : 2^d*4^(2^d)≤3^blockLoss d := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0<2) (by omega : d≤d+1))).trans (symmetry_scale hd)
  have e : 2^d*(c-t)≤t := scale_error (by positivity : 0<4^(2^d)) s
    (h.2.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have ta : 0<t := by dsimp [t];positivity
  have pos : (0:ℝ)<t := by exact_mod_cast ta
  refine ⟨(ratio_range ta a.2 (by rw [Nat.sub_eq_zero_of_le a.1,mul_zero];omega)).1,?_,?_,
    (ratio_range ta (by rw [Nat.sub_eq_zero_of_le h.1,mul_zero];omega) e).2⟩
  · apply (div_le_one pos).mpr
    exact_mod_cast a.1
  · apply (one_le_div pos).mpr
    exact_mod_cast h.1

private theorem squeeze_one {f : ℕ → ℝ}
    (bound : ∀ k,1-(1/2:ℝ)^(k+4)≤f k ∧ f k≤1+(1/2:ℝ)^(k+4)) :
    Tendsto f atTop (𝓝 1) := by
  have decay := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).comp
    (tendsto_add_atTop_nat 4)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub decay)
    (by simpa using tendsto_const_nhds.add decay)
  · exact Eventually.of_forall fun k => by simpa using (bound k).1
  · exact Eventually.of_forall fun k => by simpa using (bound k).2

/-- Both unrestricted class counts are asymptotic to 55,296^b / 4^n. -/
theorem full_and_unmarked_asymptotic :
    Tendsto (fun k : ℕ => (((unmarkedClasses (k+4) (by omega)).card*4^(2^(k+4)) : ℕ):ℝ)/
      (55296^blockNumber (2^(k+4)) : ℕ)) atTop (𝓝 1) ∧
    Tendsto (fun k : ℕ => (((fillingClasses (k+4) (by omega)).card*4^(2^(k+4)) : ℕ):ℝ)/
      (55296^blockNumber (2^(k+4)) : ℕ)) atTop (𝓝 1) := by
  constructor
  · apply squeeze_one
    intro k
    obtain ⟨lo,hi,_,_⟩ := full_and_unmarked_range (k+4) (by omega)
    exact ⟨lo,hi.trans (le_add_of_nonneg_right (by positivity))⟩
  · apply squeeze_one
    intro k
    obtain ⟨_,_,lo,hi⟩ := full_and_unmarked_range (k+4) (by omega)
    exact ⟨(sub_le_self _ (by positivity)).trans lo,hi⟩

#print axioms full_and_unmarked_range
#print axioms full_and_unmarked_asymptotic
end
end Erdos722.PathTransport
