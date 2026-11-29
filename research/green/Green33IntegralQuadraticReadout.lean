import Mathlib
/-! Pass from an odd numerator at a real square scale to an integral quadratic certificate. -/
open Finset
namespace Green33RationalTrace
/-- Squaring the inverse-scale approximation gives an integral quadratic relation with bounded error. -/
theorem bounded_square_error {k : ℕ} {R E J : ℝ} (root : R^2=k) (en : 0≤E)
    (large : E+1≤R) {z u:ℤ} (cap : |(u:ℝ)|≤J) (err : |(z:ℝ)-R*u|≤E/R) :
    ∃ e:ℤ,z^2=(k:ℤ)*u^2+e ∧ |(e:ℝ)|≤E*(1+2*J) := by
  have pos : 0<R := by linarith
  have shr : E/R≤1 := (div_le_one pos).mpr (by linarith)
  have other : |(z:ℝ)+R*u|≤1+2*R*J := by
    rw [show (z:ℝ)+R*u=((z:ℝ)-R*u)+(2*R)*(u:ℝ) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (show 0≤2*R by positivity)]
    exact add_le_add (err.trans shr) (mul_le_mul_of_nonneg_left cap (by positivity))
  let e : ℤ:=z^2-(k:ℤ)*u^2
  refine ⟨e,by dsimp [e];ring,?_⟩
  have factor : |(e:ℝ)|=|(z:ℝ)-R*u| * |(z:ℝ)+R*u| := by
    rw [←abs_mul];congr 1;dsimp [e];push_cast;rw [←root];ring
  rw [factor]
  apply (mul_le_mul err other (abs_nonneg _) (div_nonneg en pos.le)).trans
  have eq : (E/R)*(1+2*R*J)=E/R+2*E*J := by field_simp
  rw [eq]
  have b : E/R≤E := (div_le_iff₀ pos).mpr (by nlinarith only [mul_le_mul_of_nonneg_left (show 1≤R by linarith) en])
  linarith

theorem quadratic_readout {k:ℕ} {s E J:ℝ} (root:s^2=k) (en:0 ≤ E)
    (large:E+1 ≤ s) {z u:ℤ} (uz:Odd z) (ud:Even u) (cap:|(u:ℝ)| ≤ J)
    (err:|(z:ℝ)-s*u| ≤ E/s) :
    u≠0 ∧ ∃ e:ℤ,z^2=(k:ℤ)*u^2+e ∧ (∃ l:ℤ,e=4*l+1) ∧ |(e:ℝ)| ≤ E*(1+2*J) := by
  have sp:0 < s:=by linarith
  have small:E/s < 1:=(div_lt_one sp).mpr (by linarith)
  have non:u≠0 := by
    rintro rfl
    simp only [Int.cast_zero,mul_zero,sub_zero] at err
    have one:(1:ℤ) ≤ |z|:=by rcases uz with ⟨a,ha⟩;rcases le_or_gt 0 z with h|h
                             · rw [abs_of_nonneg h];omega
                             · rw [abs_of_nonpos h.le];omega
    exact (not_lt_of_ge (show (1:ℝ) ≤ |(z:ℝ)| by exact_mod_cast one)) (err.trans_lt small)
  obtain ⟨e,eq,b⟩:=bounded_square_error root en large cap err
  obtain ⟨a,ha⟩:=uz
  obtain ⟨d,hd⟩:=ud
  refine ⟨non,e,eq,⟨a^2+a-(k:ℤ)*d^2,?_⟩,b⟩
  rw [ha,hd] at eq
  nlinarith only [eq]
#print axioms quadratic_readout
end Green33RationalTrace
