import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic

/-! The conductor-three eigenvalue of the ternary residue kernel. -/
namespace Arxiv.«2501.03234».ThetaTernaryResidueKernel
open Finset
noncomputable section
variable {M : ℕ} [NeZero M]
abbrev U (M : ℕ) := (ZMod M)ˣ
abbrev T (M : ℕ) := U M × U M × U M

def rows (u : ZMod M) := (univ : Finset (T M)).filter (fun t =>
  (t.1:ZMod M)+(t.2.1:ZMod M)+(t.2.2:ZMod M)=u)

def rowMean (u : ZMod M) (g : U M → ℝ) : ℝ :=
  (∑ t∈rows u,g t.1)/(rows u).card

private def rot (t : T M) : T M := (t.2.1,t.2.2,t.1)
private theorem rot_mem {u : ZMod M} {t : T M} (h : t∈rows u) : rot t∈rows u := by
  simpa [rows,rot,add_comm,add_left_comm,add_assoc] using h
private theorem rot_sum (u : ZMod M) (f : T M → ℝ) :
    ∑ t∈rows u,f t=∑ t∈rows u,f (rot t) := by
  apply sum_bij' (fun t _ => rot (rot t)) (fun t _ => rot t)
    (fun _ ht => rot_mem (rot_mem ht)) (fun _ ht => rot_mem ht)
  all_goals intros;rfl

def sign (a : ZMod 3) : ℤ := if a=1 then 1 else if a=2 then -1 else 0
private theorem sign_mul (a b : ZMod 3) : sign (a*b)=sign a*sign b := by decide +revert
private theorem sign_sq (a : ZMod 3) (ha : a≠0) : sign a*sign a=1 := by decide +revert
private theorem sign_add (a b c : ZMod 3) (ha : a≠0) (hb : b≠0) (hc : c≠0) (hs : a+b+c=1) :
    sign a+sign b+sign c=1 := by decide +revert

def mark (hM : 3∣M) (a : U M) : ℝ := (sign (ZMod.castHom hM (ZMod 3) (a:ZMod M)):ℤ)
omit [NeZero M] in
private theorem live (hM : 3∣M) (a : U M) : ZMod.castHom hM (ZMod 3) (a:ZMod M)≠0 :=
  (Units.map (ZMod.castHom hM (ZMod 3)).toMonoidHom a).ne_zero

omit [NeZero M] in
theorem mark_mul (hM : 3∣M) (a b : U M) : mark hM (a*b)=mark hM a*mark hM b := by
  simp only [mark,Units.val_mul,map_mul,sign_mul,Int.cast_mul]

omit [NeZero M] in
theorem mark_sq (hM : 3∣M) (a : U M) : mark hM a*mark hM a=1 := by
  unfold mark
  exact_mod_cast sign_sq _ (live hM a)

theorem bias (hM : 3∣M) :
    3*(∑ t∈rows (1:ZMod M),mark hM t.1)=((rows (1:ZMod M)).card:ℝ) := by
  have h₁ := rot_sum (1:ZMod M) (fun t => mark hM t.1)
  have h₂ := rot_sum (1:ZMod M) (fun t => mark hM t.2.1)
  simp only [rot] at h₁ h₂
  have h : ∑ t∈rows (1:ZMod M),(mark hM t.1+mark hM t.2.1+mark hM t.2.2)=
      ∑ _t∈rows (1:ZMod M),(1:ℝ) := by
    apply sum_congr rfl
    intro t ht
    have hh := congrArg (ZMod.castHom hM (ZMod 3)) (mem_filter.mp ht).2
    simp only [map_add,map_one] at hh
    unfold mark
    exact_mod_cast sign_add _ _ _ (live hM t.1) (live hM t.2.1) (live hM t.2.2) hh
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,←h₂,←h₁] at h
  linarith only [h]

private def scale (x : U M) (t : T M) : T M := (x*t.1,x*t.2.1,x*t.2.2)
private theorem scale_mem (x : U M) {u : ZMod M} {t : T M} (ht : t∈rows u) :
    scale x t∈rows ((x:ZMod M)*u) := by
  have hs := (mem_filter.mp ht).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  simp only [scale,Units.val_mul,←mul_add,hs]
private theorem scale_sum (x : U M) (g : U M → ℝ) :
    ∑ t∈rows (1:ZMod M),g (x*t.1)=∑ t∈rows (x:ZMod M),g t.1 := by
  apply sum_bij' (fun t _ => scale x t) (fun t _ => scale x⁻¹ t)
  · intro t ht
    simpa only [mul_one] using scale_mem x ht
  · intro t ht
    simpa only [Units.inv_mul] using scale_mem x⁻¹ ht
  · intros;simp [scale]
  · intros;simp [scale]
  · intros;rfl

theorem row_scale (x : U M) (g : U M → ℝ) :
    rowMean (x:ZMod M) g=(∑ t∈rows (1:ZMod M),g (x*t.1))/(rows (1:ZMod M)).card := by
  have hc := scale_sum x (fun _ => (1:ℝ))
  simp at hc
  simp only [rowMean,←scale_sum x g]
  rw [hc]

private theorem twist (hM : 3∣M) (g : U M → ℝ) (a : U M) :
    ∑ x : U M,mark hM x*g (x*a)=mark hM a*(∑ x : U M,mark hM x*g x) := by
  rw [mul_sum]
  apply sum_bij' (fun x _ => x*a) (fun y _ => y*a⁻¹)
  · intros;exact mem_univ _
  · intros;exact mem_univ _
  · intros;simp
  · intros;simp
  · intro x _
    rw [mark_mul]
    have h := mark_sq hM a
    linear_combination -mark hM x*g (x*a)*h

/-- The unit-target adjoint preserves the mean and attenuates the signed
modulo-three Fourier coefficient by exactly a factor of three. -/
theorem eigen_three (hM : 3∣M) (g : U M → ℝ) :
    3*(∑ x : U M,mark hM x*rowMean (x:ZMod M) g)=∑ x : U M,mark hM x*g x := by
  have hn : 0<(rows (1:ZMod M)).card := card_pos.mpr ⟨(1,1,-1),by simp [rows]⟩
  have hc : ((rows (1:ZMod M)).card:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hrew : (∑ x : U M,mark hM x*rowMean (x:ZMod M) g)=
      (∑ t∈rows (1:ZMod M),∑ x : U M,mark hM x*g (x*t.1))/(rows (1:ZMod M)).card := by
    simp only [row_scale,←mul_div_assoc,←sum_div,mul_sum]
    rw [sum_comm]
  rw [hrew]
  simp_rw [twist]
  rw [←sum_mul]
  field_simp
  linear_combination (∑ x : U M,mark hM x*g x)*bias (M:=M) hM

#print axioms bias
#print axioms row_scale
#print axioms eigen_three
end
end Arxiv.«2501.03234».ThetaTernaryResidueKernel
