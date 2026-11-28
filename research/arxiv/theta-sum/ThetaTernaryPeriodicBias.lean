import ThetaTernaryResidueKernel
import ThetaCharacterCoefficient

/-! The action of the normalized ternary residue law on the two prime means
tested by the principal and the quadratic characters modulo three. -/
namespace Arxiv.«2501.03234».ThetaTernaryPeriodicBias
open Finset Filter ThetaTernaryResidueKernel ThetaCharacterThree ThetaConditionalRows ThetaPeriodMeans
open ThetaNaturalPrimeMeans ThetaPrimeTailTransfer
open scoped Topology
noncomputable section
variable {M : ℕ} [NeZero M]

def image (M : ℕ) [NeZero M] (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  rowMean (n:ZMod M) (fun a => g (a:ZMod M).val)

theorem period (g : ℕ → ℝ) : OnMod M (image M g) := by
  intro n
  simp [image,ZMod.natCast_mod]

private theorem natural_mark (hM : 3∣M) (a : U M) : mark hM a=(chi (a:ZMod M).val:ℝ) := by
  let v := (a:ZMod M).val
  have hcast : ZMod.castHom hM (ZMod 3) (a:ZMod M)=(v:ZMod 3) := by
    rw [←ZMod.natCast_zmod_val (a:ZMod M),map_natCast]
  have hsv : ∀ z : ZMod 3,sign z=chi z.val := by decide
  unfold mark
  rw [hcast,hsv,ZMod.val_natCast]
  have hchi : chi (v%3)=chi v := by simp [chi]
  rw [hchi]

theorem twisted (hM : 3∣M) (g : ℕ → ℝ) :
    3*unitMean M (fun n => (chi n:ℝ)*image M g n)=unitMean M (fun n => (chi n:ℝ)*g n) := by
  have hh := eigen_three hM (fun a => g (a:ZMod M).val)
  simp only [natural_mark] at hh
  unfold unitMean image
  simp only [ZMod.natCast_zmod_val]
  rw [←mul_div_assoc,hh]

theorem principal (g : ℕ → ℝ) :
    unitMean M (image M g)=unitMean M g := by
  have hn : 0<(rows (1:ZMod M)).card := card_pos.mpr ⟨(1,1,-1),by simp [rows]⟩
  have hc : ((rows (1:ZMod M)).card:ℝ)≠0 := by exact_mod_cast hn.ne'
  let f (a : U M) := g (a:ZMod M).val
  have hf (a : U M) : ∑ x : U M,f (x*a)=∑ x : U M,f x := by
    apply sum_bij' (fun x _ => x*a) (fun y _ => y*a⁻¹)
    · intros;exact mem_univ _
    · intros;exact mem_univ _
    · intros;simp
    · intros;simp
    · intros;rfl
  unfold unitMean image
  simp only [ZMod.natCast_zmod_val,row_scale,←sum_div]
  congr 1
  change (∑ x : U M,∑ t∈rows (1:ZMod M),f (x*t.1))/(rows (1:ZMod M)).card=∑ x : U M,f x
  rw [sum_comm]
  simp only [hf,sum_const,nsmul_eq_mul]
  field_simp

#print axioms twisted
#print axioms principal
end
end Arxiv.«2501.03234».ThetaTernaryPeriodicBias
