import Mathlib
import FormalConjectures.Arxiv.«2303.01089».FurstenbergTimesPTimesQ

/-! Fourier coefficients of the canonical circle measure are constant on each multiplicative orbit. -/
noncomputable section
open MeasureTheory AddCircle Real Filter
open scoped Topology
namespace Arxiv.id2303_01089.LacunaryEnergy

def coefficient (μ : Measure UnitAddCircle) (n : ℤ) : ℂ :=
  ∫ x,fourier n x ∂μ

theorem orbit_step {p : ℕ} {μ : Measure UnitAddCircle}
    (inv : MeasurePreserving (Tn p) μ μ) (n : ℤ) :
    coefficient μ (n*(p:ℤ))=coefficient μ n := by
  have eq (x : UnitAddCircle) : fourier (n*(p:ℤ)) x=fourier n (Tn p x) := by
    simp only [fourier_apply,Tn,mul_smul,natCast_zsmul]
  unfold coefficient
  simp_rw [eq]
  rw [←MeasureTheory.integral_map inv.aemeasurable (fourier n).continuous.aestronglyMeasurable,inv.map_eq]

theorem orbit_power {p : ℕ} {μ : Measure UnitAddCircle}
    (inv : MeasurePreserving (Tn p) μ μ) (n : ℤ) (j : ℕ) :
    coefficient μ (n*(p:ℤ)^j)=coefficient μ n := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,←mul_assoc,orbit_step inv,ih]

theorem coeff_bound (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ] (n : ℤ) :
    ‖coefficient μ n‖ ≤ 1 := by
  unfold coefficient
  calc
    _ ≤ ∫ x,‖fourier n x‖ ∂μ := norm_integral_le_integral_norm _
    _ = _ := by simp [fourier_apply,Circle.norm_coe]

end Arxiv.id2303_01089.LacunaryEnergy
end

/- Balanced ternary digits give distinct frequencies in a single finite interval. -/
noncomputable section
open Finset
namespace Arxiv.id2303_01089.LacunaryEnergy

def digit (d : Fin 3) : ℤ := (d.val:ℤ)-1
def frequency {L : ℕ} (b : ℕ) (w : Fin L → Fin 3) := ∑ i,digit (w i)*(b:ℤ)^i.val
def digits {L : ℕ} (w : Fin L → Fin 3) := List.ofFn (fun i => (w i).val)

theorem ofDigits_sum (b : ℕ) {L : ℕ} (w : Fin L → Fin 3) :
    Nat.ofDigits b (digits w)=∑ i,(w i).val*b^i.val := by
  induction L with
  | zero => simp [digits]
  | succ L ih =>
    rw [digits,List.ofFn_succ,Nat.ofDigits_cons,Fin.sum_univ_succ]
    change (w 0).val+b*Nat.ofDigits b (digits fun i : Fin L => w i.succ)=_
    rw [ih,Finset.mul_sum]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
    congr 1
    exact sum_congr rfl (fun _ _ => by ring)

theorem shifted_sum {L : ℕ} (b : ℕ) (w : Fin L → Fin 3) :
    frequency b w+∑ i : Fin L,(b:ℤ)^i.val=((Nat.ofDigits b (digits w):ℕ):ℤ) := by
  rw [ofDigits_sum,Nat.cast_sum]
  push_cast
  rw [frequency,←sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by unfold digit;ring)

theorem digit_range {L b : ℕ} (hb : 3 ≤ b) (w : Fin L → Fin 3) :
    ∀ d∈digits w,d<b := by
  intro d hd
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  exact lt_of_lt_of_le (w i).isLt hb

theorem injective_frequency {L b : ℕ} (hb : 3 ≤ b) :
    Function.Injective (frequency (L:=L) b) := by
  intro u v h
  have eu := shifted_sum b u
  have ev := shifted_sum b v
  have eq : Nat.ofDigits b (digits u)=Nat.ofDigits b (digits v) := by omega
  have ls := Nat.ofDigits_inj_of_len_eq (by omega : 1 < b) (by simp [digits]) (digit_range hb u) (digit_range hb v) eq
  have funcs := List.ofFn_injective ls
  exact funext (fun i => Fin.ext (congrFun funcs i))

theorem frequency_bound {L b : ℕ} (hb : 3 ≤ b) (w : Fin L → Fin 3) :
    |frequency b w| ≤ (b:ℤ)^L := by
  let ones := fun _ : Fin L => (1 : Fin 3)
  have f0 : frequency b ones=0 := by simp [frequency,ones,digit]
  have n (u : Fin L → Fin 3) : Nat.ofDigits b (digits u)<b^L := by
    simpa [digits] using Nat.ofDigits_lt_base_pow_length (by omega : 1 < b) (digit_range hb u)
  have h := shifted_sum b w
  have h0 := shifted_sum b ones
  rw [f0,zero_add] at h0
  have a := n ones
  have c := n w
  rw [abs_le]
  have A : ((Nat.ofDigits b (digits ones):ℕ):ℤ)<(b:ℤ)^L := by exact_mod_cast a
  have C : ((Nat.ofDigits b (digits w):ℕ):ℤ)<(b:ℤ)^L := by exact_mod_cast c
  omega

end Arxiv.id2303_01089.LacunaryEnergy
end

/- The squared coefficient norm and Fourier expansion of a finite lacunary Riesz product. -/
noncomputable section
open Finset Real Complex AddCircle MeasureTheory
namespace Arxiv.id2303_01089.LacunaryEnergy

def multiplier (t : ℝ) (z : ℂ) (d : Fin 3) : ℂ :=
  if d=0 then (t/2:ℝ)*star z else if d=1 then 1 else (t/2:ℝ)*z

def amplitude {L : ℕ} (t : ℝ) (z : ℂ) (u : Fin L → Fin 3) : ℂ := ∏ i,multiplier t z (u i)

theorem square_mass {L : ℕ} {z : ℂ} (hz : ‖z‖=1) (t : ℝ) :
    (∑ u : Fin L → Fin 3,‖amplitude t z u‖^2)=(1+t^2/2)^L := by
  have row : (∑ d : Fin 3,‖multiplier t z d‖^2)=1+t^2/2 := by
    rw [Fin.sum_univ_three]
    simp [multiplier,norm_mul,hz,sq_abs]
    <;> ring_nf <;> rw [sq_abs]
  have split (u : Fin L → Fin 3) : ‖amplitude t z u‖^2=∏ i,‖multiplier t z (u i)‖^2 := by
    rw [amplitude,norm_prod,Finset.prod_pow]
  simp_rw [split]
  rw [←Fintype.prod_sum (fun (_ : Fin L) (d : Fin 3) => ‖multiplier t z d‖^2)]
  simp [row]

theorem one_factor (t : ℝ) (z : ℂ) (n : ℤ) (x : UnitAddCircle) :
    (1+t*(z*fourier n x).re : ℝ) =
      (∑ d : Fin 3,multiplier t z d*fourier (digit d*n) x : ℂ) := by
  rw [Fin.sum_univ_three]
  have neg : digit 0=(-1:ℤ) := by decide
  have zero : digit 1=0 := by decide
  have pos : digit 2=1 := by decide
  simp only [neg,zero,pos,neg_one_mul,zero_mul,one_mul,fourier_neg,fourier_zero,mul_one]
  simp [multiplier,Complex.mul_re]
  apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring

theorem polynomial (b : ℕ) (m : ℤ) (L : ℕ) (t : ℝ) (z : ℂ) (x : UnitAddCircle) :
    (((∏ i : Fin L,(1+t*(z*fourier (m*(b:ℤ)^i.val) x).re)) : ℝ) : ℂ) =
      ∑ u : Fin L → Fin 3,amplitude t z u*fourier (m*frequency b u) x := by
  push_cast only [Complex.ofReal_prod]
  simp_rw [one_factor]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro u _
  rw [Finset.prod_mul_distrib,amplitude]
  congr 1
  have eq : m*frequency b u=∑ i : Fin L,digit (u i)*(m*(b:ℤ)^i.val) := by
    rw [frequency,Finset.mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [eq]
  let f := fun i : Fin L => digit (u i)*(m*(b:ℤ)^i.val)
  have prod (s : Finset (Fin L)) : ∏ i∈s,fourier (f i) x=fourier (∑ i∈s,f i) x := by
    induction s using Finset.induction_on with
    | empty => simp [fourier_zero]
    | insert a s h ih => rw [prod_insert h,sum_insert h,ih,fourier_add]
  exact prod univ

end Arxiv.id2303_01089.LacunaryEnergy
end

/- A product of bounded tests with the same positive mean has exponentially large expectation. -/
noncomputable section
open Real MeasureTheory Finset
namespace Arxiv.id2303_01089.LacunaryEnergy

theorem log_tilt {x : ℝ} (half : -(1/2:ℝ) ≤ x) :
    x-2*x^2 ≤ Real.log (1+x) := by
  have p : 0 < 1+x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at h
  have base : 1-(1+x)⁻¹ ≤ Real.log (1+x) := by linarith
  apply le_trans _ base
  rw [inv_eq_one_div,le_sub_iff_add_le,←le_sub_iff_add_le',div_le_iff₀ p]
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)]

def tiltProduct {X : Type*} {L : ℕ} (Y : Fin L → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  Finset.univ.prod (fun i : Fin L => 1+t*Y i x)

theorem product_tilt {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {L : ℕ} (Y : Fin L → X → ℝ) {a t : ℝ} (tp : 0 ≤ t) (th : t ≤ 1/2)
    (bound : ∀ i x,|Y i x| ≤ 1) (iY : ∀ i,Integrable (Y i) μ)
    (mean : ∀ i,∫ x,Y i x ∂μ=a)
    (iP : Integrable (tiltProduct Y t) μ) :
    Real.exp ((L:ℝ)*(t*a-2*t^2)) ≤ (∫ x : X,tiltProduct Y t x ∂μ) := by
  let S := fun x : X => (∑ i,t*Y i x)- (L:ℝ)*(2*t^2)
  let m := (L:ℝ)*(t*a-2*t^2)
  have iS : Integrable S μ := (integrable_finsetSum _ (fun i _ => (iY i).const_mul t)).sub (integrable_const _)
  have integralS : ∫ x,S x ∂μ=m := by
    dsimp [S,m]
    rw [integral_sub (integrable_finsetSum _ (fun i _ => (iY i).const_mul t)) (integrable_const _),
      integral_finsetSum _ (fun i _ => (iY i).const_mul t)]
    simp [integral_const_mul,mean];ring
  have term (x : X) (i : Fin L) : t*Y i x-2*t^2 ≤ Real.log (1+t*Y i x) := by
    have b := abs_le.mp (bound i x)
    have low := mul_le_mul_of_nonneg_left b.1 tp
    have absb : |t*Y i x| ≤ t := by rw [abs_mul,abs_of_nonneg tp];exact mul_le_of_le_one_right tp (bound i x)
    have sq := sq_le_sq₀ (abs_nonneg _) tp |>.mpr absb
    rw [sq_abs] at sq
    exact le_trans (by linarith) (log_tilt (by linarith))
  have le (x : X) : Real.exp m*(1+(S x-m)) ≤ tiltProduct Y t x := by
    have logs : S x ≤ ∑ i,Real.log (1+t*Y i x) := by
      have h := sum_le_sum (s:=(univ : Finset (Fin L))) (fun i _ => term x i)
      simpa only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,S,mul_assoc] using h
    have ep := Real.exp_le_exp.mpr logs
    rw [Real.exp_sum] at ep
    have pos (i : Fin L) : 0 < 1+t*Y i x := by
      have lo := mul_le_mul_of_nonneg_left (abs_le.mp (bound i x)).1 tp
      linarith
    simp only [Real.exp_log (pos _)] at ep
    have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (S x-m)) (Real.exp_nonneg m)
    rw [←Real.exp_add,add_sub_cancel] at e
    change _ ≤ (∏ i : Fin L, (1+t*Y i x))
    rw [add_comm (1:ℝ) (S x-m)]
    exact e.trans ep
  have ih : Integrable (fun x => Real.exp m*(1+(S x-m))) μ :=
    ((integrable_const (1:ℝ)).add (iS.sub (integrable_const m))).const_mul _
  have H := integral_mono ih iP le
  have iSm : Integrable (fun x : X => S x-m) μ := iS.sub (integrable_const m)
  rw [integral_const_mul,integral_add (integrable_const (1:ℝ)) iSm,
    integral_sub iS (integrable_const _),integralS] at H
  simpa [m] using H

end Arxiv.id2303_01089.LacunaryEnergy
end

#print axioms Arxiv.id2303_01089.LacunaryEnergy.orbit_step
#print axioms Arxiv.id2303_01089.LacunaryEnergy.orbit_power
#print axioms Arxiv.id2303_01089.LacunaryEnergy.coeff_bound
#print axioms Arxiv.id2303_01089.LacunaryEnergy.ofDigits_sum
#print axioms Arxiv.id2303_01089.LacunaryEnergy.shifted_sum
#print axioms Arxiv.id2303_01089.LacunaryEnergy.digit_range
#print axioms Arxiv.id2303_01089.LacunaryEnergy.injective_frequency
#print axioms Arxiv.id2303_01089.LacunaryEnergy.frequency_bound
#print axioms Arxiv.id2303_01089.LacunaryEnergy.square_mass
#print axioms Arxiv.id2303_01089.LacunaryEnergy.one_factor
#print axioms Arxiv.id2303_01089.LacunaryEnergy.polynomial
#print axioms Arxiv.id2303_01089.LacunaryEnergy.log_tilt
#print axioms Arxiv.id2303_01089.LacunaryEnergy.product_tilt
