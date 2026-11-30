import Mathlib

/-! # Equal-exponent Hölder for a two-point mixture -/

open Finset Real

namespace Green39TwoPointHolder

theorem mix {ι : Type*} (D : Finset ι) (x y : ι → ℝ) {w p q : ℝ}
    (wp : 0<w) (norm : (D.card:ℝ)*w=1) (pp : 0<p) (qp : 0<q)
    (hx : ∀ i∈D, 0≤x i) (hy : ∀ i∈D, 0≤y i) :
    p*(∏ i∈D, (x i)^w)+q*(∏ i∈D, (y i)^w) ≤ ∏ i∈D, (p*x i+q*y i)^w := by
  classical
  let b := fun i => p*x i+q*y i
  have bn : ∀ i∈D, 0≤b i := fun i hi => add_nonneg (mul_nonneg pp.le (hx i hi)) (mul_nonneg qp.le (hy i hi))
  by_cases zero : ∃ i∈D, b i=0
  · obtain ⟨i,hi,eq⟩ := zero
    have pair := (add_eq_zero_iff_of_nonneg (mul_nonneg pp.le (hx i hi)) (mul_nonneg qp.le (hy i hi))).mp eq
    have xx : x i=0 := (mul_eq_zero.mp pair.1).resolve_left pp.ne'
    have yy : y i=0 := (mul_eq_zero.mp pair.2).resolve_left qp.ne'
    have px : (∏ j∈D, (x j)^w)=0 := prod_eq_zero hi (by rw [xx,zero_rpow wp.ne'])
    have py : (∏ j∈D, (y j)^w)=0 := prod_eq_zero hi (by rw [yy,zero_rpow wp.ne'])
    rw [px,py,mul_zero,mul_zero,zero_add]
    exact prod_nonneg fun j hj => rpow_nonneg (bn j hj) _
  have bp : ∀ i∈D, 0<b i := fun i hi => (bn i hi).lt_of_ne' fun e => zero ⟨i,hi,e⟩
  let Z := ∏ i∈D, (b i)^w
  have zn : 0≤Z := prod_nonneg fun i hi => rpow_nonneg (bn i hi) _
  have aux (f : ι → ℝ) (hf : ∀ i∈D, 0≤f i) :
      (∏ i∈D, (f i)^w) ≤ (∑ i∈D, w*(f i/b i))*Z := by
    have gm := geom_mean_le_arith_mean_weighted D (fun _ => w) (fun i => f i/b i)
      (fun _ _ => wp.le) (by simpa using norm) (fun i hi => div_nonneg (hf i hi) (bn i hi))
    apply le_trans _ (mul_le_mul_of_nonneg_right gm zn)
    apply le_of_eq
    unfold Z
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    rw [div_rpow (hf i hi) (bn i hi),div_mul_cancel₀ _ (rpow_pos_of_pos (bp i hi) _).ne']
  have tot : p*(∑ i∈D, w*(x i/b i))+q*(∑ i∈D, w*(y i/b i))=1 := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    calc
      _ = ∑ _i∈D, w := by
        apply sum_congr rfl
        intro i hi
        calc
          _ = w*((p*x i+q*y i)/b i) := by ring
          _ = w := by change w*(b i/b i)=w;rw [div_self (bp i hi).ne',mul_one]
      _ = 1 := by simpa using norm
  calc
    _ ≤ p*((∑ i∈D, w*(x i/b i))*Z)+q*((∑ i∈D, w*(y i/b i))*Z) :=
      add_le_add (mul_le_mul_of_nonneg_left (aux x hx) pp.le) (mul_le_mul_of_nonneg_left (aux y hy) qp.le)
    _ = (p*(∑ i∈D, w*(x i/b i))+q*(∑ i∈D, w*(y i/b i)))*Z := by ring
    _ = _ := by rw [tot,one_mul]

#print axioms mix

end Green39TwoPointHolder
