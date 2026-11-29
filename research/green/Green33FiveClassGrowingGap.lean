import Green33CyclicComplementExcess
import Green33FiveCyclicComplements

/-! Three consecutive quotient classes modulo five incur a growing additive
penalty above the leading constant, uniformly in the cyclic cofactor. -/

namespace Green33Projection

open Finset Filter Green33MixedKernel Green33DiagonalLift
open scoped Pointwise Classical Topology

private theorem gap_to_costs {b c x h : ℝ} (bp : 1 ≤ b) (xp : 0 ≤ x) (hh : 0 ≤ h)
    (order : x^2 ≤ b^2+2) (cover : x^2 ≤ 2*b*c) (budget : 2*b+c ≤ 5*x/2+h) :
    b^2 ≤ x^2+2*(h+1)*b ∧ b*c ≤ x^2/2+2*(h+1)*b := by
  have bl : 0 < b := by linarith
  have xsmall : x ≤ b+1 := by
    apply (sq_le_sq₀ xp (by linarith)).mp
    nlinarith only [bp,order]
  have tangent : 2*x ≤ b+2*c := by
    apply le_of_mul_le_mul_left (a:=b) _ bl
    nlinarith only [sq_nonneg (b-x),cover]
  have bun : b ≤ x+h := by linarith
  constructor
  · rcases le_total b x with small|big
    · have := pow_le_pow_left₀ bl.le small 2
      nlinarith only [this,mul_nonneg (by linarith : 0 ≤ h+1) bl.le]
    have prod := mul_le_mul_of_nonneg_right (show b-x ≤ h by linarith) (by linarith : 0 ≤ b+x)
    nlinarith only [prod,mul_nonneg hh (sub_nonneg.mpr big),bl]
  · have csmall : c+b/2-x ≤ 2*(h+1) := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right csmall bl.le, sq_nonneg (x-b)]

theorem five_class_gap_budget (n : ℕ+) (A : Finset (ZMod (5*n.val)))
    (full : A+A=univ) (support : ∀ x∈A,reduction 5 n x∈fiveLabels)
    (h : ℝ) (hh : 0 ≤ h) (budget : (A.card:ℝ) ≤ 5*Real.sqrt (2*n.val)/2+h) :
    2*(n.val:ℝ) ≤ (768*(2*h+3))^12+2 := by
  obtain ⟨B,C,BB,BC,sz⟩ := (cyclic_five_budget n A.card).mp ⟨A,full,support,le_rfl⟩
  have mixed := card_add_le (s:=B) (t:=C)
  rw [BC,card_univ,ZMod.card] at mixed
  have order := Green33ReflectionRigidity.order_bound B BB
  rw [ZMod.card] at order
  have bp : 1 ≤ B.card := by
    obtain ⟨b,hb,_,_,_⟩ := mem_add.mp (show (0:ZMod n)∈B+B from BB ▸ mem_univ _)
    exact card_pos.mpr ⟨b,hb⟩
  let x := Real.sqrt (2*(n.val:ℝ))
  have xs : x^2=2*(n.val:ℝ) := Real.sq_sqrt (by positivity)
  have mixR : (n.val : ℝ) ≤ B.card*C.card := by exact_mod_cast mixed
  have ordR : 2*(n.val:ℝ) ≤ (B.card:ℝ)^2+2 := by exact_mod_cast order
  have szR : 2*(B.card:ℝ)+C.card ≤ A.card := by exact_mod_cast sz
  obtain ⟨d,e⟩ := gap_to_costs (b := (B.card:ℝ)) (c := (C.card:ℝ)) (x := x)
    (by exact_mod_cast bp) (Real.sqrt_nonneg _) hh (xs.trans_le ordR)
    (by nlinarith only [xs,mixR]) (szR.trans budget)
  have gain := cyclic_power_budget n B C BB BC (2*(h+1)) (by linarith)
    (by linarith only [d,xs]) (by linarith only [e,xs])
  calc
    _ ≤ _ := ordR
    _ ≤ ((768*(2*(h+1)+1))^6)^2+2 := by gcongr
    _ = _ := by ring

theorem five_class_gap_tendsto {ι : Type*} (l : Filter ι) (n : ι → ℕ+)
    (A : (i : ι) → Finset (ZMod (5*(n i).val))) (full : ∀ i, A i+A i=univ)
    (support : ∀ i x, x∈A i → reduction 5 (n i) x∈fiveLabels)
    (growth : Tendsto (fun i => ((n i).val:ℝ)) l atTop) :
    Tendsto (fun i => ((A i).card:ℝ) - 5*Real.sqrt (2*(n i).val)/2) l atTop := by
  apply tendsto_atTop.mpr
  intro H
  let h := max H 0
  have hh : 0 ≤ h := le_max_right ..
  filter_upwards [tendsto_atTop.mp growth ((768*(2*h+3))^12+3)] with i hi
  by_contra! small
  have hh' : H ≤ h := le_max_left ..
  have bound := five_class_gap_budget (n i) (A i) (full i) (support i) h hh
    (by linarith only [small,hh'])
  have pos : (0:ℝ) ≤ (768*(2*h+3))^12 := by positivity
  linarith only [bound,hi,pos]

#print axioms five_class_gap_budget
#print axioms five_class_gap_tendsto

end Green33Projection
