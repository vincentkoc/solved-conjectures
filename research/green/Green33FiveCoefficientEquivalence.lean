import Green33FiveEndpointStability
import Green33ComplementSecondOrder
import Green33DiagonalCoefficientTransfer

/-! Attainment of the critical three-class coefficient is equivalent to
simultaneous optimal kernel bases and asymptotically efficient translates. -/
namespace Green33MixedKernel
open Finset Filter Green33DiagonalLift
open scoped Classical Pointwise Topology

def criticalComplements : Prop := ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ+ in atTop,
  ∃ B C : Finset (ZMod n), B+B=univ ∧ B+C=univ ∧
    |(B.card:ℝ)/Real.sqrt n-Real.sqrt 2| < ε ∧
    |(C.card:ℝ)/Real.sqrt n-Real.sqrt 2/2| < ε

private theorem scale_mass (k : ℕ) (n : ℕ+) :
    Real.sqrt 5*((k:ℝ)/Real.sqrt (5*(n:ℝ)))=(k:ℝ)/Real.sqrt n := by
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5)]
  field_simp

private theorem scale_limit : Real.sqrt 5*Real.sqrt (5/2)=5*Real.sqrt 2/2 := by
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 5)]
  have sq5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have sq2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  field_simp
  nlinarith only [sq5,sq2]

theorem five_coefficient_iff :
    maskedCoefficient 5 fiveLabels (Real.sqrt (5/2)) ↔ criticalComplements := by
  have p5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have large : 1 ≤ Real.sqrt 5 := by nlinarith only [p5,Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  constructor
  · intro result ε he
    have grows : Tendsto (fun n : ℕ+ => (n.val:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
    have shrink : Tendsto (fun n : ℕ+ => 2/(n.val:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop grows
    apply ((result (ε/(8*Real.sqrt 5)) (by positivity)).and_eventually
      (shrink.eventually_lt_const (show 0 < ε/8 by positivity))).mono
    rintro n ⟨⟨A,full,support,near⟩,err⟩
    obtain ⟨B,C,BB,BC,budget⟩ := (cyclic_five_budget n A.card).mp ⟨A,full,support,le_rfl⟩
    have order := Green33ReflectionRigidity.order_bound B BB
    have mixed := card_add_le (s:=B) (t:=C)
    rw [BC,card_univ,ZMod.card] at mixed
    rw [ZMod.card] at order
    obtain ⟨bp,base,pairs⟩ := finite_size_inputs _ _ _ n.property order mixed
    refine ⟨B,C,BB,BC,close_pair _ _ _ ε he bp (by positivity) err base pairs ?_⟩
    have realSize : 2*(B.card:ℝ)+C.card ≤ A.card := by exact_mod_cast budget
    have up := (abs_lt.mp near).2
    change (A.card:ℝ)/Real.sqrt (5*(n:ℝ))-Real.sqrt (5/2) < ε/(8*Real.sqrt 5) at up
    have h := mul_lt_mul_of_pos_left up p5
    rw [mul_sub,scale_mass,scale_limit] at h
    have factor : Real.sqrt 5*(ε/(8*Real.sqrt 5))=ε/8 := by field_simp
    rw [factor] at h
    have div := div_le_div_of_nonneg_right realSize (Real.sqrt_nonneg (n:ℝ))
    rw [add_div,mul_div_assoc] at div
    linarith only [div,h]
  · intro result ε he
    apply ((result (ε/4) (by positivity)).and_eventually (eventually_ge_atTop (4:ℕ+))).mono
    rintro n ⟨⟨B,C,BB,BC,bNear,cNear⟩,hn⟩
    obtain ⟨A,full,support,cap⟩ := (cyclic_five_budget n (2*B.card+C.card)).mpr ⟨B,C,BB,BC,le_rfl⟩
    refine ⟨A,full,support,?_⟩
    change |(A.card:ℝ)/Real.sqrt (5*(n:ℝ))-Real.sqrt (5/2)| < ε
    have np : (0:ℝ) < n := by exact_mod_cast n.property
    have floor := cyclic_five_strict n (show 4 ≤ n.val from hn) A full support
    have realFloor : 25*(n:ℝ) < 2*(A.card:ℝ)^2 := by exact_mod_cast floor
    have low : Real.sqrt (5/2) ≤ (A.card:ℝ)/Real.sqrt (5*(n:ℝ)) := by
      apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [div_pow,Real.sq_sqrt (by positivity),le_div_iff₀ (by positivity)]
      linarith only [realFloor]
    rw [abs_of_nonneg (sub_nonneg.mpr low)]
    apply lt_of_mul_lt_mul_left (a:=Real.sqrt 5) _ p5.le
    rw [mul_sub,scale_mass,scale_limit]
    have realCap : (A.card:ℝ) ≤ 2*(B.card:ℝ)+C.card := by exact_mod_cast cap
    have div := div_le_div_of_nonneg_right realCap (Real.sqrt_nonneg (n:ℝ))
    rw [add_div,mul_div_assoc] at div
    linarith only [div,(abs_lt.mp bNear).2,(abs_lt.mp cNear).2,mul_le_mul_of_nonneg_right large he.le,he]

theorem critical_kernel_green (h : criticalComplements) : ordinaryCoefficient (Real.sqrt 2) := by
  intro ε he
  apply (h ε he).mono
  rintro n ⟨B,C,BB,_,near,_⟩
  exact ⟨B,BB,near⟩

/-- The product of the two sizes divided by the group order is the average
number of translates covering a point. -/
def efficientBases : Prop := ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ+ in atTop,
  ∃ B C : Finset (ZMod n), B+B=univ ∧ B+C=univ ∧
    |(B.card:ℝ)/Real.sqrt n-Real.sqrt 2| < ε ∧ |(B.card:ℝ)*C.card/n-1| < ε

private theorem continuous_margin (F : ℝ×ℝ → ℝ) (a b : ℝ)
    (continuous : ContinuousAt F (a,b)) (ε : ℝ) (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℝ, |u-a| < δ → |v-b| < δ → |F (u,v)-F (a,b)| < ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp continuous ε pos
  refine ⟨δ,hδ,fun u v hu hv=>?_⟩
  apply h
  simpa [Prod.dist_eq,Real.dist_eq] using max_lt hu hv

private theorem normalized_product (n : ℕ+) (b c : ℕ) :
    ((b:ℝ)/Real.sqrt n)*((c:ℝ)/Real.sqrt n)=(b:ℝ)*c/n := by
  rw [div_mul_div_comm,←sq,Real.sq_sqrt (by positivity)]

theorem efficiency_iff : criticalComplements ↔ efficientBases := by
  let h := Real.sqrt 2
  have positive : 0 < h := Real.sqrt_pos.mpr (by norm_num)
  have square : h^2=2 := Real.sq_sqrt (by norm_num)
  have half : h*(h/2)=1 := by nlinarith only [square]
  constructor
  · intro result ε he
    obtain ⟨δ,hδ,stability⟩ := continuous_margin (fun p=>p.1*p.2) h (h/2) (by fun_prop) ε he
    apply (result (min ε δ) (lt_min he hδ)).mono
    rintro n ⟨B,C,BB,BC,near,other⟩
    refine ⟨B,C,BB,BC,near.trans_le (min_le_left _ _),?_⟩
    have bound := stability _ _ (near.trans_le (min_le_right _ _)) (other.trans_le (min_le_right _ _))
    simpa only [normalized_product,half] using bound
  · intro result ε he
    have lim : (1:ℝ)/h=h/2 := by field_simp [positive.ne']; nlinarith only [square]
    obtain ⟨δ,hδ,stability⟩ := continuous_margin (fun p=>p.2/p.1) h 1 (by
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      exact positive.ne') ε he
    apply (result (min ε δ) (lt_min he hδ)).mono
    rintro n ⟨B,C,BB,BC,near,other⟩
    refine ⟨B,C,BB,BC,near.trans_le (min_le_left _ _),?_⟩
    have bound := stability _ _ (near.trans_le (min_le_right _ _)) (other.trans_le (min_le_right _ _))
    obtain ⟨x,mem,_,_,_⟩ := mem_add.mp (show (0:ZMod n)∈B+B from BB ▸ mem_univ _)
    have bp : 0 < (B.card:ℝ)/Real.sqrt n :=
      div_pos (by exact_mod_cast card_pos.mpr (show B.Nonempty from ⟨x,mem⟩))
        (Real.sqrt_pos.mpr (by exact_mod_cast n.property))
    change |((B.card:ℝ)*C.card/n)/((B.card:ℝ)/Real.sqrt n)-1/h| < ε at bound
    rw [←normalized_product,mul_div_cancel_left₀ _ bp.ne',lim] at bound
    exact bound

theorem masked_iff_efficient :
    maskedCoefficient 5 fiveLabels (Real.sqrt (5/2)) ↔ efficientBases :=
  five_coefficient_iff.trans efficiency_iff

#print axioms efficiency_iff
#print axioms masked_iff_efficient
#print axioms five_coefficient_iff
#print axioms critical_kernel_green
end Green33MixedKernel
