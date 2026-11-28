import Green33GrowingCrossDensity
import Green33FiniteProductVariance
import Green33SlideProbability

/-! Concentration at every growing quotient, including even orders. -/
open Finset Filter Green33LayerSlides Green33SlideConcentration
open scoped Pointwise Topology BigOperators
namespace Green33SlideFloor
variable {H:Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {m:ℕ+}

omit [Fintype H] in
private theorem one_side (π:H→+ZMod m) (T:Finset H) (c:ZMod m) (h g:ZMod m→π.ker)
    (agree:∀ j,j≠c → h j=g j) :
    (displaced π T h+displaced π T h).card≤(displaced π T g+displaced π T g).card+(layer π T c).card*T.card := by
  let L:=(layer π T c).image (fun a=>a+(h c:H))
  let A:=displaced π T h
  let B:=displaced π T g
  have parts (a:H) (ha:a∈A):a∈L ∨ a∈B:=by
    obtain ⟨x,hx,rfl⟩:=mem_image.mp ha
    by_cases eq:π x=c
    · left
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,eq⟩,by rw [eq]⟩
    · right
      exact mem_image.mpr ⟨x,hx,by rw [agree _ eq]⟩
  have sub:A+A⊆(B+B)∪(L+A):=by
    intro y hy
    obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp hy
    rw [mem_union]
    rcases parts a ha with la|ba
    · exact Or.inr (add_mem_add la hb)
    · rcases parts b hb with lb|bb
      · exact Or.inr ((add_comm b a) ▸ add_mem_add lb ha)
      · exact Or.inl (add_mem_add ba bb)
  have lc:L.card≤(layer π T c).card:=card_image_le
  have ac:A.card≤T.card:=card_image_le
  exact ((card_le_card sub).trans (card_union_le ..)).trans (Nat.add_le_add_left
    (card_add_le.trans (Nat.mul_le_mul lc ac)) _)

theorem coverage_lipschitz (π:H→+ZMod m) (T:Finset H) (c:ZMod m) (h g:ZMod m→π.ker)
    (agree:∀ j,j≠c → h j=g j) :
    |coverage π T h-coverage π T g|≤((layer π T c).card:ℝ)*T.card/Fintype.card H := by
  have hi:=one_side π T c h g agree
  have lo:=one_side π T c g h (fun j ne=>(agree j ne).symm)
  unfold coverage
  rw [←sub_div,abs_div,abs_of_nonneg (by positivity : (0:ℝ)≤Fintype.card H)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply abs_le.mpr
  constructor
  · linarith only [show ((displaced π T g+displaced π T g).card:ℝ)≤
      (displaced π T h+displaced π T h).card+((layer π T c).card:ℝ)*T.card by exact_mod_cast lo]
  · linarith only [show ((displaced π T h+displaced π T h).card:ℝ)≤
      (displaced π T g+displaced π T g).card+((layer π T c).card:ℝ)*T.card by exact_mod_cast hi]

theorem slide_variance_bound (π:H→+ZMod m) (T:Finset H) :
    variance (coverage π T)≤((T.card:ℝ)^2/Fintype.card H)*(squareLoad π T/Fintype.card H)/4 := by
  have v:=bounded_variance (fun c=>((layer π T c).card:ℝ)*T.card/Fintype.card H)
    (coverage π T) (coverage_lipschitz π T)
  apply v.trans_eq
  unfold squareLoad
  simp_rw [div_pow,mul_pow]
  rw [←sum_div,←sum_mul]
  ring
#print axioms coverage_lipschitz
#print axioms slide_variance_bound

theorem mean_expect (π:H→+ZMod m) (T:Finset H) : (𝔼 h,coverage π T h)=meanCoverage π T := by
  rw [expect_eq_sum_div_card]
  simp only [coverage,meanCoverage,←sum_div,card_univ,Fintype.card_fun,ZMod.card,Nat.cast_pow,div_div]

theorem tail_variance (π:H→+ZMod m) (T:Finset H) (ε:ℝ) (ep:0≤ε) :
    slideTail π T (meanCoverage π T) ε*ε^2≤variance (coverage π T) := by
  let f:=coverage π T
  let μ:=meanCoverage π T
  let S:=univ.filter fun h=>ε≤|f h-μ|
  have le:(S.card:ℝ)*ε^2≤∑ h,(f h-μ)^2:=by
    calc
      _=∑ _h∈S,ε^2:=by simp
      _≤∑ h∈S,(f h-μ)^2:=sum_le_sum fun h hh=>by
        simpa only [sq_abs] using pow_le_pow_left₀ ep (mem_filter.mp hh).2 2
      _≤_:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros;positivity)
  have e:=center_identity f μ
  have mean:(𝔼 h,f h)=μ:=mean_expect π T
  rw [mean,sub_self,zero_pow (by decide : 2≠0),add_zero,expect_eq_sum_div_card] at e
  simp only [card_univ,Fintype.card_fun,ZMod.card,Nat.cast_pow] at e
  rw [←e]
  change (S.card:ℝ)/_*_≤_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right le (by positivity)
#print axioms tail_variance

variable {ι:Type*} {l:Filter ι}
theorem growing_concentration (n m:ι→ℕ+) (T:∀ i,Finset (ZMod (n i)))
    (π:∀ i,ZMod (n i)→+ZMod (m i)) (onto:∀ i,Function.Surjective (π i))
    (grow:Tendsto (fun i=>(n i).val) l atTop) (quot:Tendsto (fun i=>(m i).val) l atTop)
    (full:∀ i,T i+T i=univ) (crit:Tendsto (fun i=>((T i).card:ℝ)/Real.sqrt (n i)) l (𝓝 (Real.sqrt 2))) :
    ∀ ε:ℝ,0<ε → Tendsto (fun i=>slideTail (π i) (T i) (meanCoverage (π i) (T i)) ε) l (𝓝 0) := by
  intro ε ep
  have cap:=((Green33TailEnergy.card_limits n (fun i=>(T i).card) grow crit).2.mul
    (layer_square_small n m T π onto grow quot full crit)).div_const 4
  have small:=cap.div_const (ε^2)
  simp only [mul_zero,zero_div] at small
  apply squeeze_zero (fun i=>by unfold slideTail;positivity) _ small
  intro i
  apply (le_div_iff₀ (sq_pos_of_pos ep)).mpr
  exact (tail_variance (π i) (T i) ε ep.le).trans (by simpa only [ZMod.card] using slide_variance_bound (π i) (T i))
#print axioms growing_concentration

/-- For any growing quotient orders, including even ones, a vanishing
fraction of slides cover at most 1−1/e−ε of a full critical cyclic basis. -/
theorem typical_survival_floor (n m:ι→ℕ+) (T:∀ i,Finset (ZMod (n i)))
    (π:∀ i,ZMod (n i)→+ZMod (m i)) (onto:∀ i,Function.Surjective (π i))
    (grow:Tendsto (fun i=>(n i).val) l atTop) (quot:Tendsto (fun i=>(m i).val) l atTop)
    (full:∀ i,T i+T i=univ) (crit:Tendsto (fun i=>((T i).card:ℝ)/Real.sqrt (n i)) l (𝓝 (Real.sqrt 2)))
    (ε:ℝ) (ep:0<ε) :
    Tendsto (fun i=>((univ.filter fun h=>coverage (π i) (T i) h≤1-Real.exp (-1)-ε).card:ℝ)/
      (Fintype.card (π i).ker:ℝ)^(m i).val) l (𝓝 0) := by
  have half:0<ε/2:=by positivity
  have means:=growing_mean_floor n m T π onto grow quot full crit _ half
  have conc:=growing_concentration n m T π onto grow quot full crit _ half
  apply squeeze_zero' (Eventually.of_forall fun _=>by positivity) _ conc
  filter_upwards [means] with i lower
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro h hh
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have bad:coverage (π i) (T i) h≤1-Real.exp (-1)-ε:=(mem_filter.mp hh).2
  have ab:=neg_le_abs (coverage (π i) (T i) h-meanCoverage (π i) (T i))
  linarith
#print axioms typical_survival_floor

end Green33SlideFloor
