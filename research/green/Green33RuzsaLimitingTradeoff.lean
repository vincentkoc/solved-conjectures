import Green33RuzsaCyclicCarrier

/-! Limits of the finite Ruzsa carrier estimate, in the normalization of Green 33. -/
namespace Green33RuzsaRows
open Finset Filter
open scoped Pointwise Topology

private theorem normalize {p s n h u : ℕ} (pp : 0<p)
    (fin : (2*p+u)*p+4*u^2≤(n+10)*p+8*h+8*u*n+4*u+2*p*(160*s+17)) :
    2+(u:ℝ)/p+4*((u:ℝ)/p)^2≤(n:ℝ)/p+8*((h:ℝ)/p^2)+
      8*((u:ℝ)/p)*((n:ℝ)/p)+4*((u:ℝ)/p)/p+(44+320*(s:ℝ))/(p:ℝ) := by
  have nz : (p:ℝ)≠0 := by positivity
  have e : (2*(p:ℝ)+u)*p+4*(u:ℝ)^2≤((n:ℝ)+10)*p+8*h+8*(u:ℝ)*n+4*u+2*p*(160*(s:ℝ)+17) := by
    exact_mod_cast fin
  apply (mul_le_mul_iff_left₀ (by positivity : 0<(p:ℝ)^2)).mp
  calc (2+(u:ℝ)/p+4*((u:ℝ)/p)^2)*(p:ℝ)^2 = (2*(p:ℝ)+u)*p+4*(u:ℝ)^2 := by field_simp
       _ ≤ _ := e
       _ = _ := by field_simp;ring

theorem error_limit {p : ℕ→ℕ} (grow : Tendsto p atTop atTop) :
    Tendsto (fun i => (44+320*((p i).sqrt:ℝ))/(p i:ℝ)) atTop (𝓝 0) := by
  have big : Tendsto (fun i => (p i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have rt : Tendsto (fun i => 1/Real.sqrt (p i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp big)
  have tiny : Tendsto (fun i => ((p i).sqrt:ℝ)/(p i:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ rt
    filter_upwards [tendsto_atTop.mp grow 1] with i hp
    have sp : 0<Real.sqrt (p i:ℝ) := by positivity
    have le : ((p i).sqrt:ℝ)≤Real.sqrt (p i:ℝ) :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.sqrt_le' (p i))
    rw [div_le_div_iff₀ (by positivity) sp]
    simpa only [Real.mul_self_sqrt (by positivity : 0≤(p i:ℝ)),one_mul] using
      mul_le_mul_of_nonneg_right le sp.le
  have other : Tendsto (fun i => 44/(p i:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop big
  simpa only [add_div,mul_div_assoc,mul_zero,add_zero] using other.add (tiny.const_mul 320)

private theorem numerical_limit {p n h u : ℕ→ℕ} {a : ℝ} (grow : Tendsto p atTop atTop)
    (size : Tendsto (fun i => (n i:ℝ)/(p i:ℝ)) atTop (𝓝 a))
    (holes : Tendsto (fun i => (h i:ℝ)/(p i:ℝ)^2) atTop (𝓝 0))
    (sub : ∀ i,u i≤n i)
    (bounds : ∀ᶠ i in atTop,
      (2*p i+u i)*p i+4*(u i)^2≤(n i+10)*p i+8*h i+8*u i*n i+4*u i+2*p i*(160*(p i).sqrt+17)) :
    let z := liminf (fun i => (u i:ℝ)/(p i:ℝ)) atTop
    2+z+4*z^2≤a+8*z*a := by
  let U (i : ℕ) := (u i:ℝ)/(p i:ℝ)
  have lower : atTop.IsBoundedUnder (·≥·) U := isBoundedUnder_of ⟨0,fun _ => by unfold U;positivity⟩
  have upper : atTop.IsBoundedUnder (·≤·) U := by
    refine ⟨a+1,?_⟩
    change ∀ᶠ i : ℕ in atTop,U i≤a+1
    filter_upwards [size.eventually_lt_const (show a<a+1 by linarith)] with i hi
    exact (div_le_div_of_nonneg_right (by exact_mod_cast sub i) (by positivity)).trans hi.le
  obtain ⟨j,zg,jg⟩ := exists_seq_tendsto_liminf upper.isCoboundedUnder_ge lower
  have ag := size.comp jg
  have no := holes.comp jg
  have big := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (grow.comp jg)
  have small := (error_limit grow).comp jg
  have left := ((tendsto_const_nhds (x:=(2:ℝ))).add zg).add ((zg.pow 2).const_mul 4)
  have right := (((ag.add (no.const_mul 8)).add ((zg.const_mul 8).mul ag)).add
    ((zg.const_mul 4).div_atTop big)).add small
  simp only [mul_zero,add_zero] at right
  apply le_of_tendsto_of_tendsto left right
  filter_upwards [jg.eventually bounds,tendsto_atTop.mp (grow.comp jg) 1] with i hi hp
  exact normalize hp hi

theorem order_ratio {p : ℕ→ℕ} [∀ i,Fact (p i).Prime] (grow : Tendsto p atTop atTop) :
    Tendsto (fun i => ((order (p i):ℕ):ℝ)/(p i:ℝ)^2) atTop (𝓝 1) := by
  have big : Tendsto (fun i => (p i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have inv : Tendsto (fun i => 1/(p i:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop big
  apply (show Tendsto (fun i => 1-1/(p i:ℝ)) atTop (𝓝 1) by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub inv).congr
  intro i
  have hp := (Fact.out : (p i).Prime).one_le
  have nz : (p i:ℝ)≠0 := by positivity
  change 1-1/(p i:ℝ)=(((p i-1)*p i:ℕ):ℝ)/(p i:ℝ)^2
  push_cast [Nat.cast_sub hp]
  field_simp

/-- For density-one two-covers of order p(p−1) and normalized size tending
to a, the lower limit z of the outside label count divided by p satisfies
2+z+4z² ≤ a+8az. Centers, shifts and cyclic coordinates may all vary. -/
theorem cyclic_tradeoff {p : ℕ→ℕ} [∀ i,Fact (p i).Prime] (grow : Tendsto p atTop atTop)
    (e : ∀ i,ZMod (order (p i)) ≃+ Space (ZMod (p i)))
    (b t : ∀ i,ZMod (order (p i))) (A : ∀ i,Finset (ZMod (order (p i)))) {a : ℝ}
    (size : Tendsto (fun i => ((A i).card:ℝ)/Real.sqrt ((order (p i):ℕ):ℝ)) atTop (𝓝 a))
    (cover : Tendsto (fun i => ((univ\(A i+A i)).card:ℝ)/((order (p i):ℕ):ℝ)) atTop (𝓝 0)) :
    let z := liminf (fun i => ((A i\carrierAt (e i) (b i) (t i)).card:ℝ)/(p i:ℝ)) atTop
    2+z+4*z^2≤a+8*z*a := by
  have rat := order_ratio grow
  have sr : Tendsto (fun i => Real.sqrt ((order (p i):ℕ):ℝ)/(p i:ℝ)) atTop (𝓝 1) := by
    have eq (i) : Real.sqrt (((order (p i):ℕ):ℝ)/(p i:ℝ)^2)=Real.sqrt ((order (p i):ℕ):ℝ)/(p i:ℝ) := by
      rw [Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
    simpa only [eq,Real.sqrt_one] using rat.sqrt
  have ns := size.mul sr
  have hs := cover.mul rat
  have n (i) : (Real.sqrt ((order (p i):ℕ):ℝ))≠0 := by positivity
  have q (i) : ((order (p i):ℕ):ℝ)≠0 := by positivity
  simp only [div_mul_div_cancel₀ (n _),mul_one] at ns
  simp only [div_mul_div_cancel₀ (q _),mul_one] at hs
  apply numerical_limit grow ns hs (fun i => card_le_card (sdiff_subset ..))
  filter_upwards [tendsto_atTop.mp grow 256] with i hi
  exact transported_rigidity hi (e i) (b i) (t i) (A i)

#print axioms error_limit
#print axioms order_ratio
#print axioms cyclic_tradeoff
end Green33RuzsaRows
