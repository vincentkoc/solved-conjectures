import Green33GrowingOffsetBands
import Green33AbelianDefectCounts

/-! Uniform dependence on the absolute deficit at a fixed odd prime divisor of the order. -/
namespace Green33UniformSizeWindows
open scoped Classical Topology
open Finset Filter Green33CoreSpectrum Green33AbelianDefect

private theorem scaled_deficit {P:ℕ→ℕ→Prop} (bounds:GrowingWindows P) (W:ℕ→ℕ) (K:ℕ)
    (high:∀ H,W H+1≤K*(H+1)) : GrowingWindows (fun H=>P (W H)) := by
  obtain ⟨D,dn,fit⟩:=bounds
  refine ⟨D*K,mul_nonneg dn (Nat.cast_nonneg _),fun H b V vp=>?_⟩
  have inc:((W H:ℕ):ℝ)+1≤(K:ℝ)*(H+1):=by exact_mod_cast high H
  have scale:0 ≤ intervalScale b V:=(by norm_num : (0:ℝ)≤1).trans (scale_pos b V vp)
  exact (fit (W H) b V vp).trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left inc dn) scale)

/-- A single prime-dependent constant works for every deficit and every translated window. -/
theorem growing_prime (p:ℕ) (prime:p.Prime) (odd:Odd p) : GrowingWindows (fun H=>occursAt H p) := by
  classical
  let pn:ℕ+:=⟨p,prime.pos⟩
  let J:=Fintype.card (Freq (ZMod pn))
  let W (H:ℕ):=63*((H+6)*J)+1
  let half:=cyclic_half pn odd
  let P (S:Finset (Freq (ZMod pn))) (a:ZMod pn):=offsetBand (mask (pattern S) a) (mask (offset half S) a)
  have each (S:Finset (Freq (ZMod pn))) (a:ZMod pn):GrowingWindows (fun H=>P S a (W H)) :=
    scaled_deficit (growing_band _ _) W (378*J+2) (fun H=>by dsimp [W];nlinarith)
  have pats:=GrowingWindows.finite_union univ
    (fun S H k=>∃ a∈(univ:Finset (ZMod pn)),P S a (W H) k)
    (fun S _=>GrowingWindows.finite_union univ _ (fun a _=>each S a))
  obtain ⟨L,encoding⟩:=encode_size_uniform prime odd
  apply (growing_union (growing_initial L) pats).mono
  rintro H k ⟨q,w,dv⟩
  rcases lt_or_ge k (L*(H+1)^2) with small|large
  · exact Or.inl small
  obtain ⟨S,a,z,e,_,he,eq⟩:=encoding H large w dv
  obtain ⟨lo,hi⟩:=mem_Icc.mp he
  refine Or.inr ⟨S,mem_univ _,a,mem_univ _,e,mem_Icc.mpr ⟨?_,?_⟩,z,eq⟩
  · change -(↑(63*((H+6)*J)+1:ℕ):ℤ)≤e
    change -(↑(63*((H+6)*J):ℕ):ℤ)≤e at lo
    omega
  · change e≤(↑(63*((H+6)*J)+1:ℕ):ℤ)
    change e≤(↑(63*((H+6)*J):ℕ):ℤ)+1 at hi
    omega

/-- If the additive deficit is little-o of the square root of the window length,
the proportion of hit sizes tends to zero along every sequence of starts. -/
theorem GrowingWindows.subroot_limit {P:ℕ→ℕ→Prop} (bounds:GrowingWindows P) (H b:ℕ→ℕ)
    (small:Tendsto (fun V:ℕ=>(H V:ℝ)/Real.sqrt V) atTop (𝓝 0)) :
    Tendsto (fun V:ℕ=>(windowCount (P (H V)) (b V) V:ℝ)/V) atTop (𝓝 0) := by
  obtain ⟨C,cn,fit⟩:=bounds
  have grows:Tendsto (fun V:ℕ=>Real.sqrt V) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have inv:Tendsto (fun V:ℕ=>1/Real.sqrt V) atTop (𝓝 0):=by
    simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp grows)
  have hi:Tendsto (fun V:ℕ=>C*((H V:ℝ)/Real.sqrt V+1/Real.sqrt V)) atTop (𝓝 0):=by
    simpa using tendsto_const_nhds.mul (small.add inv)
  apply squeeze_zero' (Eventually.of_forall (fun _=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) _ hi
  filter_upwards [eventually_ge_atTop (1:ℕ)] with V vp
  have vr:0<(V:ℝ):=by exact_mod_cast vp
  have rp:=Real.sqrt_pos.mpr vr
  apply (div_le_iff₀ vr).mpr
  calc
    _ ≤ _ := fit (H V) (b V) V vp
    _ ≤ C*((H V:ℝ)+1)*Real.sqrt V := mul_le_mul_of_nonneg_left (min_le_left ..) (mul_nonneg cn (by positivity))
    _ = _ := by
      field_simp [rp.ne']
      nlinarith only [congrArg (fun x:ℝ=>C*((H V:ℝ)+1)*x) (Real.sq_sqrt vr.le)]

/-- Below the local square-root length, the finite bound loses only a
constant times the allowed deficit, independently of the window length. -/
theorem GrowingWindows.short_intervals {P:ℕ→ℕ→Prop} (bound:GrowingWindows P) :
    ∃ D:ℝ,0≤D ∧ ∀ H b V:ℕ,V^2≤b+1 → (windowCount (P H) b V:ℝ) ≤ D*(H+1) := by
  obtain ⟨C,cn,fit⟩:=bound
  refine ⟨2*C,by positivity,fun H b V cap=>?_⟩
  rcases Nat.eq_zero_or_pos V with rfl|vp
  · simp only [windowCount,range_zero,filter_empty,card_empty,Nat.cast_zero];positivity
  have rr:0<Real.sqrt ((b:ℝ)+1):=Real.sqrt_pos.mpr (by positivity)
  have vl:(V:ℝ)≤Real.sqrt ((b:ℝ)+1):=(Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast cap)
  have div: (V:ℝ)/Real.sqrt ((b:ℝ)+1)≤1:=(div_le_one rr).mpr vl
  have os: outerShape b V≤2:=by unfold outerShape;linarith only [div]
  have sc: intervalScale b V≤2:=(min_le_right ..).trans os
  exact (fit H b V vp).trans (by
    calc
      _ ≤ C*((H:ℝ)+1)*2 := mul_le_mul_of_nonneg_left sc (by positivity)
      _ = _ := by ring)

/-- In a window beyond the square of its length, every sublinear deficit
still gives a vanishing proportion of witness sizes. -/
theorem GrowingWindows.remote_sublinear {P:ℕ→ℕ→Prop} (bound:GrowingWindows P) (H b:ℕ→ℕ)
    (remote:∀ᶠ V:ℕ in atTop,V^2≤b V+1) (small:Tendsto (fun V:ℕ=>(H V:ℝ)/V) atTop (𝓝 0)) :
    Tendsto (fun V:ℕ=>(windowCount (P (H V)) (b V) V:ℝ)/V) atTop (𝓝 0) := by
  obtain ⟨D,_,fit⟩:=bound.short_intervals
  have inv:Tendsto (fun V:ℕ=>(1:ℝ)/V) atTop (𝓝 0):=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have upper:Tendsto (fun V:ℕ=>D*((H V:ℝ)/V+1/V)) atTop (𝓝 0):=by
    simpa using tendsto_const_nhds.mul (small.add inv)
  apply squeeze_zero' (Eventually.of_forall (fun _=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) _ upper
  filter_upwards [remote] with V large
  have cap:=div_le_div_of_nonneg_right (fit (H V) (b V) V large) (Nat.cast_nonneg (α:=ℝ) V)
  exact cap.trans_eq (by rw [←add_div,mul_div_assoc])

theorem subroot_prime_windows (p:ℕ) (prime:p.Prime) (odd:Odd p) (H b:ℕ→ℕ)
    (small:Tendsto (fun V:ℕ=>(H V:ℝ)/Real.sqrt V) atTop (𝓝 0)) :
    Tendsto (fun V:ℕ=>(windowCount (occursAt (H V) p) (b V) V:ℝ)/V) atTop (𝓝 0) :=
  (growing_prime p prime odd).subroot_limit H b small

#print axioms GrowingWindows.subroot_limit
#print axioms GrowingWindows.short_intervals
#print axioms GrowingWindows.remote_sublinear
#print axioms growing_prime
#print axioms subroot_prime_windows
end Green33UniformSizeWindows
