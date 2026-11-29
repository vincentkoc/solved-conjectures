import Green33ReflectionExcessLimit

/-! The q^(1/10) additive window above the counting bound. -/
namespace Green33PolynomialReflection
open Finset Filter Green33ReflectionRigidity Green33TranslateOverlap Green33Multiplicity
open scoped Pointwise Topology

private theorem full_excess {N : ℕ+} (A : Finset (ZMod N)) (full : A+A=univ) :
    2*(sumExcess A:ℝ)=(A.card:ℝ)^2+A.card-2*(N:ℝ) := by
  have cover := Green33BipartiteEnergy.tail_charge A
  have pairs : 2*(A.card+1).choose 2=A.card^2+A.card := by
    apply Nat.cast_injective (R:=ℝ);push_cast [Nat.cast_choose_two];ring
  have b : (A+A).card≤(A.card+1).choose 2 := by omega
  rw [sumExcess,Nat.cast_sub b,full,card_univ,ZMod.card,Nat.cast_choose_two,Nat.cast_add_one]
  ring

theorem window_parameters {N : ℕ→ℕ+} (A : ∀ i,Finset (ZMod (N i)))
    (grow : Tendsto (fun i => (N i:ℕ)) atTop atTop) (full : ∀ i,A i+A i=univ)
    (window : Tendsto (fun i => (((A i).card:ℝ)-Real.sqrt 2*Real.sqrt (N i))/
      (N i:ℝ)^((1:ℝ)/10)) atTop (𝓝 0)) :
    Tendsto (fun i => ((A i).card:ℝ)/Real.sqrt (N i)) atTop (𝓝 (Real.sqrt 2)) ∧
    Tendsto (fun i => ((A i).card:ℝ)) atTop atTop ∧
    Tendsto (fun i => (sumExcess (A i):ℝ)/((A i).card:ℝ)^((6:ℝ)/5)) atTop (𝓝 0) := by
  let q (i : ℕ) := (N i:ℝ)
  let k i := ((A i).card:ℝ)
  let v i := (q i)^((1:ℝ)/10)
  let a := Real.sqrt 2
  let d i := (k i-a*v i^5)/v i
  let x i := k i/v i^5
  have qp i : 0<q i := by dsimp only [q];exact_mod_cast (N i).pos
  have vp i : 0<v i := Real.rpow_pos_of_pos (qp i) _
  have a2 : a^2=2 := Real.sq_sqrt (by norm_num)
  have ap : 0<a := by dsimp only [a];positivity
  have v5 i : v i^5=Real.sqrt (q i) := by
    dsimp only [v]
    rw [←Real.rpow_mul_natCast (qp i).le,Real.sqrt_eq_rpow]
    norm_num
  have v10 i : (v i^5)^2=q i := by rw [v5,Real.sq_sqrt (qp i).le]
  have vg : Tendsto v atTop atTop := (tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/10)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow)
  have dl : Tendsto d atTop (𝓝 0) := by simpa only [d,k,a,v5,q,v] using window
  have v4 := (tendsto_pow_atTop (α:=ℝ) (show (4:ℕ)≠0 by norm_num)).comp vg
  have xl : Tendsto x atTop (𝓝 a) := by
    have l := (dl.div_atTop v4).add (tendsto_const_nhds (x:=a))
    simp only [zero_add] at l
    apply l.congr
    intro i
    change (k i-a*v i^5)/v i/v i^4+a=k i/v i^5
    field_simp [(vp i).ne']
    <;> ring
  have v5g := (tendsto_pow_atTop (α:=ℝ) (show (5:ℕ)≠0 by norm_num)).comp vg
  have kg : Tendsto k atTop atTop := by
    apply (xl.pos_mul_atTop ap v5g).congr
    intro i
    change k i/v i^5*v i^5=k i
    field_simp [(vp i).ne']
  have el : Tendsto (fun i => (sumExcess (A i):ℝ)/(v i)^6) atTop (𝓝 0) := by
    have l := ((dl.mul (xl.add_const a)).add (xl.div_atTop vg)).div_const 2
    simp only [zero_mul,add_zero,zero_div] at l
    apply l.congr
    intro i
    have e := full_excess (A i) (full i)
    change 2*(sumExcess (A i):ℝ)=k i^2+k i-2*q i at e
    change ((k i-a*v i^5)/v i*(k i/v i^5+a)+k i/v i^5/v i)/2=(sumExcess (A i):ℝ)/v i^6
    field_simp [(vp i).ne']
    nlinarith only [congrArg (· * v i^5) e,congrArg (· * v i^15) a2,
      congrArg (· * v i^5) (v10 i), e,v10 i,congrArg (· * v i^10) a2]
  have xlPow := xl.rpow_const (p:=(6:ℝ)/5) (.inl ap.ne')
  have cost : Tendsto (fun i => (sumExcess (A i):ℝ)/(k i)^((6:ℝ)/5)) atTop (𝓝 0) := by
    have l := el.div xlPow (Real.rpow_pos_of_pos ap _).ne'
    rw [zero_div] at l
    apply l.congr
    intro i
    have scale : (v i^5)^((6:ℝ)/5)=v i^6 := by
      rw [←Real.rpow_natCast (v i) 5,←Real.rpow_mul (vp i).le]
      norm_num
    change _/v i^6/(k i/v i^5)^((6:ℝ)/5)=_
    rw [Real.div_rpow (Nat.cast_nonneg _) (pow_nonneg (vp i).le _),scale]
    field_simp [(vp i).ne']
    rfl
  exact ⟨by simpa only [x,k,v5,q,a] using xl,kg,cost⟩

/-- An ordinary full two-basis within o(q^(1/10)) labels of √(2q)
admits a reflection retaining k-o(k) labels. -/
theorem exact_window {N : ℕ→ℕ+} (A : ∀ i,Finset (ZMod (N i)))
    (grow : Tendsto (fun i => (N i:ℕ)) atTop atTop) (full : ∀ i,A i+A i=univ)
    (window : Tendsto (fun i => (((A i).card:ℝ)-Real.sqrt 2*Real.sqrt (N i))/
      (N i:ℝ)^((1:ℝ)/10)) atTop (𝓝 0)) :
    Tendsto (fun i => ((A i).card:ℝ)/Real.sqrt (N i)) atTop (𝓝 (Real.sqrt 2)) ∧
    ∃ s : ∀ i,ZMod (N i),
      Tendsto (fun i => (((A i)\reflectedPart (A i) (s i)).card:ℝ)/(A i).card) atTop (𝓝 0) := by
  obtain ⟨size,kg,cost⟩ := window_parameters A grow full window
  exact ⟨size,relative_reflection A kg (by simp [full]) cost⟩

#print axioms window_parameters
#print axioms exact_window
end Green33PolynomialReflection
