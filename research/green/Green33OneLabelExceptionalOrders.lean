import Green33OneLabelWindow

/-! Count moduli that admit an asymmetric basis at the rounded counting scale. -/
namespace Green33LongShift
open Finset Filter Green33AsymmetricGap Green33ReflectionRigidity
open scoped Pointwise Topology

/-- Index n stands for modulus n+1, so the first N indices are moduli 1 through N. -/
def roundedException (n : ℕ) : Prop :=
  ∃ A : Finset (ZMod (Nat.succPNat n)), A+A=univ ∧
    A.card≤⌈Real.sqrt (2*((n+1:ℕ):ℝ))⌉₊ ∧ ∀ c,reflectedPart A c≠A

noncomputable def exceptionCount (N : ℕ) : ℕ := by
  classical
  exact ((range N).filter roundedException).card

private theorem band {q : ℕ+} (A : Finset (ZMod q)) (full : A+A=univ)
    (rounded : A.card≤⌈Real.sqrt (2*(q:ℝ))⌉₊) (asym : ∀ c,reflectedPart A c≠A) :
    ∃ j : ℕ, 2*q.val=(A.card-1)^2+j ∧ (j:ℝ)≤1024*(A.card:ℝ)^((11:ℝ)/12) := by
  obtain ⟨_,b⟩ := finite_certificate A full asym
  have one : 1≤A.card := by exact_mod_cast b.positive.trans b.labels
  let s := Real.sqrt (2*(q:ℝ))
  have sp : 0≤s := Real.sqrt_nonneg _
  have sq : s^2=2*(q:ℝ) := Real.sq_sqrt (by positivity)
  change A.card≤⌈s⌉₊ at rounded
  have less : (A.card:ℝ)<s+1 := (Nat.cast_le.mpr rounded).trans_lt
    (Nat.ceil_lt_add_one sp)
  have le : (A.card-1)^2≤2*q.val := by
    have ar : ((A.card-1:ℕ):ℝ)≤s := by rw [Nat.cast_sub one,Nat.cast_one];linarith
    have z := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (A.card-1)) ar 2
    rw [sq] at z
    exact_mod_cast z
  refine ⟨2*q.val-(A.card-1)^2,(Nat.add_sub_of_le le).symm,?_⟩
  have loss := order_loss A full asym
  rw [gap,ZMod.card] at loss
  rw [Nat.cast_sub le,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_sub one,Nat.cast_one]
  nlinarith only [loss]

/-- Encode each exceptional modulus by its basis size and its distance above
the preceding square. The rectangle gives a finite, independently usable count. -/
theorem exception_rectangle (N : ℕ) :
    let K := ⌈Real.sqrt (2*(N:ℝ))⌉₊
    let W := ⌈1024*(K:ℝ)^((11:ℝ)/12)⌉₊
    exceptionCount N≤(K+1)*(W+1) := by
  classical
  let K := ⌈Real.sqrt (2*(N:ℝ))⌉₊
  let W := ⌈1024*(K:ℝ)^((11:ℝ)/12)⌉₊
  let R := range (K+1) ×ˢ range (W+1)
  let read (p:ℕ×ℕ) := ((p.1-1)^2+p.2)/2-1
  have sub : (range N).filter roundedException⊆R.image read := by
    intro n hn
    obtain ⟨idx,A,full,k,asym⟩ := mem_filter.mp hn
    let q := Nat.succPNat n
    have qle : q.val≤N := mem_range.mp idx
    have kmax : A.card≤K := k.trans (Nat.ceil_le_ceil (Real.sqrt_le_sqrt (by
      have : ((n+1:ℕ):ℝ)≤N := by exact_mod_cast qle
      linarith)))
    obtain ⟨j,e,bound⟩ := band (q:=q) A full k asym
    have jmax : j≤W := by
      have h := Real.rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) A.card)
        (show (A.card:ℝ)≤K by exact_mod_cast kmax) (by norm_num : 0≤(11:ℝ)/12)
      exact_mod_cast (show (j:ℝ)≤(W:ℕ) by
        apply le_trans _ (Nat.le_ceil _)
        linarith only [h,bound])
    apply mem_image.mpr
    refine ⟨(A.card,j),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,?_⟩
    change ((A.card-1)^2+j)/2-1=n
    rw [←e]
    change 2*(n+1)/2-1=n
    omega
  change ((range N).filter roundedException).card≤(K+1)*(W+1)
  simpa [R] using (card_le_card sub).trans card_image_le

/-- At most 32768 N^(23/24) of the first N moduli admit asymmetric full bases
at or below the ceiling of the square-root counting bound. -/
theorem exception_bound (N : ℕ) (pos : 0<N) :
    (exceptionCount N:ℝ)≤32768*(N:ℝ)^((23:ℝ)/24) := by
  let K := ⌈Real.sqrt (2*(N:ℝ))⌉₊
  let W := ⌈1024*(K:ℝ)^((11:ℝ)/12)⌉₊
  let x := Real.sqrt (N:ℝ)
  have npos : 0<(N:ℝ) := by exact_mod_cast pos
  have one : 1≤x := by
    have n : 1≤(N:ℝ) := by exact_mod_cast pos
    dsimp only [x];exact Real.one_le_sqrt.mpr n
  have xnon := show 0≤x by linarith
  have sq : Real.sqrt (2*(N:ℝ))≤2*x := by
    rw [Real.sqrt_mul (by norm_num)];change Real.sqrt 2*x≤_
    exact mul_le_mul_of_nonneg_right (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]) xnon
  have raw := Nat.ceil_lt_add_one (Real.sqrt_nonneg (2*(N:ℝ)))
  change (K:ℝ)<Real.sqrt (2*(N:ℝ))+1 at raw
  have kl : (K:ℝ)+1≤4*x := by linarith
  have k1n : 1≤K := Nat.one_le_ceil_iff.mpr (Real.sqrt_pos.mpr (by positivity : 0<2*(N:ℝ)))
  have k1 : 1≤(K:ℝ) := by exact_mod_cast k1n
  have p1 : 1≤(K:ℝ)^((11:ℝ)/12) := Real.one_le_rpow k1 (by norm_num)
  have w := Nat.ceil_lt_add_one (by positivity : (0:ℝ)≤1024*(K:ℝ)^((11:ℝ)/12))
  change (W:ℝ)<_ at w
  have wl : (W:ℝ)+1≤1026*(K:ℝ)^((11:ℝ)/12) := by linarith
  have kr := Real.rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) K) (show (K:ℝ)≤4*x by linarith)
    (by norm_num : 0≤(11:ℝ)/12)
  rw [Real.mul_rpow (by norm_num) xnon] at kr
  have four := Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ)≤4) (by norm_num : (11:ℝ)/12≤1)
  have approx := mul_le_mul_of_nonneg_right four (Real.rpow_nonneg xnon ((11:ℝ)/12))
  have a : (exceptionCount N:ℝ)≤((K:ℝ)+1)*((W:ℝ)+1) := by
    have z : exceptionCount N≤(K+1)*(W+1) := exception_rectangle N
    exact_mod_cast z
  have scale : x*x^((11:ℝ)/12)=(N:ℝ)^((23:ℝ)/24) := by
    dsimp only [x]
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul npos.le,←Real.rpow_add npos]
    norm_num
  rw [←scale]
  apply a.trans
  have upper := mul_le_mul kl (show (W:ℝ)+1≤4104*x^((11:ℝ)/12) by linarith) (by positivity) (by positivity)
  nlinarith only [upper,mul_nonneg xnon (Real.rpow_nonneg xnon ((11:ℝ)/12))]

theorem exception_density :
    Tendsto (fun N : ℕ => (exceptionCount N:ℝ)/N) atTop (𝓝 0) := by
  have lim := ((tendsto_rpow_neg_atTop (by norm_num : 0<(1:ℝ)/24)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 32768
  rw [mul_zero] at lim
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ lim
  filter_upwards [eventually_ge_atTop 1] with N h
  have p : (0:ℝ)<N := by exact_mod_cast h
  have z := div_le_div_of_nonneg_right (exception_bound N h) p.le
  change (exceptionCount N:ℝ)/N≤32768*(N:ℝ)^(-((1:ℝ)/24))
  rw [show -((1:ℝ)/24)=(23:ℝ)/24-1 by norm_num,Real.rpow_sub_one p.ne']
  simpa only [mul_div_assoc] using z

#print axioms exception_rectangle
#print axioms exception_bound
#print axioms exception_density
end Green33LongShift
