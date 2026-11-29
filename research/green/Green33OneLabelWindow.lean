import Green33LongShiftPowerLoss

/-! A full asymmetric cyclic sum basis pays one label, up to a power-saving error. -/
namespace Green33LongShift
open Finset Filter Green33AsymmetricGap Green33ReflectionRigidity
open scoped Topology Pointwise

/-- A single bound in the order parameter, including small cyclic groups. -/
theorem order_loss {q : ℕ+} (A : Finset (ZMod q)) (full : A+A=univ)
    (asym : ∀ c,reflectedPart A c≠A) :
    2*(A.card:ℝ)≤gap A+1024*(A.card:ℝ)^((11:ℝ)/12) := by
  by_cases large : 4096≤A.card
  · exact asymmetric_power_loss A full asym large
  let k := (A.card:ℝ)
  have one : 1≤k := by
    obtain ⟨_,b⟩ := finite_certificate A full asym
    exact b.positive.trans b.labels
  have hi : k≤4096 := by dsimp only [k];exact_mod_cast (show A.card≤4096 by omega)
  have sq : (Real.sqrt k)^2=k := Real.sq_sqrt (by linarith)
  have sl : 1≤Real.sqrt k := by nlinarith [Real.sqrt_nonneg k]
  have sh : Real.sqrt k≤64 := by nlinarith
  have ep : Real.sqrt k≤k^((11:ℝ)/12) := by
    rw [Real.sqrt_eq_rpow];exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have ord : 2*(Fintype.card (ZMod q):ℝ)≤k^2+2 := by
    dsimp only [k];exact_mod_cast order_bound A full
  change 2*k≤k^2-2*(Fintype.card (ZMod q):ℝ)+1024*k^((11:ℝ)/12)
  nlinarith only [sq,sl,mul_nonneg (Real.sqrt_nonneg k) (sub_nonneg.mpr sh),ep,ord]

/-- The additive correction is at least 1 − 1024 k^(−1/12) on asymmetric bases. -/
theorem one_label_loss {q : ℕ+} (A : Finset (ZMod q)) (full : A+A=univ)
    (asym : ∀ c,reflectedPart A c≠A) :
    1-1024*(A.card:ℝ)^(-((1:ℝ)/12)) ≤ (A.card:ℝ)-Real.sqrt (2*(q:ℝ)) := by
  let k := (A.card:ℝ)
  let s := Real.sqrt (2*(q:ℝ))
  obtain ⟨_,b⟩ := finite_certificate A full asym
  have kp : 0<k := by change 0<(A.card:ℝ);linarith [b.positive,b.labels]
  have z := order_loss A full asym
  rw [gap,ZMod.card] at z
  change 2*k≤k^2-2*(q:ℝ)+1024*k^((11:ℝ)/12) at z
  have sq : s^2=2*(q:ℝ) := Real.sq_sqrt (by positivity)
  have sp : 1≤s := by
    have qone : (1:ℝ)≤(q:ℝ) := by exact_mod_cast q.pos
    nlinarith [show 0≤s by exact Real.sqrt_nonneg _]
  change 1-1024*k^(-((1:ℝ)/12))≤k-s
  by_cases lo : s≤k-1
  · linarith [Real.rpow_nonneg kp.le (-((1:ℝ)/12))]
  have w : (s-k+1)*k≤1024*k^((11:ℝ)/12) := by
    nlinarith only [sq,z,mul_nonneg (sub_nonneg.mpr sp) (show 0≤s-k+1 by linarith)]
  have pow : k^((11:ℝ)/12)=k^(-((1:ℝ)/12))*k := by
    rw [←Real.rpow_add_one kp.ne'];norm_num
  rw [pow] at w
  apply le_of_mul_le_mul_right (a:=k) _ kp
  nlinarith only [w]

/-- Every fixed additive window strictly below one label forces exact reflection
at all sufficiently large cyclic orders. -/
theorem one_label_rigidity {δ:ℝ} (small : δ<1) :
    ∀ᶠ q : ℕ+ in atTop, ∀ A:Finset (ZMod q), A+A=univ →
      (A.card:ℝ)-Real.sqrt (2*(q:ℝ))≤δ → ∃ c,reflectedPart A c=A := by
  have lim := ((tendsto_rpow_neg_atTop (by norm_num : 0<(1:ℝ)/12)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 1024
  norm_num at lim
  obtain ⟨K,cut⟩ := eventually_atTop.mp (lim.eventually_lt_const (show 0<1-δ by linarith))
  filter_upwards [eventually_ge_atTop (Nat.succPNat (K^2+2))] with q qbig
  intro A full near
  by_contra! asym
  have ord := order_bound A full
  rw [ZMod.card] at ord
  have kbig : K≤A.card := by
    by_contra! h
    have z := Nat.pow_lt_pow_left h (by decide : (2:ℕ)≠0)
    change K^2+2+1≤q.val at qbig
    omega
  have z := cut A.card kbig
  change 1024*(A.card:ℝ)^(-((1:ℝ)/12))<1-δ at z
  linarith only [one_label_loss A full asym,near,z]

#print axioms order_loss
#print axioms one_label_loss
#print axioms one_label_rigidity
end Green33LongShift
