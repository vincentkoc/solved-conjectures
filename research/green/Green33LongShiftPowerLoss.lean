import Green33LongShiftCertificate

/-! Power-saving error term for the cyclic order deficit. -/
namespace Green33LongShift
open Finset Green33AsymmetricGap Green33ReflectionRigidity Green33TranslateOverlap
open scoped Pointwise

private theorem power_scales {k g u M x : ℝ} (b : Bounds k g u M) (upper : g≤2*k)
    (two : 2≤x) (power : x^12=k) : u≤18*x^10 ∧ M≤4*x^6 := by
  have xn : 0≤x := by linarith
  have kn : 1≤k := b.positive.trans b.labels
  have base : 0≤(g+k)/2+1 := by linarith [b.budget]
  have big : (g+k)/2+1≤3*k := by linarith
  have frac := Real.rpow_le_rpow base big (by norm_num : 0≤(5:ℝ)/6)
  rw [Real.mul_rpow (by norm_num) (by linarith)] at frac
  have powk : k^((5:ℝ)/6)=x^10 := by
    rw [←power,←Real.rpow_natCast_mul xn]
    norm_num
  rw [powk] at frac
  have three := Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ)≤3)
    (by norm_num : (5:ℝ)/6≤1)
  have xone : 1≤x^10 := one_le_pow₀ (by linarith)
  refine ⟨by nlinarith only [b.reflected,frac,mul_le_mul_of_nonneg_right three (by positivity : 0≤x^10),xone],?_⟩
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
  nlinarith only [b.localized,b.labels,b.d_size,upper,kn,power]

/-- At scale x = k^(1/12), the discarded fibers, short shifts and core size
together cost at most 1024 x^11. This constant is chosen for an explicit bound. -/
private theorem combine {k g u M h x L : ℝ} (b : Bounds k g u M) (upper : g≤2*k)
    (two : 2≤x) (power : x^12=k) (integral : u=1 ∨ 2≤u)
    (hp : 0≤h) (pay : (L-2)*h≤g+u+2) (lo : x≤L-2) (hi : L≤6*x)
    (loss : 2*k*u≤g+2+(6+2*L)*u^2+2*L^2*M*u+u*(g+2+2*h+2*M)) :
    2*k≤g+1024*x^11 := by
  obtain ⟨ul,ml⟩ := power_scales b upper two power
  have xo : 1≤x := by linarith
  have p1 : 1≤x^11 := one_le_pow₀ xo
  have p6 : x^6≤x^11 := pow_le_pow_right₀ xo (by decide)
  have p8 : x^8≤x^11 := pow_le_pow_right₀ xo (by decide)
  rcases integral with eq|ut
  · rw [eq] at b
    have z := b.core
    norm_num at z
    linarith only [z,ml,p6,p1]
  have up : 0<u := by linarith
  have kn : 2≤k := ut.trans b.labels
  have bound : k≤(2*M+7)*u := by
    apply le_of_mul_le_mul_right (a:=u) _ up
    nlinarith only [b.core,upper,mul_nonneg (sub_nonneg.mpr ut) (by linarith : 0≤k),
      one_le_pow₀ (b.positive) (n:=2)]
  have gsmall : g+2≤(4*M+16)*u := by nlinarith only [upper,bound,b.positive]
  have high : h≤4*x^11 := by
    apply le_of_mul_le_mul_left (a:=x) _ (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right lo hp,pay,upper,b.labels,kn,power]
  have cut : 2*k≤g+(6+2*L)*u+2*L^2*M+6*M+2*h+18 := by
    apply le_of_mul_le_mul_right (a:=u) _ up
    nlinarith only [loss,gsmall]
  have a := mul_le_mul (show 6+2*L≤18*x by linarith) ul up.le (by positivity : 0≤18*x)
  have lp : 0≤L := by linarith
  have sq := sq_le_sq' (by linarith : -(6*x)≤L) hi
  have z := mul_le_mul sq ml b.d_nonneg (sq_nonneg _)
  nlinarith only [cut,a,z,high,ml,p1,p6,p8]

/-- Every full asymmetric cyclic basis of size k ≥ 4096 satisfies
k² − 2q ≥ 2k − 1024 k^(11/12). -/
theorem asymmetric_power_loss {q : ℕ+} (A : Finset (ZMod q)) (full : A+A=univ)
    (asym : ∀ c,reflectedPart A c≠A) (large : 4096≤A.card) :
    2*(A.card:ℝ) ≤ gap A+1024*(A.card:ℝ)^((11:ℝ)/12) := by
  let k := (A.card:ℝ)
  have kn : 4096≤k := by dsimp only [k];exact_mod_cast large
  have kp : 0<k := by linarith
  let x := k^((1:ℝ)/12)
  have power : x^12=k := by
    dsimp only [x];rw [←Real.rpow_mul_natCast kp.le];norm_num
  have e : x^11=k^((11:ℝ)/12) := by
    dsimp only [x];rw [←Real.rpow_mul_natCast kp.le];norm_num
  have xn : 0≤x := Real.rpow_nonneg kp.le _
  have two : 2≤x := by
    by_contra! small
    have z := pow_lt_pow_left₀ small xn (by decide : (12:ℕ)≠0)
    norm_num at z
    linarith
  change 2*k≤gap A+1024*k^((11:ℝ)/12)
  rw [←e]
  by_cases upper : gap A≤2*k
  · obtain ⟨c,b⟩ := finite_certificate A full asym
    let L := ⌈x⌉₊+3
    have lc : (L:ℝ)≥x+3 := by dsimp only [L];push_cast;linarith [Nat.le_ceil x]
    have hc : (L:ℝ)<x+4 := by dsimp only [L];push_cast;linarith [Nat.ceil_lt_add_one xn]
    have order : k≤(q:ℝ) := by
      dsimp only [k]
      exact_mod_cast (card_le_univ A).trans_eq (ZMod.card q)
    have lt : L<q.val := by
      have z : x^3≤x^12 := pow_le_pow_right₀ (by linarith) (by decide)
      have cube : x+4≤x^3 := by
        nlinarith only [two,mul_nonneg (show 0≤x-2 by linarith) (sq_nonneg x),sq_nonneg (x-1)]
      exact_mod_cast (show (L:ℝ)<(q:ℝ) by linarith)
    obtain ⟨h,hp,pay,loss⟩ := finite_loss A full c (L:=L) (by dsimp [L];omega) lt
    have int : (unpaired A c:ℝ)=1 ∨ 2≤(unpaired A c:ℝ) := by
      have one : 1≤unpaired A c := by exact_mod_cast b.positive
      exact_mod_cast (show unpaired A c=1 ∨ 2≤unpaired A c by omega)
    exact combine b upper two power int hp pay (by linarith) (by linarith) loss
  · exact le_trans (le_of_not_ge upper) (le_add_of_nonneg_right (by positivity))

#print axioms asymmetric_power_loss
end Green33LongShift
