import Green33IntervalCellCut

/-! Stability of two discrete Fourier coefficients under frequency rounding. -/
open Finset
namespace Green33IntervalBlocks

private theorem unit_power_dist {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1) (j : ℕ) :
    ‖u^j-v^j‖≤(j:ℝ)*‖u-v‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    have eq : u^j*u-v^j*v=(u^j-v^j)*u+v^j*(u-v) := by ring
    rw [eq]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,hu,norm_pow,hv,one_pow,mul_one,one_mul]
    exact add_le_add ih le_rfl

private theorem phase_dist (x y : ℝ) :
    ‖Complex.exp (Complex.I*(x:ℂ))-Complex.exp (Complex.I*(y:ℂ))‖≤|x-y| := by
  let z (t : ℝ) := Complex.exp (Complex.I*(t:ℂ))
  have normz (t : ℝ) : ‖z t‖=1 := by simp [z,Complex.norm_exp]
  have eq : z x-z y=z y*(z (x-y)-1) := by
    dsimp [z]
    rw [mul_sub,←Complex.exp_add,mul_one]
    congr 2
    push_cast
    ring
  change ‖z x-z y‖≤_
  rw [eq,norm_mul,normz,one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Over any positive modulus we can round the half-interval frequency to an
actual character. Its phase increment is within one full frequency bin. -/
theorem rounded_increment (N L : ℕ) [NeZero N] [NeZero (2*L)] (lp : 0<L) :
    let t := N/(2*L)
    ‖ZMod.stdAddChar (t:ZMod N)-ZMod.stdAddChar (1:ZMod (2*L))‖≤2*Real.pi/N := by
  let t := N/(2*L)
  have dn : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  have dl : 0<(L:ℝ) := by exact_mod_cast lp
  have lo : (t:ℝ)*(2*L)≤N := by exact_mod_cast (Nat.div_mul_le_self N (2*L))
  have hi : (N:ℝ)<((t:ℝ)+1)*(2*L) := by
    have h : N<(t+1)*(2*L) := by
      rw [Nat.mul_comm]
      exact Nat.lt_mul_div_succ N (by omega)
    exact_mod_cast h
  let x : ℝ := 2*Real.pi*t/N
  let y : ℝ := Real.pi/L
  have uv (M i : ℕ) [NeZero M] : ZMod.stdAddChar (i:ZMod M)=
      Complex.exp (Complex.I*((2*Real.pi*i/M:ℝ):ℂ)) := by
    rw [←Int.cast_natCast,ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  have V : ZMod.stdAddChar (1:ZMod (2*L))=Complex.exp (Complex.I*(y:ℂ)) := by
    rw [←Nat.cast_one,uv]
    congr 1
    push_cast
    dsimp [y]
    push_cast
    field_simp
  change ‖ZMod.stdAddChar (t:ZMod N)-_‖≤_
  rw [uv,V]
  calc
    _ ≤ |x-y| := phase_dist x y
    _ ≤ _ := by
      apply abs_le.mpr
      dsimp [x,y]
      constructor <;> field_simp <;> nlinarith [mul_le_mul_of_nonneg_left lo Real.pi_pos.le,
        mul_lt_mul_of_pos_left hi Real.pi_pos]

/-- Changing the step of a geometric sum moves its normalized coefficient by
at most the frequency times the interval length times the step error. -/
theorem average_power_dist {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1) (L r : ℕ) (hl : 0<L) :
    ‖(∑ j∈range L,(u^r)^j)/(L:ℂ)-(∑ j∈range L,(v^r)^j)/(L:ℂ)‖≤
      (L:ℝ)*r*‖u-v‖ := by
  have hu' : ‖u^r‖=1 := by simp [hu]
  have hv' : ‖v^r‖=1 := by simp [hv]
  have point (j : ℕ) (hj : j∈range L) :
      ‖(u^r)^j-(v^r)^j‖≤(L:ℝ)*r*‖u-v‖ := by
    apply (unit_power_dist hu' hv' j).trans
    rw [mul_assoc]
    apply mul_le_mul (by exact_mod_cast (mem_range.mp hj).le) (unit_power_dist hu hv r)
      (norm_nonneg _) (Nat.cast_nonneg _)
  rw [←sub_div,norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast hl),←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  simpa [mul_comm] using sum_le_sum point

end Green33IntervalBlocks

/-! Half-cell tests in arbitrary cyclic orders, including primes. -/
open Finset
namespace Green33IntervalBlocks

noncomputable def roundedPhase (N L : ℕ) [NeZero N] (x : ZMod N) : ℂ :=
  ZMod.stdAddChar ((N/(2*L) : ℕ)•x)

theorem rounded_add (N L : ℕ) [NeZero N] (x y : ZMod N) :
    roundedPhase N L (x+y)=roundedPhase N L x*roundedPhase N L y := by
  simp [roundedPhase,AddChar.map_add_eq_mul]

private theorem cyclic_inj {N L : ℕ} (hn : L≤N) (a : ZMod N) :
    Set.InjOn (fun j : ℕ => a+j•(1:ZMod N)) (range L : Finset ℕ) := by
  intro i hi j hj eq
  have same := add_left_cancel eq
  simp only [nsmul_eq_mul,mul_one] at same
  have t := (ZMod.natCast_eq_natCast_iff' i j N).mp same
  rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le (mem_range.mp hi) hn),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (mem_range.mp hj) hn)] at t

theorem cyclic_cell_card {N L : ℕ} (hn : L≤N) (a : ZMod N) : (cell a 1 L).card=L := by
  rw [cell,card_image_of_injOn (cyclic_inj hn a),card_range]

private theorem cyclic_coefficient {N L : ℕ} [NeZero N] (hn : L≤N) (a : ZMod N) (r : ℕ) :
    moment (cell a 1 L) (roundedPhase N L) r =
      (roundedPhase N L a)^r*((∑ j∈range L,(ZMod.stdAddChar (↑(N/(2*L)) : ZMod N)^r)^j)/(L:ℂ)) := by
  let χ := roundedPhase N L
  have add (x y : ZMod N) : χ (x+y)=χ x*χ y := rounded_add N L x y
  have step : χ 1=ZMod.stdAddChar (↑(N/(2*L)) : ZMod N) := by simp [χ,roundedPhase]
  have pow (j : ℕ) : χ (j•(1:ZMod N))=χ 1^j := by
    induction j with
    | zero => simp [χ,roundedPhase]
    | succ j ih => rw [succ_nsmul,add,ih,pow_succ]
  rw [moment,cyclic_cell_card hn a,cell,sum_image (cyclic_inj hn a)]
  simp only [rounded_add,mul_pow,←mul_div_assoc,←Finset.mul_sum]
  congr 2
  apply sum_congr rfl
  intro j _
  change (χ (j•(1:ZMod N)))^r=_
  rw [pow,step,←pow_mul,Nat.mul_comm j r,pow_mul]

/-- A single character detects every translate of a length-L interval when
the modulus has at least 20,000 such lengths. No divisibility is required. -/
theorem rounded_cell_spectrum {N L : ℕ} [NeZero N] (hk : 2≤L) (room : 20000*L≤N)
    (a : ZMod N) : 5/8≤‖moment (cell a 1 L) (roundedPhase N L) 1‖ ∧
      ‖moment (cell a 1 L) (roundedPhase N L) 2‖≤1/500 := by
  let : NeZero (2*L) := ⟨by omega⟩
  have hn : L≤N := by omega
  have pos : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  have large : (20000:ℝ)*L≤N := by exact_mod_cast room
  let u := ZMod.stdAddChar (↑(N/(2*L)):ZMod N)
  let v := ZMod.stdAddChar (1:ZMod (2*L))
  let M (w:ℂ) (r:ℕ) := (∑ j∈range L,(w^r)^j)/(L:ℂ)
  have unit (x : ZMod N) : ‖roundedPhase N L x‖=1 := Circle.norm_coe _
  have mag (r : ℕ) : ‖moment (cell a 1 L) (roundedPhase N L) r‖=‖M u r‖ := by
    rw [cyclic_coefficient hn,norm_mul,norm_pow,unit,one_pow,one_mul]
  have close (r : ℕ) (hr : r≤2) : ‖M u r-M v r‖≤1/500 := by
    have d := average_power_dist (u:=u) (v:=v) (Circle.norm_coe _) (Circle.norm_coe _) L r (by omega)
    apply d.trans
    have inc : ‖u-v‖≤2*Real.pi/N := rounded_increment N L (by omega)
    apply (mul_le_mul_of_nonneg_left inc (by positivity)).trans
    rw [←mul_div_assoc,div_le_iff₀ pos]
    have sr : (r:ℝ)≤2 := by exact_mod_cast hr
    have up := mul_le_mul_of_nonneg_left sr (Nat.cast_nonneg L (α:=ℝ))
    have pp := mul_le_mul up (show 2*Real.pi≤8 by linarith [Real.pi_lt_four]) (by positivity) (by positivity)
    linarith
  obtain ⟨lo,zero⟩ := half_arc_spectrum hk
  have strong : 2/Real.pi≤‖M v 1‖ := by simpa [M,v] using lo
  have van : M v 2=0 := by dsimp [M,v];rw [zero,zero_div]
  constructor
  · rw [mag]
    have diff := (abs_norm_sub_norm_le _ _).trans (close 1 (by decide))
    have slack : (5:ℝ)/8+1/500≤2/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_d2])
    linarith [(abs_le.mp diff).1]
  · rw [mag]
    simpa only [van,sub_zero] using close 2 (by decide)

end Green33IntervalBlocks

#print axioms Green33IntervalBlocks.rounded_increment
#print axioms Green33IntervalBlocks.average_power_dist
#print axioms Green33IntervalBlocks.roundedPhase
#print axioms Green33IntervalBlocks.rounded_add
#print axioms Green33IntervalBlocks.cyclic_cell_card
#print axioms Green33IntervalBlocks.rounded_cell_spectrum
