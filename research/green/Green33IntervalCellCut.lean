import Green33IntervalPhaseTests

/-! Fourier coefficients of a progression in a group with a cyclic quotient. -/
open Finset
namespace Green33IntervalBlocks
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- A cell with origin `a`, step `s` and length `L`. -/
def cell (a s : G) (L : ℕ) : Finset G := (range L).image (fun j => a+j•s)

noncomputable def phase {L : ℕ} [NeZero (2*L)] (q : G →+ ZMod (2*L)) (x : G) : ℂ :=
  ZMod.stdAddChar (q x)

omit [DecidableEq G] in
private theorem cell_inj {L : ℕ} (q : G →+ ZMod (2*L)) (a s : G) (step : q s=1) :
    Set.InjOn (fun j : ℕ => a+j•s) (range L : Finset ℕ) := by
  intro i hi j hj eq
  have t := congrArg q (add_left_cancel eq)
  simp only [map_nsmul,step,nsmul_eq_mul,mul_one] at t
  have ti := (ZMod.natCast_eq_natCast_iff' i j (2*L)).mp t
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  simpa [Nat.mod_eq_of_lt (show i<2*L by omega),Nat.mod_eq_of_lt (show j<2*L by omega)] using ti

theorem card_cell {L : ℕ} (q : G →+ ZMod (2*L)) (a s : G) (step : q s=1) :
    (cell a s L).card=L := by rw [cell,card_image_of_injOn (cell_inj q a s step),card_range]

/-- The first geometric sum on a half-period has normalized modulus at least
`2 / π`, and the second geometric sum vanishes. -/
theorem half_arc_spectrum {L : ℕ} [NeZero (2*L)] (hk : 2≤L) :
    let w := ZMod.stdAddChar (1 : ZMod (2*L))
    2/Real.pi ≤ ‖(∑ j∈range L,w^j)/(L:ℂ)‖ ∧ (∑ j∈range L,(w^2)^j)=0 := by
  let w := ZMod.stdAddChar (1 : ZMod (2*L))
  have lp : 0<(L:ℝ) := by exact_mod_cast (by omega : 0<L)
  have nz : (L:ℂ)≠0 := by exact_mod_cast (by omega : L≠0)
  have form : w=Complex.exp (Complex.I*((Real.pi/L:ℝ):ℂ)) := by
    change ZMod.stdAddChar (1:ZMod (2*L))=_
    rw [←Int.cast_one (R:=ZMod (2*L)),ZMod.stdAddChar_coe]
    congr 1
    push_cast
    field_simp
  have powL : w^L = -1 := by
    rw [form,←Complex.exp_nat_mul,←Complex.exp_pi_mul_I]
    congr 1
    push_cast
    field_simp
  have chord : ‖w-1‖≤Real.pi/L := by
    rw [form]
    simpa only [Real.norm_eq_abs,abs_of_pos (div_pos Real.pi_pos lp)] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=Real.pi/L))
  have dif : w^2≠1 := by
    intro eq
    have h : ZMod.stdAddChar ((1:ZMod (2*L))+1)=ZMod.stdAddChar (0 : ZMod (2*L)) := by
      simpa only [AddChar.map_add_eq_mul,AddChar.map_zero_eq_one,←pow_two] using eq
    have h' := ZMod.injective_stdAddChar h
    have dv := (ZMod.natCast_eq_zero_iff 2 (2*L)).mp (by convert h' using 1; norm_num)
    have := Nat.le_of_dvd (by decide : 0<2) dv
    omega
  let S := ∑ j∈range L,w^j
  have mult := geom_sum_mul w L
  change S*(w-1)=_ at mult
  rw [powL] at mult
  have n := congrArg norm mult
  rw [norm_mul,show (-1-1:ℂ)=(-2:ℝ) by norm_num] at n
  norm_num at n
  have bd : 2≤‖S‖*(Real.pi/L) := n ▸ mul_le_mul_of_nonneg_left chord (norm_nonneg _)
  change 2/Real.pi≤‖S/(L:ℂ)‖ ∧ _
  constructor
  · rw [norm_div,Complex.norm_natCast,div_le_div_iff₀ Real.pi_pos lp]
    calc 2*(L:ℝ) ≤ (‖S‖*(Real.pi/L))*L := mul_le_mul_of_nonneg_right bd lp.le
         _ = _ := by field_simp
  · have eq := geom_sum_mul (w^2) L
    rw [←pow_mul,Nat.mul_comm 2 L,pow_mul,powL] at eq
    exact (mul_eq_zero.mp (eq.trans (by norm_num))).resolve_right (sub_ne_zero.mpr dif)

private theorem cell_sum {L : ℕ} (q : G →+ ZMod (2*L)) (a s : G) (step : q s=1)
    (χ : G→ℂ) (add : ∀ x y,χ (x+y)=χ x*χ y) (zero : χ 0=1) :
    ∑ x∈cell a s L,χ x=χ a*∑ j∈range L,χ s^j := by
  have hp (j : ℕ) : χ (j•s)=χ s^j := by
    induction j with
    | zero => simp [zero]
    | succ j ih => rw [succ_nsmul,add,ih,pow_succ]
  rw [cell,sum_image (cell_inj q a s step),mul_sum]
  exact sum_congr rfl fun j _ => by rw [add,hp]

/-- The same character detects every translated cell, including cells crossing zero. -/
theorem cell_spectrum {L : ℕ} [NeZero (2*L)] (q : G →+ ZMod (2*L)) (a s : G)
    (hk : 2≤L) (step : q s=1) :
    2/Real.pi≤‖moment (cell a s L) (phase q) 1‖ ∧ moment (cell a s L) (phase q) 2=0 := by
  have add (x y : G) : phase q (x+y)=phase q x*phase q y := by simp [phase,AddChar.map_add_eq_mul]
  have zero : phase q 0=1 := by simp [phase]
  have unit (x : G) : ‖phase q x‖=1 := Circle.norm_coe _
  have hs (x y : G) : phase q (x+y)^2=phase q x^2*phase q y^2 := by rw [add,mul_pow]
  have step' : phase q s=ZMod.stdAddChar (1 : ZMod (2*L)) := by simp [phase,step]
  obtain ⟨lo,hi⟩ := half_arc_spectrum hk
  constructor
  · simp only [moment,pow_one,card_cell q a s step,cell_sum q a s step _ add zero,step',mul_div_assoc,norm_mul,unit,one_mul]
    exact lo
  · unfold moment
    rw [cell_sum q a s step (fun x => phase q x^2) hs (by simp [zero])]
    simp [step',hi]

end Green33IntervalBlocks

/-! A single bipartition for all efficient rectangles of pair sums. -/
open Finset
namespace Green33IntervalBlocks
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def rect (A B : Finset G) : Finset G := (A ×ˢ B).image (fun p => p.1+p.2)

/-- Both the number of inputs and the number of targets attained are charged. -/
def efficient (A B I : Finset G) : Prop :=
  300*(A.card*B.card)≤301*I.card ∧ 299*I.card≤300*(rect A B∩I).card

omit [Fintype G] [DecidableEq G] in
private theorem joint (A B : Finset G) (χ : G→ℂ) (add : ∀ x y,χ (x+y)=χ x*χ y) (j : ℕ) :
    (∑ p∈A ×ˢ B,χ (p.1+p.2)^j)/((A ×ˢ B).card:ℂ)=moment A χ j*moment B χ j := by
  simp only [moment,card_product,Nat.cast_mul,sum_product,add,mul_pow,←mul_sum,←sum_mul,mul_div_mul_comm]

/-- The same cut separates all near-balanced rectangles in a family of target
sets whose common character has large first and small second coefficient. -/
theorem rectangle_cut_of_spectrum (χ : G→ℂ) (unit : ∀ x,‖χ x‖=1)
    (add : ∀ x y,χ (x+y)=χ x*χ y) (A B I : Finset G) (non : I.Nonempty)
    (good : efficient A B I) (signal : 5/8≤‖moment I χ 1‖) (small : ‖moment I χ 2‖≤1/500) :
    (3/4<‖moment A χ 1‖ ↔ ‖moment B χ 1‖≤3/4) := by
  let P := A ×ˢ B
  let f (p : G×G) := p.1+p.2
  obtain ⟨sz,cov⟩ := good
  have bound : 300*P.card≤301*I.card := by simpa [P] using sz
  have cover : 299*I.card≤300*(P.image f∩I).card := cov
  have pos : 0<(P.image f∩I).card := by have := card_pos.mpr non; omega
  obtain ⟨y,hy⟩ := card_pos.mp pos
  obtain ⟨p,hp,_⟩ := mem_image.mp (mem_inter.mp hy).1
  have ha : A.Nonempty := ⟨p.1,(mem_product.mp hp).1⟩
  have hb : B.Nonempty := ⟨p.2,(mem_product.mp hp).2⟩
  have close (j : ℕ) : ‖moment A χ j*moment B χ j-moment I χ j‖<1/74 := by
    rw [←joint A B χ add j]
    exact test_close P f I (fun x => χ x^j) (by intro x; simp [norm_pow,unit]) non bound cover
  have gap (j : ℕ) := (abs_norm_sub_norm_le _ _).trans_lt (close j)
  have first := gap 1
  have second := gap 2
  rw [norm_mul] at first second
  apply frequency_cut (norm_nonneg _) (double_frequency A χ ha (fun x _=>unit x))
    (double_frequency B χ hb (fun x _=>unit x))
  · linarith [(abs_lt.mp first).1]
  · linarith [(abs_lt.mp second).2]

/-- At a common scale all translated efficient cells use one high and one low
arm. The cut depends only on the arm and the quotient character. -/
theorem rectangle_cut {L : ℕ} [NeZero (2*L)] (q : G →+ ZMod (2*L)) (a s : G)
    (hk : 2≤L) (step : q s=1) (A B : Finset G) (good : efficient A B (cell a s L)) :
    (3/4<‖moment A (phase q) 1‖ ↔ ‖moment B (phase q) 1‖≤3/4) := by
  obtain ⟨signal,vanish⟩ := cell_spectrum q a s hk step
  have low : (5:ℝ)/8≤2/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_d2])
  apply rectangle_cut_of_spectrum (phase q) (fun _ => Circle.norm_coe _)
    (fun x y => by simp [phase,AddChar.map_add_eq_mul]) A B _ _ good (low.trans signal)
  · rw [vanish]; norm_num
  · apply card_pos.mp
    rw [card_cell q a s step]
    omega

end Green33IntervalBlocks

#print axioms Green33IntervalBlocks.cell
#print axioms Green33IntervalBlocks.phase
#print axioms Green33IntervalBlocks.card_cell
#print axioms Green33IntervalBlocks.half_arc_spectrum
#print axioms Green33IntervalBlocks.cell_spectrum
#print axioms Green33IntervalBlocks.rect
#print axioms Green33IntervalBlocks.efficient
#print axioms Green33IntervalBlocks.rectangle_cut_of_spectrum
#print axioms Green33IntervalBlocks.rectangle_cut
