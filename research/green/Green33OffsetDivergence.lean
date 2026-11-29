import Green33CriticalOffsetOverlap

/-! Uniform divergence of overlaps at all offsets of sufficiently
large order. This includes the unshifted comparison A+A against C+C. -/
namespace Green33DifferenceMixing
open Finset Filter Green33Primitive Green33ParitySlides Green33SingerBlockingLayers
open scoped Pointwise Classical Topology

private def twice (v:ℕ+):ℕ+:=⟨2*v.val,by positivity⟩

theorem budget_rate (v:ℕ→ℕ+) (A C:∀ i,Finset (ZMod (v i)))
    (grow:Tendsto (fun i=>(v i).val) atTop atTop)
    (critical:Tendsto (fun i=>((split (A i) (C i)).card:ℝ)/Real.sqrt ((2*(v i).val:ℕ):ℝ)) atTop (𝓝 (Real.sqrt 2))) :
    Tendsto (fun i=>(parityBudget (A i) (C i):ℝ)/(v i:ℝ)) atTop (𝓝 0) := by
  let q i:=twice (v i)
  have size (i:ℕ):(q i).val=2*(v i).val:=rfl
  have big:Tendsto (fun i=>(q i).val) atTop atTop:=
    tendsto_atTop_mono (fun i=>by rw [size];omega) grow
  have crit:Tendsto (fun i=>(((A i).card+(C i).card:ℕ):ℝ)/Real.sqrt (q i)) atTop (𝓝 (Real.sqrt 2)):=by
    simpa only [size,split_card] using critical
  have h:=budget_vanishes q (fun i=>(A i).card+(C i).card) big crit
  have cast (i:ℕ):(q i:ℝ)=2*(v i:ℝ):=by change ((2*(v i).val:ℕ):ℝ)=_;push_cast;rfl
  have eq (i:ℕ): (parityBudget (A i) (C i):ℝ)/(v i:ℝ)=2*((errorBudget (q i) ((A i).card+(C i).card):ℝ)/(q i:ℝ)):=by
    rw [cast,size];unfold parityBudget;ring
  simp_rw [eq];simpa only [mul_zero] using h.const_mul 2

/-- For each fixed count R, every offset of order above twice the
spectral budget has more than R overlapping residues at late indices. -/
theorem all_long_offsets (v:ℕ→ℕ+) (A C:∀ i,Finset (ZMod (v i)))
    (grow:Tendsto (fun i=>(v i).val) atTop atTop)
    (full:∀ i,split (A i) (C i)+split (A i) (C i)=univ)
    (critical:Tendsto (fun i=>((split (A i) (C i)).card:ℝ)/Real.sqrt ((2*(v i).val:ℕ):ℝ)) atTop (𝓝 (Real.sqrt 2)))
    (R:ℕ) :
    ∀ᶠ i in atTop,∀ t:ZMod (v i),2*parityBudget (A i) (C i)<addOrderOf t → R<offsetCount (A i) (C i) t := by
  let b i:=parityBudget (A i) (C i)
  let a i:ℝ:=(A i).card
  let n i:ℝ:=v i
  have pos (i:ℕ):0<n i:=by dsimp only [n];positivity
  have sq (i:ℕ):Real.sqrt (n i)^2=n i:=Real.sq_sqrt (pos i).le
  have mass:Tendsto (fun i=>a i^2/n i) atTop (𝓝 1):=by
    have h:Tendsto (fun i=>a i/Real.sqrt (n i)) atTop (𝓝 1):= (balance A C full critical).1
    simpa only [div_pow,sq,one_pow] using h.pow 2
  have cap:Tendsto (fun i=>(b i:ℝ)/n i*R) atTop (𝓝 0):=by
    simpa using (budget_rate v A C grow critical).mul_const (R:ℝ)
  have law:=critical_offset_tradeoff v A C grow full critical (1/8) (by norm_num)
  filter_upwards [mass.eventually_const_lt (by norm_num : (1/2:ℝ)<1),cap.eventually_lt_const (by norm_num : (0:ℝ)<1/8),law] with i lower upper estimate
  intro t ord
  rw [lt_div_iff₀ (pos i)] at lower
  have twicea:(v i).val<2*(A i).card^2:=by
    have r:(v i:ℝ)<2*((A i).card:ℝ)^2:=by change n i<2*a i^2;linarith only [lower]
    exact_mod_cast r
  have apos:0<(A i).card^2:=by omega
  have chosen:b i*(v i).val<((A i).card^2+b i)*addOrderOf t:=calc
    _≤b i*(2*(A i).card^2):=by exact Nat.mul_le_mul_left _ twicea.le
    _=(A i).card^2*(2*b i):=by ring
    _<(A i).card^2*addOrderOf t:=Nat.mul_lt_mul_of_pos_left ord apos
    _≤_:=by gcongr;omega
  have point:=estimate t chosen
  by_contra! below
  have mono:=mul_le_mul_of_nonneg_left ((Nat.cast_le (α:=ℝ)).mpr below) (show 0≤(b i:ℝ) by positivity)
  have u:(b i:ℝ)*R<1/8*n i:=by
    rw [←div_lt_iff₀ (pos i)];convert upper using 1;ring
  change (1/8:ℝ)*n i<(b i:ℝ)*offsetCount (A i) (C i) t at point
  exact (not_le_of_gt (u.trans point)) mono

/-- The even and odd coordinate sets, added separately before the
carry is applied, share an unbounded number of sum residues. -/
theorem unshifted_parity_overlap (v:ℕ→ℕ+) (A C:∀ i,Finset (ZMod (v i)))
    (grow:Tendsto (fun i=>(v i).val) atTop atTop)
    (full:∀ i,split (A i) (C i)+split (A i) (C i)=univ)
    (critical:Tendsto (fun i=>((split (A i) (C i)).card:ℝ)/Real.sqrt ((2*(v i).val:ℕ):ℝ)) atTop (𝓝 (Real.sqrt 2))) :
    Tendsto (fun i=>((A i+A i)∩(C i+C i)).card) atTop atTop := by
  have rate:=budget_rate v A C grow critical
  apply tendsto_atTop.mpr;intro R
  filter_upwards [all_long_offsets v A C grow full critical R,rate.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with i law small
  have pos:0<(v i:ℝ):=by positivity
  rw [div_lt_iff₀ pos] at small
  have ord:2*parityBudget (A i) (C i)<addOrderOf (1:ZMod (v i)):=by
    rw [ZMod.addOrderOf_one]
    exact_mod_cast (show 2*(parityBudget (A i) (C i):ℝ)<(v i:ℝ) from by linarith only [small])
  have h:=law 1 ord
  simpa only [offsetCount,←vadd_finset_inter,card_vadd_finset] using h.le

#print axioms budget_rate
#print axioms all_long_offsets
#print axioms unshifted_parity_overlap
end Green33DifferenceMixing
