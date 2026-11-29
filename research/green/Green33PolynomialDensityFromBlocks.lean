import Green33PolynomialBlockCounts

/-! From translated block bounds to density zero with a growing numerator error. -/
namespace Green33PolynomialBudgets
open Finset Filter Polynomial
open scoped Classical Topology

noncomputable def hitCount (E:ℕ→ℕ→Prop) (H b V:ℕ):ℕ:=
  ((range V).filter (fun i=>E H (b+i))).card

private theorem shifted_count (E:ℕ→Prop) (b V t:ℕ) :
    ((range V).filter (fun i=>E (b+i))).card≤t+((range V).filter (fun j=>E (b+t+j))).card := by
  let B:=(range V).filter (fun j=>E (b+t+j))
  have sub:(range V).filter (fun i=>E (b+i))⊆range t∪B.image (fun j=>t+j):=by
    intro i hi; obtain ⟨idx,hit⟩:=mem_filter.mp hi
    rcases lt_or_ge i t with early|late
    · exact mem_union_left _ (mem_range.mpr early)
    · apply mem_union_right
      refine mem_image.mpr ⟨i-t,mem_filter.mpr ⟨mem_range.mpr ((Nat.sub_le ..).trans_lt (mem_range.mp idx)),?_⟩,by omega⟩
      rwa [show b+t+(i-t)=b+i by omega]
  exact (card_le_card sub).trans ((card_union_le ..).trans (by rw [card_range];exact Nat.add_le_add_left card_image_le _))

/-- Whenever only boundedly many witnesses fit in each fixed-width block
beyond scale b^r ≫ H, an error H(V)=o(V^r) has zero density in every
sequence of length-V intervals. -/
theorem vanishing_from_blocks (E:ℕ→ℕ→Prop) (r:ℕ) (rp:0<r)
    (law:∃ M:ℕ,∀ L:ℕ,∃ C:ℕ,0<C ∧ ∀ H b:ℕ,C*(H+1)≤b^r → hitCount E H b L≤M)
    (H b:ℕ→ℕ) (small:Tendsto (fun V:ℕ=>(H V:ℝ)/(V:ℝ)^r) atTop (𝓝 0)) :
    Tendsto (fun V:ℕ=>(hitCount E (H V) (b V) V:ℝ)/V) atTop (𝓝 0) := by
  obtain ⟨M,law⟩:=law
  have grows:Tendsto (fun V:ℕ=>V^r) atTop atTop:=
    tendsto_atTop_mono (fun V=>Nat.le_self_pow rp.ne' V) tendsto_id
  have reals:Tendsto (fun V:ℕ=>(V:ℝ)^r) atTop atTop:=by
    simpa only [Function.comp_def,Nat.cast_pow] using (tendsto_natCast_atTop_atTop (R:=ℝ)).comp grows
  have plus:Tendsto (fun V:ℕ=>((H V:ℝ)+1)/(V:ℝ)^r) atTop (𝓝 0):=by
    simpa only [add_div,zero_add,add_zero] using small.add (reals.const_div_atTop 1)
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨L,large⟩:=exists_nat_gt (2*((M:ℝ)+1)/ε+1)
  have lp:0<L:=by
    by_contra! h;have eq:L=0:=by omega
    rw [eq,Nat.cast_zero] at large
    linarith only [large,show 0≤2*((M:ℝ)+1)/ε by positivity]
  have frac:(M:ℝ)+1≤(ε/2)*L:=by
    have t:= (div_lt_iff₀ ep).mp (show 2*((M:ℝ)+1)/ε<L by linarith only [large])
    linarith
  obtain ⟨C,cp,block⟩:=law L
  have pos:0<(C:ℝ)*(L:ℝ)^r:=by positivity
  have tiny:=plus.eventually_lt_const (show 0<1/((C:ℝ)*(L:ℝ)^r) by positivity)
  have tail:∀ᶠ V:ℕ in atTop,2*((M:ℝ)+1)/ε<(V:ℝ):=tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [tiny,tail,eventually_ge_atTop 1] with V smallV late vp
  have vr:0<(V:ℝ):=by exact_mod_cast vp
  have raw:= (div_lt_div_iff₀ (pow_pos vr r) pos).mp smallV
  have cap:C*(H V+1)*L^r≤V^r:=by
    exact_mod_cast (show (C:ℝ)*((H V:ℝ)+1)*(L:ℝ)^r≤(V:ℝ)^r by nlinarith only [raw])
  let t:=V/L+1
  have hi:V≤t*L:=by
    have m:=Nat.mod_add_div V L;have rem:=Nat.mod_lt V lp;dsimp [t];rw [Nat.add_mul,Nat.mul_comm (V/L) L,one_mul];omega
  have base:C*(H V+1)≤t^r:=by
    have h:=Nat.pow_le_pow_left hi r
    rw [mul_pow] at h
    by_contra! bad
    have contra:=Nat.mul_lt_mul_of_pos_right bad (pow_pos lp r)
    omega
  have fit:∀ u:ℕ,((range L).filter fun i=>E (H V) (t+(u+i))).card≤M:=by
    intro u
    have f:=block (H V) (t+u) (base.trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) _))
    simpa only [hitCount,add_assoc] using f
  have bound:=count_from_blocks (fun n=>E (H V) (t+n)) L M lp fit (b V) V
  have shift:=shifted_count (E (H V)) (b V) V t
  have bn:hitCount E (H V) (b V) V ≤ ((V/L)+1)*(M+1):=by
    change ((range V).filter (fun i=>E (H V) (b V+i))).card ≤ _
    have aux: ((range V).filter (fun j=>E (H V) (b V+t+j))).card ≤ (V/L+1)*M:=by
      simpa only [show ∀ i,b V+t+i=t+(b V+i) by intro i;omega] using bound
    dsimp [t] at shift
    nlinarith only [shift,aux]
  have lift: (hitCount E (H V) (b V) V:ℝ)≤(((V/L:ℕ):ℝ)+1)*((M:ℝ)+1):=by exact_mod_cast bn
  have div: (L:ℝ)*((V/L:ℕ):ℝ)≤V:=by exact_mod_cast Nat.mul_div_le V L
  have bonus:= (div_lt_iff₀ ep).mp late
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) vr.le)]
  apply (div_lt_iff₀ vr).mpr
  nlinarith only [lift,bonus,mul_le_mul_of_nonneg_right frac (Nat.cast_nonneg (α:=ℝ) (V/L)),mul_le_mul_of_nonneg_left div (show 0≤ε/2 by positivity)]

#print axioms vanishing_from_blocks
end Green33PolynomialBudgets
