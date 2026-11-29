import Green33AllPrimitiveProjections
import Green33PrimitiveQuotientGap

/-! A missing unit-difference test in either parity layer at order
2v forces the Fourier budget to exceed a constant times v^(1-δ),
for every fixed positive δ. This includes every direct mixed tiling. -/
namespace Green33Primitive
open Finset Green33ReflectedLayers Green33TilingObstruction Filter
open scoped Classical Pointwise Topology

/-- An explicit finite version, using natural powers only. All prime
factors of the orders and the surjective quotient are unrestricted. -/
theorem missing_power_gap (j:ℕ) (v M:ℕ+) (large:1<M.val) (π:ZMod v→+ZMod M)
    (onto:Function.Surjective π) (c:ZMod (2*v.val)) (D:Finset (ZMod (2*v.val)))
    (full:D+D=univ) (B:ℕ) (budget:D.card^2+2*D.card≤4*v.val+B)
    (miss:projectedPairs π (parityLayer v D c) (units M)=0) :
    v.val^j≤9^(j+1)*(2^(j+1))^(2^(j+1))*B^(j+1) := by
  let r:=M.val.primeFactors.card
  let S:ℝ:=(2:ℝ)^r
  have sone:1≤S:=one_le_pow₀ (by norm_num)
  have spos:0<S:=zero_lt_one.trans_le sone
  have pos:0<(v:ℝ):=by positivity
  have fit:D.card^2+2*D.card≤2*Fintype.card (ZMod (2*v.val))+B:=by rw [ZMod.card];omega
  have gap:=quotient_gap M large π onto (doubleHom v) (double_coordinates v 0).1 c D full B fit miss
  rw [ZMod.card,ZMod.card] at gap
  push_cast at gap
  have k:(D.card:ℝ)≤(2*Real.sqrt (S/2)+1)*Real.sqrt B:=by
    apply le_of_mul_le_mul_left (a:=(v:ℝ)) _ pos
    change (v:ℝ)*_≤(2*v*Real.sqrt (S/2)+(2*v-v))*Real.sqrt B at gap
    linarith only [gap]
  have below:Real.sqrt (S/2)≤Real.sqrt S:=Real.sqrt_le_sqrt (by linarith only [spos])
  have one:1≤Real.sqrt S:=by simpa using Real.sqrt_le_sqrt sone
  have small:(D.card:ℝ)≤3*Real.sqrt S*Real.sqrt B:=
    k.trans (mul_le_mul_of_nonneg_right (by linarith only [below,one]) (Real.sqrt_nonneg _))
  have squared:=pow_le_pow_left₀ (show 0≤(D.card:ℝ) by positivity) small 2
  rw [mul_pow,mul_pow,Real.sq_sqrt spos.le,Real.sq_sqrt (Nat.cast_nonneg B)] at squared
  have sized:D.card^2≤9*2^r*B:=by
    exact_mod_cast (show (D.card:ℝ)^2≤9*(2:ℝ)^r*B from by change _≤9*S*B; linarith only [squared])
  have count:(D+D).card≤D.card*D.card:=card_add_le
  rw [full,card_univ,ZMod.card,←sq] at count
  have vbound:v.val≤9*2^r*B:=(by omega : v.val≤D.card^2) |>.trans sized
  have order:M.val≤v.val:=by simpa only [ZMod.card] using Fintype.card_le_of_surjective π onto
  have cost:=Green33ParityVariance.prime_count_cost M.val (2^(j+1)) M.pos (Nat.one_le_pow _ _ (by decide))
  have ar:(2^r:ℕ)^(j+1)≤(2^(j+1))^(2^(j+1))*v.val:=by
    rw [←pow_mul,Nat.mul_comm r _,pow_mul]
    exact cost.trans (Nat.mul_le_mul_left _ order)
  apply Nat.le_of_mul_le_mul_right (c:=v.val) _ v.pos
  calc
    _=v.val^(j+1):=(pow_succ _ _).symm
    _≤(9*2^r*B)^(j+1):=Nat.pow_le_pow_left vbound _
    _=9^(j+1)*(2^r)^(j+1)*B^(j+1):=by simp only [mul_pow]
    _≤9^(j+1)*((2^(j+1))^(2^(j+1))*v.val)*B^(j+1):=by gcongr
    _=_:=by ring

/-- Direct mixed tilings have the power-size deficit at every even
order, without reflection or a restriction on the number of primes. -/
theorem direct_power_gap (j:ℕ) (v:ℕ+) (large:1<v.val) (D:Finset (ZMod (2*v.val)))
    (full:D+D=univ) (tile:directParity v D) :
    v.val^j≤9^(j+1)*(2^(j+1))^(2^(j+1))*(errorBudget (2*v.val) D.card)^(j+1) := by
  have fit:D.card^2+2*D.card≤4*v.val+errorBudget (2*v.val) D.card:=by
    have h:=fits (2*v.val) D.card;omega
  have side (c:ZMod (2*v.val)) (no:noUnitDiff (parityLayer v D c)) :
      v.val^j≤9^(j+1)*(2^(j+1))^(2^(j+1))*(errorBudget (2*v.val) D.card)^(j+1) := by
    apply missing_power_gap j v v large (AddMonoidHom.id _) Function.surjective_id c D full _ fit
    exact no_primitive _ no
  rcases unit_exclusion large _ _ tile with x|y
  · exact side 0 x
  exact side 1 y


private theorem mixed_onto (v:ℕ+) (D:Finset (ZMod (2*v.val))) (full:D+D=univ) :
    Function.Surjective (fun p:parityLayer v D 0 × parityLayer v D 1=>(p.1:ZMod v)+(p.2:ZMod v)) := by
  let A:=parityLayer v D 0
  let B:=parityLayer v D 1
  have cover:Green33SingerBlockingLayers.split (univ:Finset (ZMod v)) univ=univ:=by
    apply eq_univ_of_card
    rw [Green33SingerBlockingLayers.split_card,card_univ,ZMod.card,ZMod.card];omega
  have sub:D⊆Green33SingerBlockingLayers.split A B:=by
    intro x hx
    have all:x∈Green33SingerBlockingLayers.split (univ:Finset (ZMod v)) univ:=cover ▸ mem_univ _
    rcases mem_union.mp all with even|odd
    · obtain ⟨t,_,rfl⟩:=mem_image.mp even
      exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,by simpa using hx⟩))
    obtain ⟨t,_,rfl⟩:=mem_image.mp odd
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hx⟩))
  have cross:= (Green33ParitySlides.full_layers A B (by
    apply eq_univ_of_forall
    intro x
    exact (add_subset_add sub sub) (show x∈D+D from full ▸ mem_univ _))).1
  intro x
  obtain ⟨a,ha,b,hb,e⟩:=mem_add.mp (show x∈A+B from cross ▸ mem_univ _)
  exact ⟨(⟨a,ha⟩,⟨b,hb⟩),e⟩

/-- At every modulus where the finite power test succeeds, two distinct
even-odd pairs of labels represent the same odd residue. -/
theorem repeated_mixed_pairs (j:ℕ) (v:ℕ+) (large:1<v.val) (D:Finset (ZMod (2*v.val)))
    (full:D+D=univ)
    (saving:9^(j+1)*(2^(j+1))^(2^(j+1))*(errorBudget (2*v.val) D.card)^(j+1)<v.val^j) :
    ∃ p p':parityLayer v D 0 × parityLayer v D 1, p≠p' ∧
      (p.1:ZMod v)+(p.2:ZMod v)=(p'.1:ZMod v)+(p'.2:ZMod v) := by
  by_contra! unique
  apply (not_lt_of_ge (direct_power_gap j v large D full ⟨?_,mixed_onto v D full⟩)) saving
  intro p p' eq
  by_contra ne
  exact unique p p' ne eq

/-- A fixed power saving rules out unique mixed sums at every late
index, irrespective of how the group order factors. -/
theorem repeated_mixed_eventually {ι:Type} {l:Filter ι} (j:ℕ) (v:ι→ℕ+)
    (large:∀ i,1<(v i).val) (D:∀ i,Finset (ZMod (2*(v i).val))) (full:∀ i,D i+D i=univ)
    (saving:Tendsto (fun i=>(errorBudget (2*(v i).val) (D i).card:ℝ)^(j+1)/(v i:ℝ)^j) l (𝓝 0)):
    ∀ᶠ i in l,∃ p p':parityLayer (v i) (D i) 0 × parityLayer (v i) (D i) 1, p≠p' ∧
      (p.1:ZMod (v i))+(p.2:ZMod (v i))=(p'.1:ZMod (v i))+(p'.2:ZMod (v i)) := by
  let C:ℕ:=9^(j+1)*(2^(j+1))^(2^(j+1))
  have h:=saving.const_mul (C:ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const (by norm_num : (0:ℝ)<1)] with i hi
  have pos:0<(v i:ℝ)^j:=by positivity
  rw [←mul_div_assoc,div_lt_iff₀ pos,one_mul] at hi
  apply repeated_mixed_pairs j (v i) (large i) (D i) (full i)
  change C*_ < _
  exact_mod_cast hi

#print axioms repeated_mixed_pairs
#print axioms repeated_mixed_eventually
#print axioms missing_power_gap
#print axioms direct_power_gap
end Green33Primitive
