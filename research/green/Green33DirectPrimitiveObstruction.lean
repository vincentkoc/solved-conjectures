import Green33PrimitiveCosetLaw
import Green33TilingDivisorExclusion
import Green33ParitySlideCoordinates

/-! At degree budget tending to the Green constant, direct mixed
tilings need increasingly many distinct prime divisors. -/
namespace Green33Primitive
open Finset Filter Green33TilingObstruction Green33ReflectedLayers
open scoped Pointwise Classical Topology

theorem no_primitive {N:ℕ} [NeZero N] (A:Finset (ZMod N)) (no:noUnitDiff A) :primitivePairs A=0:=by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p h
  obtain ⟨pair,z⟩:=mem_filter.mp h
  obtain ⟨a,b⟩:=mem_product.mp pair
  exact no _ a _ b (mem_filter.mp z).2

/-- Ordinary even and odd coordinates of the original set. -/
def parityLayer (v:ℕ+) (D:Finset (ZMod (2*v.val))) (c:ZMod (2*v.val)):Finset (ZMod v):=
  cosetLayer (doubleHom v) c D

def directParity (v:ℕ+) (D:Finset (ZMod (2*v.val))):Prop:=
  direct (parityLayer v D 0) (parityLayer v D 1)

theorem direct_cost (v:ℕ+) (large:1<v.val) (D:Finset (ZMod (2*v.val))) (full:D+D=univ)
    (tile:directParity v D) (B:ℕ) (budget:D.card^2+2*D.card≤4*v.val+B) :
    2*(min (parityLayer v D 0).card (parityLayer v D 1).card)^2≤2^v.val.primeFactors.card*B := by
  let A:=parityLayer v D 0
  let C:=parityLayer v D 1
  have charge (c:ZMod (2*v.val)) (no:noUnitDiff (parityLayer v D c)) :
      2*(parityLayer v D c).card^2≤2^v.val.primeFactors.card*B:=by
    have cost:D.card^2+2*D.card≤2*Fintype.card (ZMod (2*v.val))+B:=by rw [ZMod.card];omega
    have h:=(coset_primitive_interval v.val large (doubleHom v) (double_coordinates v 0).1 c D full B cost).1
    change 2*v.val.totient*(parityLayer v D c).card^2≤2*v.val*primitivePairs (parityLayer v D c)+2^v.val.primeFactors.card*v.val.totient*B at h
    rw [no_primitive _ no,mul_zero,zero_add] at h
    apply Nat.le_of_mul_le_mul_left (c:=v.val.totient) _ (Nat.totient_pos.mpr v.pos)
    nlinarith only [h]
  rcases unit_exclusion large A C tile with a|b
  · exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (min_le_left ..) 2)).trans (charge 0 a)
  exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (min_le_right ..) 2)).trans (charge 1 b)

private def twice (v:ℕ+):ℕ+:=⟨2*v.val,by positivity⟩

/-- Uniformly on every critical sequence, direct tiling can occur
only when the normalized spectral cost is at least 1-o(1). -/
theorem critical_direct_cost {ι:Type} {l:Filter ι} (v:ι→ℕ+) (large:∀ i,1<(v i).val)
    (D:∀ i,Finset (ZMod (2*(v i).val))) (full:∀ i,D i+D i=univ)
    (grow:Tendsto (fun i=>2*(v i).val) l atTop)
    (crit:Tendsto (fun i=>((D i).card:ℝ)/Real.sqrt (2*(v i):ℝ)) l (𝓝 (Real.sqrt 2)))
    (t:ℝ) (th:t<1) : ∀ᶠ i in l,directParity (v i) (D i) →
    t<(2:ℝ)^(v i).val.primeFactors.card*(errorBudget (2*(v i).val) (D i).card:ℝ)/(2*(v i):ℝ) := by
  let q (i:ι):ℕ+:=twice (v i)
  have idx (i:ι):(q i).val=(2:ℕ+).val*(v i).val:=rfl
  have pos (i:ι):0<(q i:ℝ):=by positivity
  have cast (i:ι):(q i:ℝ)=2*(v i:ℝ):=by change ((2*(v i).val:ℕ):ℝ)=_;push_cast;rfl
  have critical:Tendsto (fun i=>((D i).card:ℝ)/Real.sqrt (q i)) l (𝓝 (Real.sqrt 2)):=by simpa only [cast] using crit
  have side (c:∀ i,ZMod (2*(v i).val)) : ∀ᶠ i in l,t<2*((parityLayer (v i) (D i) (c i)).card:ℝ)^2/(q i:ℝ):=by
    have mass:=critical_coset_size q v 2 idx D full (fun i=>doubleHom (v i)) (fun i=>(double_coordinates (v i) 0).1) c grow critical
    have sq:= (mass.pow 2).const_mul 2
    have scalar:2*(Real.sqrt 2/((2:ℕ+):ℝ))^2=1:=by norm_num [div_pow,Real.sq_sqrt]
    have e (i:ι):2*(((parityLayer (v i) (D i) (c i)).card:ℝ)/Real.sqrt (q i))^2=
        2*((parityLayer (v i) (D i) (c i)).card:ℝ)^2/(q i:ℝ):=by rw [div_pow,Real.sq_sqrt (pos i).le];ring
    change Tendsto (fun i=>2*(_/Real.sqrt (q i))^2) l (𝓝 _) at sq
    rw [scalar] at sq
    exact (sq.congr e).eventually_const_lt th
  filter_upwards [side (fun _=>0),side (fun _=>1)] with i left right
  intro direct
  let A:=parityLayer (v i) (D i) 0
  let C:=parityLayer (v i) (D i) 1
  let b:=errorBudget (2*(v i).val) (D i).card
  have fit: (D i).card^2+2*(D i).card≤4*(v i).val+b:=by
    have h:=fits (2*(v i).val) (D i).card;dsimp only [b];omega
  have cost:=direct_cost (v i) (large i) (D i) (full i) direct b fit
  change 2*(min A.card C.card)^2≤_ at cost
  rw [←cast]
  by_cases le:A.card≤C.card
  · rw [min_eq_left le] at cost
    exact left.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast cost) (pos i).le)
  rw [min_eq_right (le_of_not_ge le)] at cost
  exact right.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast cost) (pos i).le)

/-- For each fixed R, sufficiently late bases cannot tile the mixed
layer at any index where the inner group order has at most R primes. -/
theorem excludes_bounded_direct {ι:Type} {l:Filter ι} (v:ι→ℕ+) (large:∀ i,1<(v i).val)
    (D:∀ i,Finset (ZMod (2*(v i).val))) (full:∀ i,D i+D i=univ)
    (grow:Tendsto (fun i=>2*(v i).val) l atTop)
    (crit:Tendsto (fun i=>((D i).card:ℝ)/Real.sqrt (2*(v i):ℝ)) l (𝓝 (Real.sqrt 2)))
    (R:ℕ) : ∀ᶠ i in l,(v i).val.primeFactors.card≤R → ¬directParity (v i) (D i) := by
  let q (i:ι):ℕ+:=twice (v i)
  have cast (i:ι):(q i:ℝ)=2*(v i:ℝ):=by change ((2*(v i).val:ℕ):ℝ)=_;push_cast;rfl
  have critical:Tendsto (fun i=>((D i).card:ℝ)/Real.sqrt (q i)) l (𝓝 (Real.sqrt 2)):=by simpa only [cast] using crit
  have vanish:=budget_vanishes q (fun i=>(D i).card) grow critical
  have small:Tendsto (fun i=>(2:ℝ)^R*(errorBudget (2*(v i).val) (D i).card:ℝ)/(2*(v i):ℝ)) l (𝓝 0):=by
    have h:=vanish.const_mul ((2:ℝ)^R)
    simp only [mul_zero,←mul_div_assoc] at h
    have valq (i:ι):(q i).val=2*(v i).val:=rfl
    simpa only [valq,Nat.cast_mul,Nat.cast_ofNat] using h
  have big:=critical_direct_cost v large D full grow crit (1/2) (by norm_num)
  filter_upwards [big,small.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with i lower upper
  intro few tile
  have cost:=lower tile
  have le:(2:ℝ)^(v i).val.primeFactors.card≤2^R:=pow_le_pow_right₀ (by norm_num) few
  have compare: (2:ℝ)^(v i).val.primeFactors.card*(errorBudget (2*(v i).val) (D i).card:ℝ)/(2*(v i):ℝ)≤
      2^R*(errorBudget (2*(v i).val) (D i).card:ℝ)/(2*(v i):ℝ):=by gcongr
  exact (not_lt_of_ge compare) (upper.trans cost)

/-- Any critical family with eventually unique mixed representations
must have a number of distinct inner prime divisors tending to infinity. -/
theorem direct_prime_divergence {ι:Type} {l:Filter ι} (v:ι→ℕ+) (large:∀ i,1<(v i).val)
    (D:∀ i,Finset (ZMod (2*(v i).val))) (full:∀ i,D i+D i=univ)
    (grow:Tendsto (fun i=>2*(v i).val) l atTop)
    (crit:Tendsto (fun i=>((D i).card:ℝ)/Real.sqrt (2*(v i):ℝ)) l (𝓝 (Real.sqrt 2)))
    (tiling:∀ᶠ i in l,directParity (v i) (D i)) :
    Tendsto (fun i=>(v i).val.primeFactors.card) l atTop := by
  apply tendsto_atTop.mpr;intro R
  filter_upwards [excludes_bounded_direct v large D full grow crit R,tiling] with i exclude direct
  exact le_of_lt (lt_of_not_ge (fun h=>exclude h direct))

#print axioms no_primitive
#print axioms excludes_bounded_direct
#print axioms direct_prime_divergence
#print axioms direct_cost
#print axioms critical_direct_cost
end Green33Primitive
