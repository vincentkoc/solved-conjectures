import Green33DirectPrimitiveObstruction
import Green33UniformPrimitiveQuotients

/-! A missing unit-difference test in any cyclic quotient of one
coset forces a finite gap. One prime in an index-two layer already
gives the limiting coefficient three halves. -/
namespace Green33Primitive
open Finset Green33ReflectedLayers Filter
open scoped Pointwise Classical Topology

theorem quotient_gap {G H:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [Fintype H] [DecidableEq H] (M:ℕ+) (large:1<M.val) (π:H→+ZMod M)
    (onto:Function.Surjective π) (f:H→+G) (inj:Function.Injective f) (c:G)
    (D:Finset G) (full:D+D=univ) (B:ℕ) (budget:D.card^2+2*D.card≤2*Fintype.card G+B)
    (miss:projectedPairs π (cosetLayer f c D) (units M)=0) :
    (Fintype.card H:ℝ)*D.card≤((Fintype.card G:ℝ)*Real.sqrt ((2:ℝ)^M.val.primeFactors.card/2)+
      (Fintype.card G-Fintype.card H:ℝ))*Real.sqrt B := by
  let A:=cosetLayer f c D
  have inc:= (projected_primitive_interval M.val large π onto f inj c D full B budget).1
  rw [miss,mul_zero,zero_add] at inc
  have small:2*A.card^2≤2^M.val.primeFactors.card*B:=by
    apply Nat.le_of_mul_le_mul_left (c:=M.val.totient) _ (Nat.totient_pos.mpr M.pos)
    change 2*M.val.totient*A.card^2≤2^M.val.primeFactors.card*M.val.totient*B at inc
    nlinarith only [inc]
  have real_small:2*(A.card:ℝ)^2≤(2:ℝ)^M.val.primeFactors.card*B:=by exact_mod_cast small
  have root:(A.card:ℝ)≤Real.sqrt ((2:ℝ)^M.val.primeFactors.card/2)*Real.sqrt B:=by
    rw [←Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le;linarith only [real_small]
  have global (ξ:AddChar G ℂ) (non:ξ≠0):‖∑ a∈D,ξ a‖≤Real.sqrt B:=by
    have b:(D.card:ℝ)^2+2*D.card≤2*Fintype.card G+B:=by exact_mod_cast budget
    have h:=Green33Fourier.character_norm_sq_bound D full ξ non
    apply Real.le_sqrt_of_sq_le;linarith only [b,h]
  have mass:=(abs_le.mp (coset_size_sharp D _ f inj c global)).1
  change -_≤(Fintype.card G:ℝ)*A.card-(Fintype.card H:ℝ)*D.card at mass
  nlinarith only [mass,mul_le_mul_of_nonneg_left root (show 0≤(Fintype.card G:ℝ) by positivity)]

/-- At any even order, a parity layer that misses all primitive
differences modulo a prime power gives 9q ≤ 4k²+9k. The tested
prime and the parity may change with the order. -/
theorem parity_prime_power_gap (v M:ℕ+) (large:1<M.val) (one:M.val.primeFactors.card=1)
    (π:ZMod v→+ZMod M) (onto:Function.Surjective π) (c:ZMod (2*v.val))
    (D:Finset (ZMod (2*v.val))) (full:D+D=univ)
    (miss:projectedPairs π (parityLayer v D c) (units M)=0):
    18*v.val≤4*D.card^2+9*D.card := by
  let k:=D.card
  let B:=errorBudget (2*v.val) k
  have enough:4*v.val≤k^2+2*k:=by
    have many:1<Fintype.card (AddChar (ZMod (2*v.val)) ℂ):=by rw [AddChar.card_eq,ZMod.card];have h:=v.pos;omega
    let _ : Nontrivial (AddChar (ZMod (2*v.val)) ℂ):=Fintype.one_lt_card_iff_nontrivial.mp many
    obtain ⟨ξ,ne⟩:=exists_ne (0:AddChar (ZMod (2*v.val)) ℂ)
    have h:=Green33Fourier.character_norm_sq_bound D full ξ ne
    rw [ZMod.card] at h
    push_cast at h
    have out:(4:ℝ)*v≤(D.card:ℝ)^2+2*D.card:=by nlinarith only [h,sq_nonneg ‖∑ a∈D,ξ a‖]
    exact_mod_cast out
  have expr:B+4*v.val=k^2+2*k:=by dsimp [B,errorBudget];omega
  have fit:D.card^2+2*D.card≤2*Fintype.card (ZMod (2*v.val))+B:=by rw [ZMod.card];change k^2+2*k≤_;omega
  have raw:=quotient_gap M large π onto (doubleHom v) (double_coordinates v 0).1 c D full B fit miss
  rw [one,pow_one,div_self (by norm_num : (2:ℝ)≠0),Real.sqrt_one,ZMod.card,ZMod.card] at raw
  push_cast at raw
  have pos:0<(v:ℝ):=by positivity
  have cap:(k:ℝ)≤3*Real.sqrt B:=by
    apply le_of_mul_le_mul_left (a:=(v:ℝ)) _ pos
    dsimp only [k];nlinarith only [raw]
  have sq:=pow_le_pow_left₀ (show 0≤(k:ℝ) by positivity) cap 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg B)] at sq
  have kn:k^2≤9*B:=by exact_mod_cast (show (k:ℝ)^2≤9*B from by nlinarith only [sq])
  change 18*v.val≤4*k^2+9*k;omega

/-- One residue class modulo any prime divisor of the inner order,
with no restriction on the remaining distinct prime factors. -/
theorem concentrated_parity_bound (v:ℕ+) {p:ℕ} (prime:p.Prime) (div:p∣v.val)
    (c:ZMod (2*v.val)) (D:Finset (ZMod (2*v.val))) (full:D+D=univ) (t:ZMod p)
    (concentrated:∀ x∈parityLayer v D c,(ZMod.castHom div (ZMod p)) x=t) :
    18*v.val≤4*D.card^2+9*D.card := by
  let m:ℕ+:=⟨p,prime.pos⟩
  let π:ZMod v→+ZMod m:=(ZMod.castHom div (ZMod p)).toAddMonoidHom
  have one:m.val.primeFactors.card=1:=by change p.primeFactors.card=1;rw [Nat.Prime.primeFactors prime,card_singleton]
  apply parity_prime_power_gap v m prime.one_lt one π (ZMod.castHom_surjective div) c D full
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro pair h
  obtain ⟨mem,z⟩:=mem_filter.mp h
  obtain ⟨a,b⟩:=mem_product.mp mem
  have zero:π (pair.1-pair.2)=0:=by
    change (ZMod.castHom div (ZMod p)) (pair.1-pair.2)=0
    rw [map_sub,concentrated _ a,concentrated _ b,sub_self]
  have unit:= (mem_filter.mp z).2
  change IsUnit (π (pair.1-pair.2)) at unit
  rw [zero] at unit
  let _ : Fact (1<p):=⟨prime.one_lt⟩
  exact (not_isUnit_zero (M₀:=ZMod p)) unit

/-- A convergent normalized size along such bases is at least 3/2.
The prime-power test can be chosen separately at every modulus. -/
theorem prime_power_density {ι:Type} {l:Filter ι} [l.NeBot] (v M:ι→ℕ+)
    (large:∀ i,1<(M i).val) (one:∀ i,(M i).val.primeFactors.card=1)
    (π:∀ i,ZMod (v i)→+ZMod (M i)) (onto:∀ i,Function.Surjective (π i))
    (c:∀ i,ZMod (2*(v i).val)) (D:∀ i,Finset (ZMod (2*(v i).val))) (full:∀ i,D i+D i=univ)
    (miss:∀ i,projectedPairs (π i) (parityLayer (v i) (D i) (c i)) (units (M i))=0)
    (grow:Tendsto (fun i=>2*(v i).val) l atTop) (L:ℝ)
    (lim:Tendsto (fun i=>((D i).card:ℝ)/Real.sqrt (2*(v i):ℝ)) l (𝓝 L)) : 3/2≤L := by
  let q (i:ι):ℝ:=2*(v i:ℝ)
  let k (i:ι):ℝ:=(D i).card
  have pos (i:ι):0<q i:=by dsimp [q];positivity
  have big:Tendsto q l atTop:=by simpa only [Function.comp_def,Nat.cast_mul,Nat.cast_ofNat,q] using (tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow
  have sqrt_sq (i:ι):Real.sqrt (q i)^2=q i:=Real.sq_sqrt (pos i).le
  have square:Tendsto (fun i=>k i^2/q i) l (𝓝 (L^2)):=by simpa only [div_pow,sqrt_sq] using (show Tendsto (fun i=>k i/Real.sqrt (q i)) l (𝓝 L) from lim).pow 2
  have lin:Tendsto (fun i=>k i/q i) l (𝓝 0):=by
    have base:Tendsto (fun i=>k i/Real.sqrt (q i)) l (𝓝 L):=lim
    have h:=base.div_atTop (Real.tendsto_sqrt_atTop.comp big)
    simpa only [Function.comp_apply,div_div,←sq,sqrt_sq] using h
  have upper:Tendsto (fun i=>4*(k i^2/q i)+9*(k i/q i)) l (𝓝 (4*L^2)):=by
    simpa using (square.const_mul 4).add (lin.const_mul 9)
  have each (i:ι):(9:ℝ)≤4*(k i^2/q i)+9*(k i/q i):=by
    have h:=parity_prime_power_gap (v i) (M i) (large i) (one i) (π i) (onto i) (c i) (D i) (full i) (miss i)
    have finite:9*q i≤4*k i^2+9*k i:=by
      have he:(18:ℝ)*(v i:ℝ)≤4*((D i).card:ℝ)^2+9*(D i).card:=by exact_mod_cast h
      dsimp [q,k];linarith only [he]
    rw [←mul_div_assoc,←mul_div_assoc,←add_div,le_div_iff₀ (pos i)]
    exact finite
  have lower:=le_of_tendsto_of_tendsto' tendsto_const_nhds upper each
  have non:0≤L:=le_of_tendsto_of_tendsto' tendsto_const_nhds lim (fun i=>by positivity)
  nlinarith only [lower,non]

#print axioms concentrated_parity_bound
#print axioms prime_power_density
#print axioms quotient_gap
#print axioms parity_prime_power_gap
end Green33Primitive
