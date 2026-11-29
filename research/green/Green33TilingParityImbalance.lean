import Green33ReflectedQuotientVariance
import Green33OneSidedUnitSieve
import Green33TilingBalancedLayers

/-! Unit exclusion in a cyclic tiling forces an imbalance between the
two cardinalities whenever their reflected differences cover the group. -/
namespace Green33ParityVariance
open Finset Green33TilingObstruction Green33TotientObstruction
open scoped Classical Pointwise

private theorem excluded_weight {N:ℕ} [NeZero N] (large:1<N) (A B:Finset (ZMod N))
    (s t:ZMod N) (ra:reflected A s) (rb:reflected B t) (card:N=A.card*B.card)
    (cover:(A-A)∪(B-B)=univ) (no:noUnitDiff A) :
    2*(N.totient:ℤ)*(A.card:ℤ)^2≤(2:ℤ)^N.primeFactors.card*N*(((A.card:ℤ)-B.card)^2+A.card+B.card) := by
  let R (z:ZMod N):ℕ:=((A×ˢA).filter (fun v=>v.1-v.2=z)).card
  let w (z:ZMod N):ℤ:=(N:ℤ)*R z-(A.card:ℤ)^2
  have sums (J:Finset (ZMod N)): (∑ z∈J,w z)=(N:ℤ)*(targetPairs A J).card-(A.card:ℤ)^2*J.card:=by
    have count:(∑ z∈J,R z)=(targetPairs A J).card:=by
      dsimp only [R,targetPairs]
      convert sum_card_fiberwise_eq_card_filter (A×ˢA) J (fun v=>v.1-v.2)
    have lift:(∑ z∈J,(R z:ℤ))=((targetPairs A J).card:ℤ):=by exact_mod_cast count
    simp only [w,sum_sub_distrib,←mul_sum,lift,sum_const,nsmul_eq_mul];ring
  have missing (z:ZMod N) (unit:IsUnit z):w z= -(A.card:ℤ)^2:=by
    have zero:R z=0:=by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro v h
      obtain ⟨inA,e⟩:=mem_filter.mp h
      obtain ⟨a,b⟩:=mem_product.mp inA
      exact no _ a _ b (e ▸ unit)
    simp [w,zero]
  have bound:=weighted_unit_deficit N large w ((N:ℤ)*(((A.card:ℤ)-B.card)^2+A.card+B.card))
    ((A.card:ℤ)^2) missing (fun d div=>by
      have positive:0<d:=Nat.pos_of_dvd_of_pos div (NeZero.pos _)
      let _ : NeZero d:=⟨positive.ne'⟩
      dsimp only
      rw [sums]
      have out:=kernel_variance A B s t ra rb ((ZMod.card N).trans card) cover (residue div) (ZMod.castHom_surjective div)
      simp only [ZMod.card] at out
      convert out)
  linarith only [bound]

/-- The source group has order N = |A||B| by unique mixed
representation. The estimate retains the exact number of prime divisors. -/
theorem prime_imbalance (N:ℕ) [NeZero N] (large:1<N) (A B:Finset (ZMod N))
    (s t:ZMod N) (ra:reflected A s) (rb:reflected B t) (tile:direct A B) (cover:(A-A)∪(B-B)=univ) :
    2*(N.totient:ℤ)*(min (A.card:ℤ) B.card)^2≤
      (2:ℤ)^N.primeFactors.card*N*(((A.card:ℤ)-B.card)^2+A.card+B.card) := by
  have card:N=A.card*B.card:=by
    have count:=Fintype.card_congr (Equiv.ofBijective _ tile)
    simpa only [Fintype.card_prod,Fintype.card_coe,ZMod.card] using count.symm
  have l:0 ≤ min (A.card:ℤ) B.card:=le_min (by positivity) (by positivity)
  have apply_min (a:ℤ) (small:min (A.card:ℤ) B.card≤a) :
      2*(N.totient:ℤ)*(min (A.card:ℤ) B.card)^2≤2*(N.totient:ℤ)*a^2:=by
    gcongr
  rcases unit_exclusion large A B tile with a|b
  · exact (apply_min _ (min_le_left ..)).trans (excluded_weight large A B s t ra rb card cover a)
  have bound:=excluded_weight large B A t s rb ra (card.trans (Nat.mul_comm ..)) ((union_comm (B-B) (A-A)).trans cover) b
  have small:=(apply_min _ (min_le_right ..)).trans bound
  nlinarith only [small]

#print axioms prime_imbalance
end Green33ParityVariance
