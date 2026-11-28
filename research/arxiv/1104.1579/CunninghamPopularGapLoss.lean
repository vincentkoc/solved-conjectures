import CunninghamPopularGapSieve
import CunninghamOrbitIsolation

/-! A uniform Selberg loss estimate for an arbitrary subset of the positive gaps. -/
namespace CunninghamChain.PopularGaps
open Finset Real

private noncomputable def w (q : ℕ) := (q:ℝ)^(-(7/8:ℝ))
private noncomputable def v (q : ℕ) := (q:ℝ)^(-(11/8:ℝ))

private theorem sparse_divisors (Q I : Finset ℕ) (H : ℕ) (sub : I⊆range H)
    (pr : ∀ q∈Q,q.Prime) :
    (∑ i∈I,∑ q∈Q.filter (fun q => q∣i+1),w q) ≤
      sqrt ((I.card:ℝ)*H)*(∑' q : ℕ,v q) := by
  classical
  have sm : Summable v := Real.summable_nat_rpow.mpr (by norm_num)
  have vpos (q) : 0≤v q := Real.rpow_nonneg (Nat.cast_nonneg _) _
  simp_rw [sum_filter]
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sm.sum_le_tsum Q (fun q _ => vpos q)) (sqrt_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  let T := I.filter (fun i => q∣i+1)
  have ci : T.card≤I.card := card_filter_le ..
  have ch : T.card≤H/q := by
    rw [←Nat.card_multiples]
    exact card_le_card (filter_subset_filter _ sub)
  have cm : T.card*q≤H := (Nat.mul_le_mul_right q ch).trans (Nat.div_mul_le_self ..)
  have cap : (T.card:ℝ)*((T.card:ℝ)*q)≤I.card*H := by
    exact_mod_cast (Nat.mul_le_mul ci cm)
  have qp : 0<(q:ℝ) := by exact_mod_cast (pr q hq).pos
  have root : (T.card:ℝ)*sqrt q ≤ sqrt ((I.card:ℝ)*H) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt qp.le,pow_two]
    linarith only [cap,show (T.card:ℝ)*T.card*q=T.card*((T.card:ℝ)*q) by ring]
  have power : sqrt q * v q=w q := by
    rw [Real.sqrt_eq_rpow,v,w,←Real.rpow_add qp]
    norm_num
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  change (T.card:ℝ)*w q≤_
  rw [←power,←mul_assoc]
  exact mul_le_mul_of_nonneg_right root (vpos q)

/-- The loss over a set of gaps is small if that set has small relative size.
The constant is independent of the seed cutoff and of the gap cutoff. -/
theorem sparse_gap_loss : ∃ C : ℝ, 0<C ∧ ∀ (z H : ℕ) (I : Finset ℕ), I⊆range H →
    (∑ i∈I,(∏ q∈exceptional z (i+1),(1-1/(q:ℝ))⁻¹)^2) ≤
      C*(I.card+sqrt ((I.card:ℝ)*H)) := by
  classical
  obtain ⟨A,ap,major⟩ := OrbitIsolation.product_loss_bound
  let M := ∑ q∈range 5,w q
  let B := ∑' q : ℕ,v q
  have wn (q) : 0≤w q := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have mp : 0≤M := sum_nonneg fun q _ => wn q
  have bp : 0≤B := tsum_nonneg fun q => Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨1+A*M+A*B,by positivity,?_⟩
  intro z H I sub
  let D (i) := z.primesLE.filter (fun q => q∣i+1)
  have each (i : ℕ) : (∏ q∈exceptional z (i+1),(1-1/(q:ℝ))⁻¹)^2 ≤
      1+A*M+A*(∑ q∈D i,w q) := by
    let E := exceptional z (i+1)
    have incl : E ⊆ range 5 ∪ D i := by
      intro q h
      obtain ⟨mem,low|dv⟩ := mem_filter.mp h
      · exact mem_union_left _ (mem_range.mpr (by omega))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem,dv⟩)
    have sumBound : (∑ q∈E,w q) ≤ M+∑ q∈D i,w q :=
      (sum_le_sum_of_subset_of_nonneg incl (fun q _ _ => wn q)).trans
        (by
          dsimp only [M]
          rw [←Finset.sum_union_inter]
          exact le_add_of_nonneg_right (sum_nonneg fun q _ => wn q))
    have pr (q) (mem : q∈E) := Nat.prime_of_mem_primesLE (mem_filter.mp mem).1
    have prod := major E pr
    change (∏ q∈E,((1-1/(q:ℝ))⁻¹)^2) ≤ 1+A*(∑ q∈E,w q) at prod
    rw [prod_pow] at prod
    exact prod.trans (by linarith only [mul_le_mul_of_nonneg_left sumBound ap.le])
  have sums := sum_le_sum (s:=I) (fun i _ => each i)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] at sums
  have div := sparse_divisors z.primesLE I H sub (fun q => Nat.prime_of_mem_primesLE)
  let T := sqrt ((I.card:ℝ)*H)
  change (∑ i∈I,∑ q∈D i,w q) ≤ T*B at div
  change _ ≤ (1+A*M+A*B)*(I.card+T)
  have tp : 0≤T := sqrt_nonneg _
  nlinarith only [sums,mul_le_mul_of_nonneg_left div ap.le,
    mul_nonneg (mul_nonneg ap.le bp) (Nat.cast_nonneg (α:=ℝ) I.card),
    mul_nonneg (show 0≤1+A*M by positivity) tp]

#print axioms sparse_gap_loss
end CunninghamChain.PopularGaps
