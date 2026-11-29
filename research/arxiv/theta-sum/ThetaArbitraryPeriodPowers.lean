import ThetaTotientTail

/-! Charge every omitted conductor to one first missing power in an arbitrary period. -/
namespace Arxiv.«2501.03234».ThetaArbitraryPeriodPowers
open Finset
noncomputable section

def first (m p : ℕ) := p^(m.factorization p+1)
def weight (n : ℕ) : ℝ := 1/((n:ℝ)*n.totient)

theorem witness {q m : ℕ} (hq : 0<q) (hm : 0<m) (h : ¬q∣m) :
    ∃ p∈q.primeFactors,first m p∣q := by
  by_contra! hh
  apply h
  rw [←Nat.factorization_prime_le_iff_dvd hq.ne' hm.ne']
  intro p hp
  by_contra! he
  have hd : first m p∣q := (hp.pow_dvd_iff_le_factorization hq.ne').mpr he
  exact hh p (Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p (by omega : m.factorization p+1≠0)).trans hd,hq.ne'⟩) hd

theorem missing {p m : ℕ} (hp : p.Prime) (hm : 0<m) : ¬first m p∣m := by
  intro hd
  have h := (hp.pow_dvd_iff_le_factorization hm.ne').mp hd
  omega

private theorem multiples {d : ℕ} (hd : 0<d) (s : Finset ℕ) (hs : ∀ n∈s,0<n ∧ d∣n) :
    ∑ n∈s,weight n≤6*weight d := by
  let f := fun n : ℕ => n/d
  have hf (n : ℕ) (hn : n∈s) : 0<f n := Nat.div_pos (Nat.le_of_dvd (hs n hn).1 (hs n hn).2) hd
  have he (n : ℕ) (hn : n∈s) : d*f n=n := Nat.mul_div_cancel' (hs n hn).2
  have hi : Set.InjOn f s := by intro i hi j hj h;rw [←he i hi,←he j hj,h]
  have hcost (n : ℕ) (hn : n∈s) : weight n≤weight d*weight (f n) := by
    have ht := Nat.totient_super_multiplicative d (f n)
    rw [he n hn] at ht
    have hφ : (d.totient:ℝ)*(f n).totient≤n.totient := by exact_mod_cast ht
    have en : 0<n := (hs n hn).1
    have efn := hf n hn
    have e1 := Nat.totient_pos.mpr hd
    have e2 := Nat.totient_pos.mpr efn
    unfold weight;rw [one_div_mul_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have hmul : (d:ℝ)*(f n:ℝ)=n := by exact_mod_cast he n hn
    calc _ = (n:ℝ)*(d.totient*(f n).totient) := by rw [←hmul];ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hφ (by positivity)
  have H := ThetaTotientTail.bound 1 (by decide) (s.image f) (by
    intro n hn;obtain ⟨x,hx,rfl⟩ := mem_image.mp hn;exact hf x hx)
  rw [Nat.cast_one] at H
  change ∑ n∈s.image f,weight n≤6/(1:ℝ) at H
  rw [sum_image hi,div_one] at H
  apply (sum_le_sum hcost).trans
  rw [←mul_sum,mul_comm (6:ℝ)]
  exact mul_le_mul_of_nonneg_left H (by unfold weight;positivity)

private theorem prime_cost {p : ℕ} (hp : p.Prime) (m : ℕ) :
    weight (first m p)≤2/((first m p:ℝ)^2) := by
  have hd : 0<first m p := pow_pos hp.pos _
  have hφ := Nat.totient_pos.mpr hd
  have hh : first m p≤2*(first m p).totient := by
    unfold first;rw [Nat.totient_prime_pow_succ hp,pow_succ]
    have h : p≤2*(p-1) := by have := hp.two_le;omega
    nlinarith only [Nat.mul_le_mul_left (p^m.factorization p) h]
  unfold weight;rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hr : (first m p:ℝ)≤2*(first m p).totient := by exact_mod_cast hh
  nlinarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (first m p) (α:=ℝ))]

theorem finite {m : ℕ} (hm : 0<m) (s : Finset ℕ) (hs : ∀ n∈s,0<n ∧ ¬n∣m) :
    ∑ n∈s,weight n≤12*∑ p∈s.biUnion Nat.primeFactors,1/(first m p:ℝ)^2 := by
  classical
  let P := s.biUnion Nat.primeFactors
  let v := fun p n => if first m p∣n then weight n else 0
  have hrow (n : ℕ) (hn : n∈s) : weight n≤∑ p∈P,v p n := by
    obtain ⟨p,hp,hd⟩ := witness (hs n hn).1 hm (hs n hn).2
    have h := single_le_sum (f:=fun p => v p n) (fun p _ => by dsimp [v,weight];split_ifs <;> positivity)
      (mem_biUnion.mpr ⟨n,hn,hp⟩ : p∈P)
    simpa only [v,if_pos hd] using h
  apply (sum_le_sum hrow).trans
  rw [sum_comm,mul_sum]
  apply sum_le_sum;intro p hp
  obtain ⟨n,_,hp'⟩ := mem_biUnion.mp hp
  have pr := Nat.prime_of_mem_primeFactors hp'
  have h := multiples (d:=first m p) (pow_pos pr.pos _) (s.filter (fun n => first m p∣n))
    (fun n hn => ⟨(hs n (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩)
  dsimp only [v];rw [←sum_filter]
  apply h.trans
  exact (mul_le_mul_of_nonneg_left (prime_cost pr m) (by norm_num : (0:ℝ)≤6)).trans_eq (by ring)

#print axioms witness
#print axioms finite
end
end Arxiv.«2501.03234».ThetaArbitraryPeriodPowers
