import HosoyaDilateRankBands

/-! The number of dilates is charged against the cutoff before truncation of the sieve. -/
namespace Arxiv.«2211.10788».RoughMultiples
open Finset NeighborRoughGaps

theorem local_charge {h H q : ℕ} (hh : 2≤h) (hp : 0<H) (width : 8*H≤radius h)
    (hq : q∈rankPrimes (radius (2*h)) (limit h H)) :
    4*H*(rankCandidates (sieveLevel h) (limit h H) (radius h) q).card ≤ q := by
  let B := radius h
  let T := radius (2*h)
  let Y := limit h H
  let z := sieveLevel h
  let N := Y/q+B+1
  let C := (rankCandidates z Y B q).card
  obtain ⟨quot,pad,Tp,BT,_⟩ := ranks_scale hp width
  obtain ⟨hz,zB,loglo⟩ := sieve_level_parameters hh
  obtain ⟨iq,qp⟩ := mem_filter.mp hq
  have Tq : T<q := (mem_Ioc.mp iq).1
  have upper := shifted_candidates_count (N:=N) hz qp ((zB.trans_le BT).trans Tq)
    (show ((sieveLevel h)^4)^4≤N from Nat.le_succ_of_le (Nat.le_add_left _ _))
  change (C:ℝ)*Real.log ((z:ℝ)+1)≤24*N at upper
  have qdiv := Nat.mul_le_mul_left H (Nat.div_le_div_left (a:=Y) Tq.le Tp)
  have Nbound : H*N≤(h+1)*q := by
    change H*(Y/q+B+1)≤_
    rw [Nat.add_assoc,Nat.mul_add,Nat.add_mul,Nat.one_mul]
    have tbound := Nat.mul_le_mul_left h Tq.le
    change H*(Y/T)≤h*T at quot
    change H*(B+1)≤T/4 at pad
    omega
  have Nu : (H:ℝ)*N≤((h:ℝ)+1)*q := by exact_mod_cast Nbound
  have L : 256*(h:ℝ)≤Real.log ((z:ℝ)+1) := loglo
  have Hp : 0≤(H:ℝ) := Nat.cast_nonneg H
  have Cp : 0≤(C:ℝ) := Nat.cast_nonneg C
  have hh' : (2:ℝ)≤h := by exact_mod_cast hh
  have hp' : 0<(h:ℝ) := by linarith
  have real_bound : (4:ℝ)*H*C≤q := by
    apply le_of_mul_le_mul_right (a:=(h:ℝ)) _ hp'
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left L Cp) Hp,
      mul_le_mul_of_nonneg_left upper Hp,Nu,
      mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg (α:=ℝ) q)]
  exact_mod_cast real_bound

theorem total_charge {h H : ℕ} (hh : 2≤h) (hp : 0<H) (width : 8*H≤radius h) :
    (∑ q∈rankPrimes (radius (2*h)) (limit h H),
      rankMass (sieveLevel h) (limit h H) (radius h) q)*(H:ℝ)*h ≤ 50*radius (2*h) := by
  let B := radius h
  let T := radius (2*h)
  let Y := limit h H
  let z := sieveLevel h
  let n := 16385*h
  let L := Real.log ((z:ℝ)+1)
  let S := ∑ q∈rankPrimes T Y,rankMass z Y B q
  obtain ⟨quot,pad,Tp,BT,cap⟩ := ranks_scale hp width
  obtain ⟨hz,zB,loglo⟩ := sieve_level_parameters hh
  have sub : rankPrimes T Y ⊆ rankPrimes T (2^n*T) := by
    intro q hq
    obtain ⟨iq,qp⟩ := mem_filter.mp hq
    have ⟨l,u⟩ := mem_Ioc.mp iq
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,u.trans cap⟩,qp⟩
  have non (q : ℕ) : 0≤rankMass z Y B q := by unfold rankMass;positivity
  have Sp : 0≤S := sum_nonneg fun q _ => non q
  have bound := mass_from (Y:=Y) hz zB.le (show ((sieveLevel h)^4)^4≤B from le_rfl) BT n
  have m := mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (f:=rankMass z Y B) sub (fun q _ _ => non q)) (sq_nonneg L)
  have tail : (0:ℝ)≤(Y/(2^n*T):ℕ) := by positivity
  change S*L^2≤_ at m
  have b : S*L^2 ≤ 576*((Y/T:ℕ):ℝ)+288*(n:ℝ)*((B:ℝ)+1) := by
    change _ + 576*((Y/(2^n*T):ℕ):ℝ) ≤ _ at bound
    linarith only [m,bound,tail]
  have qreal : (H:ℝ)*((Y/T:ℕ):ℝ)≤(h:ℝ)*T := by exact_mod_cast quot
  have preal : (4:ℝ)*((H:ℝ)*(B+1))≤T := by
    have v := (Nat.le_div_iff_mul_le (by decide : 0<4)).mp pad
    exact_mod_cast (by simpa only [Nat.mul_comm 4] using v : 4*(H*(B+1))≤T)
  have hp' : 0<(h:ℝ) := by exact_mod_cast (by omega : 0<h)
  have Hp := Nat.cast_nonneg (α:=ℝ) H
  have sq := pow_le_pow_left₀ (by positivity : 0≤256*(h:ℝ)) loglo 2
  have low := mul_le_mul_of_nonneg_left sq Sp
  change S*(256*(h:ℝ))^2≤S*L^2 at low
  have u := mul_le_mul_of_nonneg_right (low.trans b) Hp
  dsimp [n] at u
  push_cast at u
  change S*H*h≤50*T
  apply le_of_mul_le_mul_right (a:=(h:ℝ)) _ hp'
  nlinarith only [u,qreal,mul_le_mul_of_nonneg_right preal (Nat.cast_nonneg (α:=ℝ) h),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) (Nat.cast_nonneg (α:=ℝ) T)]

#print axioms local_charge
#print axioms total_charge
end Arxiv.«2211.10788».RoughMultiples
