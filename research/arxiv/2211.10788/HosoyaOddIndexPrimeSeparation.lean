import HosoyaPrimePowerIndices

/-! At a split prime where eleven is a nonsquare, an odd orbit value determines the root power. -/
namespace Arxiv.«2211.10788».PrimeIndexSeparation
open IndexDivisors

private theorem same_odd_power {K : Type*} [Field K] {a b : K}
    (ha : a^2=a+1) (hb : b^2=b+1) (sum : a+b=1) (ab : a*b= -1)
    (ns : ¬IsSquare (11:K)) {n m : ℕ} (hn : Odd n) (hm : Odd m)
    (hit : (lucasFibonacciSum n:K)=lucasFibonacciSum m) : a^n=a^m := by
  let c := 3+a
  let d := 3+b
  let x := a^n
  let y := a^m
  have eq : c*x-d*b^n=c*y-d*b^m := by
    rw [←(fibonacci_root_pair_binet ha hb sum n).2,hit,(fibonacci_root_pair_binet ha hb sum m).2]
  have xn : x*b^n= -1 := by dsimp [x];rw [←mul_pow,ab,hn.neg_one_pow]
  have ym : y*b^m= -1 := by dsimp [y];rw [←mul_pow,ab,hm.neg_one_pow]
  have cd : c*d=11 := by dsimp [c,d];linear_combination 3*sum+ab
  have factor : (x-y)*(c*x*y-d)=0 := by
    linear_combination x*y*eq+d*y*xn-d*x*ym
  rcases mul_eq_zero.mp factor with ok|alt
  · exact sub_eq_zero.mp ok
  · have step := sub_eq_zero.mp alt
    obtain ⟨g,hg⟩ := hn.add_odd hm
    have xy : x*y=a^g*a^g := by dsimp [x,y];rw [←pow_add,hg,pow_add]
    apply (ns ⟨c*a^g,?_⟩).elim
    calc
      (11:K) = c*(c*(x*y)) := by rw [←cd,←step];ring
      _ = _ := by rw [xy];ring

private theorem split_roots {p : ℕ} [Fact p.Prime] (large : 11<p) (split : IsSquare (5:ZMod p)) :
    ∃ a b : ZMod p, a^2=a+1 ∧ b^2=b+1 ∧ a+b=1 ∧ a*b= -1 ∧ a≠0 ∧ b≠0 ∧ a-b≠0 := by
  obtain ⟨w,hw⟩ := split
  let a := (1+w)/2
  let b := (1-w)/2
  have two : (2:ZMod p)≠0 := by
    intro hz
    have h := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) h
  have h5 : (5:ZMod p)≠0 := by
    intro hz
    have h := (ZMod.natCast_eq_zero_iff 5 p).mp hz
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) h
  have ha : a^2=a+1 := by dsimp [a];field_simp;linear_combination -hw
  have hb : b^2=b+1 := by dsimp [b];field_simp;linear_combination -hw
  have sum : a+b=1 := by dsimp [a,b];field_simp;ring
  have ab : a*b= -1 := by dsimp [a,b];field_simp;linear_combination hw
  have ane : a≠0 := by rintro h;rw [h,zero_mul] at ab;simp at ab
  have bne : b≠0 := by rintro h;rw [h,mul_zero] at ab;simp at ab
  have diff : a-b≠0 := by
    intro h
    have prod : (2:ZMod p)*w=0 := by
      dsimp [a,b] at h
      field_simp at h
      linear_combination h
    have ww : w=0 := (mul_eq_zero.mp prod).resolve_left two
    exact h5 (by simpa [ww] using hw)
  exact ⟨a,b,ha,hb,sum,ab,ane,bne,diff⟩

theorem split_rank {p : ℕ} [Fact p.Prime] (large : 11<p) (split : IsSquare (5:ZMod p)) :
    fibonacciStepRank p 1 ∣ p-1 := by
  obtain ⟨a,b,ha,hb,sum,_,ane,bne,diff⟩ := split_roots large split
  apply (fibonacciStepRank_dvd_iff p 1 (p-1)).mpr
  simp only [one_mul]
  apply (ZMod.natCast_eq_zero_iff ..).mp
  apply (mul_eq_zero.mp ?_).resolve_left diff
  rw [(fibonacci_root_pair_binet ha hb sum _).1,ZMod.pow_card_sub_one_eq_one ane,
    ZMod.pow_card_sub_one_eq_one bne,sub_self]

theorem split_odd_gap {p n k : ℕ} [Fact p.Prime] (large : 11<p)
    (split : IsSquare (5:ZMod p)) (ns : ¬IsSquare (11:ZMod p))
    (hn : Odd n) (he : Even k) (hit : lucasFibonacciSum (n+k) ≡ lucasFibonacciSum n [MOD p]) :
    p∣Nat.fib k := by
  obtain ⟨a,b,ha,hb,sum,ab,ane,bne,diff⟩ := split_roots large split
  have hit' := (ZMod.natCast_eq_natCast_iff ..).mpr hit
  have ap := same_odd_power ha hb sum ab ns (hn.add_even he) hn hit'
  have bp := same_odd_power hb ha (by rw [add_comm,sum]) (by rw [mul_comm,ab]) ns (hn.add_even he) hn hit'
  rw [pow_add] at ap bp
  have ax : a^k=1 := mul_left_cancel₀ (pow_ne_zero _ ane) (by simpa using ap)
  have bx : b^k=1 := mul_left_cancel₀ (pow_ne_zero _ bne) (by simpa using bp)
  apply (ZMod.natCast_eq_zero_iff ..).mp
  apply (mul_eq_zero.mp ?_).resolve_left diff
  rw [(fibonacci_root_pair_binet ha hb sum k).1,ax,bx,sub_self]

#print axioms split_rank
#print axioms split_odd_gap
end Arxiv.«2211.10788».PrimeIndexSeparation
