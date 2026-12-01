import HosoyaCompleteTargetFibres
import HosoyaSquareSumContent

/-! Odd differences of the two local coindices forbid every two-square
index when the target order still contains the auxiliary prime. -/
namespace Arxiv.«2211.10788».NormOrderGaps
open AlmostPrimeSupport JointCoindexLaw HosoyaCoindexFibres SquareSumIndices DicksonDivisors
noncomputable section

def Gap (q h k p : ℕ) [Fact p.Prime] : Prop :=
  q^(k+1)∣groupSize p ∧ ((groupSize p)/(fibonacciStepRank p 1)).factorization q=h ∧
    (targetIndex p).factorization q=k

theorem index_order_at_gap {p q h k n : ℕ} [Fact p.Prime] (big : 11<p) (qp : q.Prime)
    (gap : Gap q h k p) (hit : p∣lucasFibonacciSum n) : n.factorization q=k-h := by
  let M := groupSize p
  let T := targetOrder p
  let Z := fibonacciStepRank p 1
  let g := n.gcd Z
  have mp : 0 < M := group_positive big
  have zp : 0<Z := index_rank_pos p
  have tp : 0<T := traceOrder_pos _
  have np : n≠0 := by
    rintro rfl
    have eq : lucasFibonacciSum 0=1 := rfl
    exact (Fact.out : p.Prime).not_dvd_one (eq ▸ hit)
  have dz : Z∣M := (order_divisors big).2
  have dt : T∣M := (order_divisors big).1
  have tz : T∣Z := (upper_occurs_iff_order_dvd (by omega : p≠5) (by omega : p≠11)).mp ⟨n,hit⟩
  have quot : Z/T=g := order_quotient_at_hit (by omega : p≠5) (by omega : p≠11) hit
  obtain ⟨power,src,tgt⟩ := gap
  change (M/Z).factorization q=h at src
  change (M/T).factorization q=k at tgt
  have mv := (Nat.Prime.pow_dvd_iff_le_factorization qp mp.ne').mp power
  have zle := (Nat.factorization_le_iff_dvd zp.ne' mp.ne').mpr dz q
  have tle := (Nat.factorization_le_iff_dvd tp.ne' mp.ne').mpr dt q
  rw [Nat.factorization_div dz,Finsupp.tsub_apply] at src
  rw [Nat.factorization_div dt,Finsupp.tsub_apply] at tgt
  have tzle := (Nat.factorization_le_iff_dvd tp.ne' zp.ne').mpr tz q
  have vals := congrArg (fun x : ℕ => x.factorization q) quot
  change (Z/T).factorization q=(n.gcd Z).factorization q at vals
  rw [Nat.factorization_div tz,Nat.factorization_gcd np zp.ne',Finsupp.tsub_apply,Finsupp.inf_apply] at vals
  change k+1≤M.factorization q at mv
  change Z.factorization q - T.factorization q = min (n.factorization q) (Z.factorization q) at vals
  omega

theorem excludes_norm {p q h k : ℕ} [Fact p.Prime] (big : 11<p) (qp : q.Prime)
    (bad : q%4=3) (odd : Odd (k-h)) (gap : Gap q h k p) (x y : ℕ) :
    ¬p∣lucasFibonacciSum (x^2+y^2) := by
  intro hit
  have val := index_order_at_gap big qp gap hit
  have ev := (parity_criterion _).mp ⟨x,y,rfl⟩ q qp bad
  obtain ⟨a,ha⟩ := odd
  obtain ⟨b,hb⟩ := ev
  omega

#print axioms index_order_at_gap
#print axioms excludes_norm
end
end Arxiv.«2211.10788».NormOrderGaps
