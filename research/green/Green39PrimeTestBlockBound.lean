import Green39PrimeBernoulliDefect
import Green39BernoulliBlockMoments
import Green39BlockVacancyMoment

/-! # Every small test block sees a vacancy in the prime Bernoulli covering model -/

open Finset Green39WeightedSubsetAverage Green39IndependentHitting Green39BernoulliBlockMoments
open Green39PrimeBernoulliDefect
open scoped Classical Pointwise

namespace Green39PrimeTestBlockBound

private theorem damping {s q : ℝ} (sp : 0<s) (qp : 0<q) (sq : s+q=1) (n : ℕ) :
    s*(n:ℝ)*q^n≤1-q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := mul_le_mul_of_nonneg_right ih qp.le
    have b := mul_le_mul_of_nonneg_left (pow_le_one₀ qp.le (by linarith only [sq,sp]) (n:=n+1)) sp.le
    rw [pow_succ] at b
    rw [Nat.cast_succ,pow_succ]
    nlinarith only [a,b,sq]

theorem vacancy {p : ℕ} [NeZero p] (hp : p.Prime) (T B : Finset (ZMod p)) (fit : 2*T.card≤p)
    (small : B.card≤T.card) {s q : ℝ} (sp : 0<s) (qp : 0<q) (sq : s+q=1) :
    s*(B.card:ℝ)*q^T.card/3 ≤ avg s q univ (fun A => mark (0<score T B A)) := by
  let v := q^T.card
  have vp : 0≤v := pow_nonneg qp.le _
  have vo : v≤1 := pow_le_one₀ qp.le (by linarith only [sq,sp])
  have sm : s*(B.card:ℝ)*v≤1 := by
    have bs : (B.card:ℝ)≤T.card := by exact_mod_cast small
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bs sp.le) vp).trans
    exact (damping sp qp sq _).trans (sub_le_self _ vp)
  have amplitude : s*((B.card:ℝ)*v+(1-v)*(1+2*q/s))≤3 := by
    have cap := mul_le_mul_of_nonneg_right (sub_le_self 1 vp) (show 0≤1+2*q/s by positivity)
    have pos := mul_le_mul_of_nonneg_left cap sp.le
    have id : s*(1+2*q/s)=s+2*q := by field_simp
    nlinarith only [pos,sm,id,sq,sp.le]
  let H := score T B
  have nonneg (A : Finset (ZMod p)) : 0≤H A := sum_nonneg fun _ _ => nonneg_mark _
  have each (x : ZMod p) : s*∑ y∈B,q^(Green39TemplateLossProfile.defect T (-x+y))≤3 :=
    (mul_le_mul_of_nonneg_left (row hp T B fit x sp qp sq) sp.le).trans amplitude
  have all := sum_le_sum (s:=B) (fun x _ => each x)
  rw [←mul_sum,sum_const,nsmul_eq_mul] at all
  have m := mean T B sq
  have moment := second T B sq
  have two : (2*s/3)*avg s q univ (fun A => (H A)^2)≤2*avg s q univ H := by
    dsimp [H]
    rw [moment,m]
    nlinarith only [mul_le_mul_of_nonneg_left all (pow_nonneg qp.le T.card)]
  have h := Green39BlockVacancyMoment.lower univ H nonneg sp.le qp.le (by positivity : 0<2*s/3) two
  dsimp [H] at h
  rw [m] at h
  linarith only [h]

#print axioms vacancy

end Green39PrimeTestBlockBound
