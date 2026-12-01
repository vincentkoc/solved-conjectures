import Erdos33ModularCoercivity

/-! A uniform lower bound on the convolution rows controls the discrepancy
of every residue class from the mean. -/

open Finset Real Erdos33SquareRootWeights Erdos33OddDifferenceFibres Erdos33ModularCoercivity

namespace Erdos33ResidueDiscrepancy

def score {q : ℕ} [NeZero q] (f : ZMod q → ℝ) (i : ZMod q) := ∑ a,(row i a:ℝ)*f a

theorem row_mass {q : ℕ} [NeZero q] (odd : Odd q) (i : ZMod q) :
    (∑ a,(row i a:ℝ))=(q:ℝ)^2 := by
  have h := weighted_row odd (fun _ => (1:ℝ)) i
  simpa [ZMod.card,sq] using h

theorem score_mass {q : ℕ} [NeZero q] (odd : Odd q) (f : ZMod q → ℝ) :
    ∑ i,score f i=(q:ℝ)^2*∑ i,f i := by
  simp only [score,weighted_row odd]
  calc
    _ = ∑ x : ZMod q,∑ y : ZMod q,∑ i : ZMod q,f (i+x*y) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
    _ = ∑ _x : ZMod q,∑ _y : ZMod q,∑ i,f i := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      exact Equiv.sum_comp (Equiv.addRight (x*y)) f
    _ = _ := by simp [ZMod.card,sq,mul_assoc]

theorem discrepancy {q : ℕ} [NeZero q] (odd : Odd q) (f : ZMod q → ℝ) (B : ℝ)
    (bound : ∀ i,B ≤ score f i) (a : ZMod q) :
    |f a-(∑ i,f i)/q| ≤ (q:ℝ)*(∑ i,f i)-B := by
  let M := ∑ i,f i
  let b := fun i => f i-M/q
  let S := sqrt (∑ i,(b i)^2)
  let D := (q:ℝ)*M-B
  have qp : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have sb : ∑ i,b i=0 := by
    simp only [b,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    change M-q*(M/q)=0
    field_simp
    ring
  have center (i : ZMod q) : score b i=score f i-q*M := by
    simp only [score,b,mul_sub,sum_sub_distrib,←sum_mul,row_mass odd]
    field_simp
  have mass : (∑ i, (score f i-B))=q*D := by
    rw [sum_sub_distrib,score_mass odd]
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    dsimp [D,M];ring
  have dn : 0 ≤ D := by
    have pos := sum_nonneg (s:=univ) (fun i _ => sub_nonneg.mpr (bound i))
    rw [mass] at pos
    exact nonneg_of_mul_nonneg_right pos qp
  have Sn : 0 ≤ S := sqrt_nonneg _
  have Ssq : S^2=∑ i,(b i)^2 := sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))
  have each (i : ZMod q) : |b i| ≤ S := by
    have le : (b i)^2 ≤ ∑ j,(b j)^2 := single_le_sum (fun j _ => sq_nonneg (b j)) (mem_univ i)
    nlinarith only [Ssq,le,sq_abs (b i),Sn]
  have energy : (q:ℝ)*S^2 ≤ S*(q*D) := by
    calc
      (q:ℝ)*S^2 ≤ ∑ i,b i*score b i := by rw [Ssq];exact coercive odd b
      _ = ∑ i,b i*(score f i-B) := by
        simp only [center,mul_sub,sum_sub_distrib,←sum_mul,sb,zero_mul]
      _ ≤ ∑ i,S*(score f i-B) := sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (each i)) (sub_nonneg.mpr (bound i)))
      _ = S*(q*D) := by rw [←mul_sum,mass]
  apply (each a).trans
  by_cases sz : S=0
  · simpa only [sz] using dn
  · have sp : 0<S := lt_of_le_of_ne Sn (Ne.symm sz)
    apply le_of_mul_le_mul_left (a:=(q:ℝ)*S) _ (mul_pos qp sp)
    nlinarith only [energy]

end Erdos33ResidueDiscrepancy
