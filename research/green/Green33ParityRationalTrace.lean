import Green33OddTraceParity

/-! Odd numerators and bounded even denominators from a real signed trace. -/
namespace Green33TraceParity
open Finset
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- A real square scale lies within inverse-scale error of an odd numerator
over an even denominator bounded by the frequency count. -/
theorem parity_readout [Nonempty I] (f:I≃I) (x:I→ℝ) (s B:ℝ) (nn:0 ≤ B)
    {d:ℕ} (size:Fintype.card I=4*d+2) (t:ℤ) (trace:(∑ i,x i)=2*t)
    (big:B+2 ≤ s) (law:∀ i,|x i^2+x (f i)-s^2| ≤ B) :
    ∃ u z:ℤ,Even u ∧ Odd z ∧ |u| ≤ (Fintype.card I:ℤ) ∧
      |(z:ℝ)-s*u| ≤ Fintype.card I*(((B+2)/2)/s) := by
  classical
  obtain ⟨σ,unit,rate⟩:=Green33CoreSpectrum.sign_expansion_bounded f x s B nn big law
  let e (i:I):ℤ:=if σ i=1 then 1 else -1
  have rep (i:I):σ i=(e i:ℝ) := by rcases unit i with h|h <;> simp [e,h]
  have es (i:I):e i=1 ∨ e i= -1 := by simp only [e];split <;> simp
  let a (i:I):ℝ:=x i-σ i*s+σ i*σ (f i)/2
  have total:|∑ i,a i| ≤ Fintype.card I*(((B+2)/2)/s) := calc
    _ ≤ ∑ i,|a i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _:I,(((B+2)/2)/s) := sum_le_sum (fun i _=>rate i)
    _ = _ := by simp
  have eq:2*(∑ i,a i)=4*t-2*s*(∑ i,(e i:ℝ))+∑ i,(e i:ℝ)*e (f i) := by
    simp only [a,rep,sum_add_distrib,sum_sub_distrib,←sum_mul,←sum_div,trace]
    ring
  obtain ⟨n,m,ls,cor⟩:=sign_arithmetic f e es size
  have lc:(∑ i,(e i:ℝ))=2*n:=by exact_mod_cast ls
  have cc:(∑ i,(e i:ℝ)*e (f i))=4*m+2:=by exact_mod_cast cor
  have mag:|(∑ i,e i)| ≤ (Fintype.card I:ℤ) := by
    apply (abs_sum_le_sum_abs ..).trans
    exact (sum_le_sum (g:=fun _:I=>(1:ℤ)) (fun i _=>by rcases es i with eq|eq <;> simp [eq])).trans_eq (by simp)
  refine ⟨2*n,2*(t+m)+1,⟨n,by ring⟩,⟨t+m,rfl⟩,ls ▸ mag,?_⟩
  push_cast
  rw [lc,cc] at eq
  rw [show 2*((t:ℝ)+m)+1-s*(2*n)=∑ i,a i by linarith only [eq]]
  exact total

#print axioms parity_readout
end Green33TraceParity
