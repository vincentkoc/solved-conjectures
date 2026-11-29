import Green33CoreSpectralSigns

/-! An integer trace obstruction to an approximate signed square recurrence. -/
namespace Green33TraceParity
open Finset
open scoped BigOperators
variable {I:Type*} [Fintype I] [DecidableEq I]

private theorem total_bit (f:I≃I) (b:I→ℤ) :
    (∑ i,b (f i))=∑ i,b i := Equiv.sum_comp f b

/-- In cardinality two modulo four the sum of signs is even and its
correlation along any permutation is two modulo four. -/
theorem sign_arithmetic (f:I≃I) (e:I→ℤ) (bits:∀ i,e i=1 ∨ e i= -1)
    {d:ℕ} (size:Fintype.card I=4*d+2) :
    ∃ n m:ℤ,(∑ i,e i)=2*n ∧ (∑ i,e i*e (f i))=4*m+2 := by
  classical
  let b (i:I):ℤ:=if e i=1 then 0 else 1
  have rep (i:I): e i=1-2*b i := by
    rcases bits i with h|h <;> simp [b,h]
  have s:(∑ i,e i)=(Fintype.card I:ℤ)-2*∑ i,b i := by
    simp only [rep,sum_sub_distrib,←mul_sum];simp
  have prod (i:I):e i*e (f i)=1-2*b i-2*b (f i)+4*(b i*b (f i)) := by
    rw [rep i,rep (f i)];ring
  have p:(∑ i,e i*e (f i))=(Fintype.card I:ℤ)-4*∑ i,b i+4*∑ i,b i*b (f i) := by
    simp only [prod,sum_add_distrib,sum_sub_distrib,←mul_sum,total_bit]
    simp;ring
  refine ⟨2*d+1-∑ i,b i,(d:ℤ)-∑ i,b i+∑ i,b i*b (f i),?_,?_⟩
  · rw [s,size];push_cast;ring
  · rw [p,size];push_cast;ring

/-- The cyclic correlation of signs along a permutation is the index
cardinality modulo four. Its distance from an even-square trace is at least two
when the number of indices is two modulo four. -/
theorem sign_distance (f:I≃I) (e:I→ℤ) (bits:∀ i,e i=1 ∨ e i= -1)
    {d:ℕ} (size:Fintype.card I=4*d+2) (t v:ℤ) :
    2≤|4*t-2*v*(∑ i,e i)+∑ i,e i*e (f i)| := by
  obtain ⟨n,m,sum,cor⟩:=sign_arithmetic f e bits size
  rw [sum,cor,show 4*t-2*v*(2*n)+(4*m+2)=4*(t-v*n+m)+2 by ring]
  rcases le_or_gt 0 (t-v*n+m) with pos|neg
  · rw [abs_of_nonneg (by omega)];omega
  · rw [abs_of_nonpos (by omega)];omega

/-- At an integer scale t, an even integral spectral trace cannot have a
small signed-square error if the number of frequencies equals two modulo four. -/
theorem integral_scale [Nonempty I] (f:I≃I) (x:I→ℝ) (v:ℕ) (B:ℝ) (nn:0≤B)
    {d:ℕ} (size:Fintype.card I=4*d+2) (t:ℤ) (trace:(∑ i,x i)=2*t)
    (law:∀ i,|x i^2+x (f i)-(v:ℝ)^2|≤B) :
    2*(v:ℝ)≤Fintype.card I*(B+2) := by
  by_cases big:B+2≤v
  · obtain ⟨σ,unit,rate⟩:=Green33CoreSpectrum.sign_expansion_bounded f x v B nn big law
    let e (i:I):ℤ:=if σ i=1 then 1 else -1
    have rep (i:I):σ i=(e i:ℝ) := by rcases unit i with h|h <;> simp [e,h]
    have es (i:I):e i=1 ∨ e i= -1 := by simp only [e];split <;> simp
    have low:=sign_distance f e es size t (v:ℤ)
    have lower:(2:ℝ)≤|4*t-2*v*(∑ i,(e i:ℝ))+∑ i,(e i:ℝ)*e (f i)| := by exact_mod_cast low
    let a (i:I):ℝ:=x i-σ i*v+σ i*σ (f i)/2
    have total:|∑ i,a i|≤Fintype.card I*(((B+2)/2)/v) := calc
      _ ≤ ∑ i,|a i| := abs_sum_le_sum_abs ..
      _ ≤ ∑ _:I,(((B+2)/2)/v) := sum_le_sum (fun i _=>rate i)
      _ = _ := by simp
    have eq:2*(∑ i,a i)=4*t-2*v*(∑ i,(e i:ℝ))+∑ i,(e i:ℝ)*e (f i) := by
      simp only [a,rep,sum_add_distrib,sum_sub_distrib,←sum_mul,←sum_div,trace]
      ring
    rw [←eq,abs_mul] at lower
    have one:1≤|∑ i,a i|:=by norm_num at lower;linarith
    have pos:0<(v:ℝ):=by linarith
    have bound:=mul_le_mul_of_nonneg_right (one.trans total) pos.le
    field_simp [pos.ne'] at bound
    linarith
  · have two:(2:ℝ)≤Fintype.card I:=by exact_mod_cast (show 2≤Fintype.card I by omega)
    have p:=mul_le_mul_of_nonneg_right two (by linarith : 0≤B+2)
    linarith

#print axioms sign_arithmetic
#print axioms sign_distance
#print axioms integral_scale
end Green33TraceParity
