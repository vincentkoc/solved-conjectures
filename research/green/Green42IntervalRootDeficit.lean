import Green42WindowCorrelationSums

/-! A finite interval root close to a constant has an autocorrelation close to the tent. -/

open Finset Green42WindowShiftDegrees Green42WindowCorrelationSums

namespace Green42IntervalRootDeficit

def energy (N : ℕ) (u : ℕ → ℝ) : ℝ := ∑ i ∈ range N,(u i)^2

theorem energy_nonneg (N : ℕ) (u : ℕ → ℝ) : 0 ≤ energy N u :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem lag_abs (N j : ℕ) (u : ℕ → ℝ) : |lag N j u u| ≤ energy N u := by
  have bound (v : ℕ → ℝ) (p : ℕ → Prop) [DecidablePred p] (h : ∀ i, 0 ≤ v i) :
      (∑ i ∈ range N, if p i then v i else 0) ≤ ∑ i ∈ range N, v i := by
    apply sum_le_sum
    intro i _
    split_ifs <;> simp [h]
  have L := bound (fun i => (u i)^2) (fun i => i+j<N) (fun _ => sq_nonneg _)
  have R := bound (fun i => (u i)^2) (fun i => j ≤ i) (fun _ => sq_nonneg _)
  rw [left_part] at L
  rw [right_part] at R
  have sq (a b : ℝ) : 2*|a*b| ≤ a^2+b^2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|a|-|b|),sq_abs a,sq_abs b]
  have h := sum_le_sum (s:=range (N-j)) (fun i _ => sq (u i) (u (i+j)))
  rw [← mul_sum,sum_add_distrib] at h
  unfold lag energy
  have ha := abs_sum_le_sum_abs (fun i => u i*u (i+j)) (range (N-j))
  linarith

theorem shift_bound (N j : ℕ) (m : ℝ) (u : ℕ → ℝ) (hu : ∑ i ∈ range N,u i=0) :
    |lag N j (fun i => m+u i) (fun i => m+u i) - ((N-j:ℕ):ℝ)*m^2| ≤
      Real.sqrt ((N:ℝ)*m^2*energy N u)/2 + energy N u := by
  let b := ∑ i ∈ range N,degree N j i*u i
  have h : 4*b^2 ≤ (N:ℝ)*energy N u := cross_bound N j u hu
  have h' := mul_le_mul_of_nonneg_right h (sq_nonneg m)
  have en := energy_nonneg N u
  have base : 0 ≤ (N:ℝ)*m^2*energy N u := by positivity
  have lin : |m*b| ≤ Real.sqrt ((N:ℝ)*m^2*energy N u)/2 := by
    have w : (2*|m*b|)^2 ≤ (N:ℝ)*m^2*energy N u := by nlinarith [sq_abs (m*b)]
    have v := (Real.le_sqrt (by positivity : 0≤2*|m*b|) base).2 w
    linarith
  rw [expand]
  change |((N-j:ℕ):ℝ)*m^2+m*b+lag N j u u-((N-j:ℕ):ℝ)*m^2| ≤ _
  rw [show ((N-j:ℕ):ℝ)*m^2+m*b+lag N j u u-((N-j:ℕ):ℝ)*m^2=m*b+lag N j u u by ring]
  exact (abs_add_le ..).trans (add_le_add lin (lag_abs ..))

theorem uniform_stability (N j : ℕ) (hN : 0<N) (m : ℝ) (u : ℕ → ℝ)
    (hu : ∑ i ∈ range N,u i=0) (unit : (N:ℝ)*m^2+energy N u=1) :
    |lag N j (fun i => m+u i) (fun i => m+u i) - ((N-j:ℕ):ℝ)/N| ≤
      Real.sqrt ((1-energy N u)*energy N u)/2 + 2*energy N u := by
  have Np : (0:ℝ)<N := by exact_mod_cast hN
  let t : ℝ := ((N-j:ℕ):ℝ)/N
  have t0 : 0≤t := by dsimp [t]; positivity
  have t1 : t≤1 := by
    apply (div_le_one Np).2
    exact_mod_cast Nat.sub_le N j
  have m1 : (N:ℝ)*m^2=1-energy N u := by linarith
  have teq : ((N-j:ℕ):ℝ)*m^2 = t*(1-energy N u) := by rw [← m1]; dsimp [t]; field_simp
  have h := shift_bound N j m u hu
  rw [m1,teq] at h
  have e0 := energy_nonneg N u
  have e1 : t*energy N u ≤ energy N u := by nlinarith
  have ht : t*(1-energy N u)-t= -(t*energy N u) := by ring
  let a := lag N j (fun i => m+u i) (fun i => m+u i)
  change |a-t| ≤ _
  calc |a-t| = |(a-t*(1-energy N u))+(t*(1-energy N u)-t)| := by congr 1; ring
       _ ≤ |a-t*(1-energy N u)|+|t*(1-energy N u)-t| := abs_add_le ..
       _ ≤ _ := by rw [ht,abs_neg,abs_of_nonneg (mul_nonneg t0 e0)]; dsimp [a]; linarith

end Green42IntervalRootDeficit
