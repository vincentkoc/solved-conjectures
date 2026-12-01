import Green42IntervalRootDeficit

/-! The finite tent estimate for arbitrary sums of interval autocorrelations. -/

open Finset Green42IntervalRootDeficit Green42WindowCorrelationSums

namespace Green42WindowRootMixtures

def total (N : ℕ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ range N,x i

noncomputable def mass (N : ℕ) (x : ℕ → ℝ) : ℝ := (total N x)^2/N

theorem mass_nonneg (N : ℕ) (x : ℕ → ℝ) : 0 ≤ mass N x := by unfold mass; positivity

theorem centred (N : ℕ) (hN : 0<N) (x : ℕ → ℝ) :
    ∃ (m : ℝ) (u : ℕ → ℝ), (∀ i, m+u i=x i) ∧ (∑ i ∈ range N,u i)=0 ∧
      (N:ℝ)*m^2=mass N x ∧ energy N u=energy N x-mass N x := by
  let m := total N x/N
  have hp : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have t : (N:ℝ)*m=total N x := by dsimp [m]; field_simp
  have g : (N:ℝ)*m^2=mass N x := by dsimp [m,mass]; field_simp
  refine ⟨m,fun i => x i-m,by simp,?_,g,?_⟩
  · rw [sum_sub_distrib]
    simpa [total] using sub_eq_zero.mpr t.symm
  · unfold energy
    calc (∑ i ∈ range N,(x i-m)^2) = ∑ i ∈ range N, (x i^2-2*m*x i+m^2) := by
          apply sum_congr rfl
          intro i _
          ring
      _ = _ := by
          simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
          change _-2*m*total N x+_ = _-mass N x
          rw [← g,← t]
          ring

theorem single (N j : ℕ) (hN : 0<N) (x : ℕ → ℝ) :
    0 ≤ energy N x-mass N x ∧
    |lag N j x x - ((N-j:ℕ):ℝ)/N*energy N x| ≤ Real.sqrt (mass N x*(energy N x-mass N x))/2+2*(energy N x-mass N x) := by
  obtain ⟨m,u,eq,hu,hm,he⟩ := centred N hN x
  have e0 := energy_nonneg N u
  refine ⟨by linarith,?_⟩
  let t : ℝ := ((N-j:ℕ):ℝ)/N
  have Np : (0:ℝ)<N := by exact_mod_cast hN
  have t0 : 0 ≤ t := by dsimp [t]; positivity
  have t1 : t ≤ 1 := (div_le_one Np).2 (by exact_mod_cast Nat.sub_le N j)
  have q : ((N-j:ℕ):ℝ)*m^2=t*mass N x := by rw [← hm]; dsimp [t]; field_simp
  have h := shift_bound N j m u hu
  rw [funext eq,hm,q,he] at h
  have de : 0 ≤ energy N x-mass N x := by linarith
  have le := mul_le_mul_of_nonneg_right t1 de
  change |lag N j x x - t*energy N x| ≤ _
  calc _ = |(lag N j x x-t*mass N x) + -(t*(energy N x-mass N x))| := by congr 1; ring
       _ ≤ _ := (abs_add_le ..).trans (by rw [abs_neg,abs_of_nonneg (mul_nonneg t0 de)]; linarith)

theorem mixture (N j : ℕ) (hN : 0<N) (I : Finset ℕ) (x : ℕ → ℕ → ℝ) :
    let E := ∑ p ∈ I, energy N (x p)
    let M := ∑ p ∈ I, mass N (x p)
    0 ≤ M ∧ M ≤ E ∧
      |(∑ p ∈ I, lag N j (x p) (x p))-((N-j:ℕ):ℝ)/N*E| ≤ Real.sqrt (M*(E-M))/2+2*(E-M) := by
  let d (p : ℕ) := energy N (x p)-mass N (x p)
  have hd (p) : 0 ≤ d p := (single N j hN (x p)).1
  have hm (p) := mass_nonneg N (x p)
  have sumd : (∑ p ∈ I, d p) = (∑ p ∈ I,energy N (x p))-(∑ p ∈ I,mass N (x p)) := sum_sub_distrib ..
  have D := sum_nonneg (s:=I) fun p _ => hd p
  rw [sumd] at D
  refine ⟨sum_nonneg (fun p _ => hm p),by linarith,?_⟩
  have cs := Real.sum_sqrt_mul_sqrt_le I hm hd
  rw [← Real.sqrt_mul (sum_nonneg fun p _ => hm p),sumd] at cs
  let t : ℝ := ((N-j:ℕ):ℝ)/N
  change |(∑ p ∈ I,lag N j (x p) (x p))-t*(∑ p ∈ I,energy N (x p))| ≤ _
  rw [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_sum (s:=I) fun p _ => (single N j hN (x p)).2
  change (∑ p ∈ I, |lag N j (x p) (x p)-t*energy N (x p)|) ≤ ∑ p ∈ I,(Real.sqrt (mass N (x p)*d p)/2+2*d p) at h
  simp only [Real.sqrt_mul (hm _),sum_add_distrib,← sum_div,← mul_sum,sumd] at h
  linarith

end Green42WindowRootMixtures
