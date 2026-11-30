import Erdos478TrimmedMomentFrontier

/-! Finite moment laws attaining the clipped-moment frontier after arbitrary
fractional deletion. Sharpness refers to the moment problem. -/
namespace Erdos478.TrimmedGaps
open Finset
noncomputable section

theorem fractional_erasure_bound {I : Type*} [Fintype I] (w e : I → ℝ) (x : I → ℕ)
    (we : ∀ i,0≤e i ∧ e i≤w i) (one : ∑ i,w i*(x i:ℝ)=1) (two : ∑ i,w i*(x i:ℝ)^2=2)
    {s : ℕ} (hs : 0<s) :
    frontier s (∑ i,e i)≤∑ i,(w i-e i)*(x i:ℝ) := by
  let c : ℝ := (2*(s:ℝ))⁻¹
  have bound (i : I) :
      w i*(x i:ℝ)-c*(w i*(x i:ℝ)^2-w i*(x i:ℝ))-cap s*e i≤(w i-e i)*(x i:ℝ) := by
    have we' := we i
    have h := mul_le_mul_of_nonneg_left (lattice_minorant hs (x i)) (we'.1.trans we'.2)
    have h₁ := mul_le_mul_of_nonneg_left (min_le_right (x i:ℝ) (cap s)) we'.1
    have h₂ := mul_le_mul_of_nonneg_left (min_le_left (x i:ℝ) (cap s)) (sub_nonneg.mpr we'.2)
    dsimp only [clipped] at h
    rw [div_eq_inv_mul] at h
    dsimp only [c]
    nlinarith only [h,h₁,h₂]
  have total := sum_le_sum (s:=(univ : Finset I)) (fun i _ => bound i)
  simp only [sum_sub_distrib,←mul_sum,one,two] at total
  norm_num only [show (2:ℝ)-1=1 by norm_num,mul_one] at total
  simpa only [frontier,floorMean,c,one_div] using total

theorem extremal_law {s : ℕ} (hs : 2≤s) {ρ : ℝ}
    (lo : 1≤(s:ℝ)*(s+1)*ρ) (hi : (s:ℝ)*(s-1)*ρ≤1) :
    ∃ (w e : Fin 4 → ℝ) (x : Fin 4 → ℕ),
      (∀ i,0≤e i ∧ e i≤w i) ∧ ∑ i,w i=1 ∧ ∑ i,w i*(x i:ℝ)=1 ∧
      ∑ i,w i*(x i:ℝ)^2=2 ∧ ∑ i,e i=ρ ∧ ∑ i,(w i-e i)*(x i:ℝ)=frontier s ρ := by
  let a := ((s:ℝ)*(s+1)*ρ-1)/(2*s)
  let b := (1-(s:ℝ)*(s-1)*ρ)/(2*s)
  let z := ((s:ℝ)-1)*a+s*b
  let u := 1-(s:ℝ)*a-(s+1)*b
  have sp : 0<(s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have sl : 2≤(s:ℝ) := by exact_mod_cast hs
  have ap : 0≤a := div_nonneg (sub_nonneg.mpr lo) (by positivity)
  have bp : 0≤b := div_nonneg (sub_nonneg.mpr hi) (by positivity)
  have zp : 0≤z := add_nonneg (mul_nonneg (by linarith) ap) (mul_nonneg sp.le bp)
  have second : (s:ℝ)*(s-1)*a+(s+1)*s*b=1 := by dsimp only [a,b];field_simp;ring
  have up : 0≤u := by
    dsimp only [u]
    nlinarith only [second,mul_nonneg (mul_nonneg sp.le (sub_nonneg.mpr sl)) ap,
      mul_nonneg (mul_nonneg (by linarith : 0≤(s:ℝ)+1) (by linarith : 0≤(s:ℝ)-1)) bp]
  refine ⟨![z,u,a,b],![0,0,a,b],![0,1,s,s+1],?_,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [zp,up,ap,bp]
  · simp [Fin.sum_univ_succ,z,u];ring
  · simp [Fin.sum_univ_succ,u];ring
  · simp [Fin.sum_univ_succ,u];nlinarith only [second]
  · simp [Fin.sum_univ_succ,a,b];field_simp;ring
  · simp [Fin.sum_univ_succ,u,a,b,frontier,floorMean,cap];field_simp;ring

theorem optimal_cutoff {ρ : ℝ} (pρ : 0<ρ) (half : ρ≤1/2) :
    ∃ s : ℕ,2≤s ∧ 1≤(s:ℝ)*(s+1)*ρ ∧ (s:ℝ)*(s-1)*ρ≤1 ∧
      ∀ t : ℕ,0<t → frontier t ρ≤frontier s ρ := by
  let P (n : ℕ) : Prop := 2≤n ∧ 1≤(n:ℝ)*(n+1)*ρ
  have ex : ∃ n,P n := by
    obtain ⟨N,big⟩ := exists_nat_ge (1/ρ)
    let n := max 2 N
    have hn : 2≤n := le_max_left ..
    have hN : (N:ℝ)≤n := by exact_mod_cast (le_max_right 2 N)
    have low := (div_le_iff₀ pρ).mp (big.trans hN)
    refine ⟨n,hn,?_⟩
    nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) pρ.le]
  classical
  let s := Nat.find ex
  have hit : P s := Nat.find_spec ex
  obtain ⟨two,lo⟩ := hit
  have hi : (s:ℝ)*(s-1)*ρ≤1 := by
    by_cases eq : s=2
    · rw [eq];norm_num;linarith
    · have miss := Nat.find_min ex (show s-1<s by omega)
      have hp : ¬1≤((s-1:ℕ):ℝ)*(((s-1:ℕ):ℝ)+1)*ρ := fun h => miss ⟨by omega,h⟩
      rw [Nat.cast_sub (by omega : 1≤s)] at hp
      norm_num at hp
      nlinarith
  obtain ⟨w,e,x,we,_,one,second,er,witness⟩ := extremal_law two lo hi
  refine ⟨s,two,lo,hi,fun t pos => ?_⟩
  have h := fractional_erasure_bound w e x we one second pos
  rwa [er,witness] at h

theorem half_deletion_zero :
    ∃ (w e : Fin 2 → ℝ) (x : Fin 2 → ℕ),
      (∀ i,0≤e i ∧ e i≤w i) ∧ ∑ i,w i=1 ∧ ∑ i,w i*(x i:ℝ)=1 ∧
      ∑ i,w i*(x i:ℝ)^2=2 ∧ ∑ i,e i=1/2 ∧ ∑ i,(w i-e i)*(x i:ℝ)=0 := by
  refine ⟨![1/2,1/2],![0,1/2],![0,2],?_,?_,?_,?_,?_,?_⟩
  · intro i;fin_cases i <;> norm_num
  all_goals norm_num [Fin.sum_univ_succ]

#print axioms fractional_erasure_bound
#print axioms extremal_law
#print axioms half_deletion_zero
end
end Erdos478.TrimmedGaps
