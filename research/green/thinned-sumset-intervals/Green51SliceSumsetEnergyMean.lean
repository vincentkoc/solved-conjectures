import Green51SubsampleEnergyFloor
import Green51FifthMatchingMoment

/-! # Mean energy of a uniform fixed-size binary sample -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers Green51BalancedOmissions Green51HereditaryEditRadius
open Green51UniformSliceSpectrum Green51SlicePoissonHistogram Green51RootedSumsetInfluence
namespace Green51ThinnedSumsetInterval
open scoped Classical Pointwise

theorem row_second_bound {n s : ℕ} (room : s≤2^n) (large : 4≤ s) {d : Cube n} (nz : d≠0) :
    let m := (s:ℝ)^2/(2*(2:ℝ)^n)
    finite_mean (fun A : ↥(slice n s) => (weight A.val d:ℝ)^2) ≤ 4*(m+m^2) := by
  let K (A : ↥(slice n s)) := weight A.val d/2
  let m := (s:ℝ)^2/(2*(2:ℝ)^n)
  let f (j : ℕ) (A : ↥(slice n s)) : ℝ := (K A).choose j
  have sz : Fintype.card (Cube n)=2^n := by simp [Cube,Fintype.card_pi]
  have e (j : ℕ) (h : j≤2) : finite_mean (f j)=row_moment n s j := by
    simpa only [f,K,weight,row_moment,sz] using direction_moment (s:=s) nz (by rwa [sz]) j (by omega)
  have v (A : ↥(slice n s)) : (weight A.val d:ℝ)^2=4*(f 1 A+2*f 2 A) := by
    obtain ⟨_,c,p,_⟩ := Green51TypicalGraphDoubles.additive_chart nz
    have twice := representatives_twice c d p A.val
    have b : weight A.val d=2*K A := by dsimp [weight,K];omega
    have form (j : ℕ) : j^2=j.choose 1+2*j.choose 2 := by
      induction j with
      | zero => decide
      | succ j ih => simp only [Nat.choose_succ_succ,Nat.choose_zero_right,Nat.choose_one_right] at ih ⊢;nlinarith
    have form' : (K A:ℝ)^2=f 1 A+2*f 2 A := by dsimp only [f];exact_mod_cast form (K A)
    rw [b,Nat.cast_mul,Nat.cast_ofNat,mul_pow,form'];norm_num
  have exact' : finite_mean (fun A : ↥(slice n s) => (weight A.val d:ℝ)^2) =4*(row_moment n s 1+2*row_moment n s 2) := by
    rw [←e 1 (by decide),←e 2 (by decide)]
    unfold finite_mean
    simp_rw [v]
    simp only [sum_add_distrib,←mul_sum];ring
  have bound (j : ℕ) (h : j≤2) : row_moment n s j≤ m^j/(j.factorial:ℝ) := by
    have a := poisson_moment_bound (r:=j) room (by omega) (by positivity)
    simpa only [row_moment,m,Nat.cast_pow,Nat.cast_ofNat] using a
  have one := bound 1 (by decide)
  have two := bound 2 (by decide)
  norm_num at one two
  rw [exact']
  change 4*_≤4*(m+m^2)
  linarith

theorem energy_mean {n s : ℕ} (room : s≤2^n) (large : 4≤ s) :
    finite_mean (fun A : ↥(slice n s) => (ordered_energy A.val:ℝ)) ≤
      3*(s:ℝ)^2+(s:ℝ)^4/(2:ℝ)^n := by
  classical
  let Z := (univ : Finset (Cube n)).erase 0
  have disc (A : ↥(slice n s)) : (ordered_energy A.val:ℝ)=(s:ℝ)^2+∑ z∈Z,(weight A.val z:ℝ)^2 := by
    unfold ordered_energy
    push_cast
    rw [←sum_erase_add _ _ (mem_univ (0:Cube n))]
    have w : weight A.val 0=s := by simpa [weight,representatives] using (mem_powersetCard.mp A.property).2
    rw [w,add_comm]
  have card : 0<Fintype.card ↥(slice n s) := by rw [Fintype.card_coe];simp [Green51UniformSliceSpectrum.slice,Cube,Fintype.card_pi,Nat.choose_pos room]
  have exchange : finite_mean (fun A : ↥(slice n s) => (ordered_energy A.val:ℝ))=(s:ℝ)^2+
      ∑ z∈Z,finite_mean (fun A : ↥(slice n s) => (weight A.val z:ℝ)^2) := by
    unfold finite_mean
    simp_rw [disc]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm,add_div,sum_div]
    have nz : ((slice n s).card:ℝ)≠0 := by exact_mod_cast (show (slice n s).card≠0 by simpa using card.ne')
    simp [nz, mul_comm]
  rw [exchange]
  let N := (2:ℝ)^n
  let m := (s:ℝ)^2/(2*N)
  have count : (Z.card:ℝ)≤N := by
    have c := card_le_univ Z
    simpa [N,Cube,Fintype.card_pi] using (show (Z.card:ℝ)≤Fintype.card (Cube n) by exact_mod_cast c)
  have h := sum_le_sum (s:=Z) (fun z hz => row_second_bound room large (mem_erase.mp hz).1)
  simp only [sum_const,nsmul_eq_mul] at h
  have b := mul_le_mul_of_nonneg_right count (show 0≤4*(m+m^2) by dsimp [m,N];positivity)
  have np : N≠0 := by dsimp [N];positivity
  calc _ ≤ (s:ℝ)^2+Z.card*(4*(m+m^2)) := add_le_add_right h _
       _ ≤ (s:ℝ)^2+N*(4*(m+m^2)) := add_le_add_right b _
       _ = _ := by change _=3*(s:ℝ)^2+(s:ℝ)^4/N;dsimp [m];field_simp;ring

end Green51ThinnedSumsetInterval

#print axioms Green51ThinnedSumsetInterval.row_second_bound
#print axioms Green51ThinnedSumsetInterval.energy_mean
