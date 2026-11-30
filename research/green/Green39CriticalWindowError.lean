import Green39SparseWindowError
import Green39ProgressionDirectionVariance

/-! # Polynomial error bounds on square-root samples -/

open Real Finset Green39SparseWindowError Green39DirectionVacancyMoments
open Green39ProgressionDirectionVariance Green39ExceptionalWindowPairs

namespace Green39CriticalWindowError

private theorem scales {J k : ℝ} (j1 : 1≤J) (small : J^8≤k) :
    1≤k ∧ J^4≤k ∧ J^4*J≤k := by
  have J0 : 0≤J := by linarith
  have p1 : 1≤J^8 := one_le_pow₀ j1
  have p4 : J^4≤J^8 := pow_le_pow_right₀ j1 (by norm_num : 4≤8)
  have p5 : J^5≤J^8 := pow_le_pow_right₀ j1 (by norm_num : 5≤8)
  exact ⟨p1.trans small,p4.trans small,(show J^4*J=J^5 by ring) ▸ p5.trans small⟩

private theorem scalar {n k m H L J s r : ℝ} (j2 : 2≤J) (size : J^8≤k)
    (np : k^2≤n) (mp : 0 ≤ m) (budget : m≤J*k) (hh : H≤J^4) (lp : 0≤L) (l2 : L≤2)
    (low : k/2≤n*s) (sp : 0 ≤ s) (high : s*k≤2) (rp : 0≤r) (rj : r≤J) :
    L*r^2*((1+2*L*m)/n+2*L/(n*s)+2*L*(H*s)) ≤ 42/J^2 := by
  have j1 : 1≤J := by linarith only [j2]
  have jp : 0<J := by linarith only [j2]
  obtain ⟨k1,j4,j5⟩ := scales j1 size
  have kp : 0<k := by linarith only [k1]
  have npos : 0<n := (sq_pos_of_pos kp).trans_le np
  have ns : 0<n*s := (half_pos kp).trans_le low
  have j4p : 0<J^4 := by positivity
  have a : (1+2*L*m)/n≤5/J^4 := by
    apply (div_le_div_iff₀ npos j4p).mpr
    have oneSmall : J^4≤k^2 := j4.trans (by nlinarith only [mul_le_mul_of_nonneg_left k1 kp.le])
    have prod : m*J^4≤k^2 := by
      calc
        _ ≤ J*k*J^4 := mul_le_mul_of_nonneg_right budget j4p.le
        _ = (J^4*J)*k := by ring
        _ ≤ k^2 := by simpa [pow_two] using mul_le_mul_of_nonneg_right j5 kp.le
    nlinarith only [oneSmall,prod,np,mul_le_mul_of_nonneg_right l2 (mul_nonneg mp j4p.le)]
  have b : 2*L/(n*s)≤8/J^4 := by
    apply (div_le_div_iff₀ ns j4p).mpr
    nlinarith only [mul_le_mul_of_nonneg_right l2 j4p.le,j4,low]
  have c : 2*L*(H*s)≤8/J^4 := by
    apply (le_div_iff₀ j4p).mpr
    have hj : H*s*J^4 ≤ s*k := by
      calc
        _ ≤ J^4*s*J^4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh sp) j4p.le
        _ = s*J^8 := by ring
        _ ≤ s*k := mul_le_mul_of_nonneg_left size sp
    have hl := mul_le_mul_of_nonneg_left (hj.trans high) lp
    nlinarith only [hl,l2]
  have sum := add_le_add (add_le_add a b) c
  have r2 : r^2≤J^2 := pow_le_pow_left₀ rp rj 2
  have v := mul_le_mul_of_nonneg_left sum (mul_nonneg lp (sq_nonneg r))
  calc
    _ ≤ L*r^2*(5/J^4+8/J^4+8/J^4) := v
    _ ≤ 2*J^2*(5/J^4+8/J^4+8/J^4) := by
      gcongr
    _ = _ := by field_simp;ring

theorem cost_bound {n k m H L J : ℕ} (j2 : 2≤J) (size : J^8≤k) (np : k^2≤n) (budget : m≤J*k)
    (hh : H≤J^4) (l2 : L≤2) {s t : ℝ} (norm : s+t=1) (sp : 0<s) (tp : 0 ≤ t)
    (low : (k:ℝ)/2≤n*s) (high : s*k≤2) (rj : n*(s*t^m)≤J) :
    cost n m H L s t ≤ 42/(J:ℝ)^2 := by
  have jp : (2:ℝ)≤J := by exact_mod_cast j2
  have small : (J:ℝ)^8≤k := by exact_mod_cast size
  have hp : (H:ℝ)≤(J:ℝ)^4 := by exact_mod_cast hh
  have kp : 0<k := (show 0<J^8 by positivity).trans_le size
  have npos : 0<n := (Nat.pow_pos kp).trans_le np
  have J4 : (4:ℝ)≤(J:ℝ)^4 := by nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) jp 4]
  have zero : 0<(J:ℝ)^4 := by linarith only [J4]
  have damp : H*s≤(1/2:ℝ) := by
    apply le_of_mul_le_mul_right _ zero
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp sp.le) zero.le
    have g := mul_le_mul_of_nonneg_left small sp.le
    nlinarith only [h,g,high,J4]
  exact (coarse n m H L norm sp tp npos damp).trans
    (scalar jp small (by exact_mod_cast np) (Nat.cast_nonneg m) (by exact_mod_cast budget) hp
      (Nat.cast_nonneg L) (by exact_mod_cast l2) low sp.le high (by positivity) rj)

private theorem exceptional_bound {p k m J : ℕ} [Fact p.Prime] (j2 : 2≤J) (size : J^8≤k)
    (np : k^2≤p) (budget : m≤J*k) :
    (exceptionalBudget m (J^4):ℝ)/(directions p).card ≤ 38/(J:ℝ)^2 := by
  let D := (directions p).card
  let C := exceptionalBudget m (J^4)
  have d : D=p-1 := by simp [D,directions,ZMod.card]
  have hp := (Fact.out : p.Prime).two_le
  have dn : 0<D := by omega
  have pp : p≤2*D := by omega
  have j1 : (1:ℝ)≤J := by exact_mod_cast (show 1≤J by omega)
  have sm : (J:ℝ)^8≤k := by exact_mod_cast size
  obtain ⟨k1,j4,_⟩ := scales j1 sm
  have kp : 0<(k:ℝ) := by linarith only [k1]
  have jp : 0<(J:ℝ) := by linarith only [j1]
  have jr : 0<(J:ℝ)^2 := by positivity
  have den : 0<(D:ℝ) := by exact_mod_cast dn
  have jk : 1≤(J:ℝ)*k := one_le_mul_of_one_le_of_one_le j1 k1
  have mr : (m:ℝ)≤J*k := by exact_mod_cast budget
  have wings : (2*(m:ℝ)+1)^2 ≤ (3*(J:ℝ)*k)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [mr,jk]) _
  have tail := Nat.div_mul_le_self (2*(2*m+1)^2) (J^4)
  have full : C*J^4≤J^4+2*(2*m+1)^2 := by dsimp [C,exceptionalBudget];rw [Nat.add_mul,one_mul];omega
  have full' : (C:ℝ)*(J:ℝ)^4≤(J:ℝ)^4+2*(2*(m:ℝ)+1)^2 := by exact_mod_cast full
  have fourth : (J:ℝ)^4≤(J:ℝ)^2*(k:ℝ)^2 := by
    have jj : (J:ℝ)^2≤k := (pow_le_pow_right₀ j1 (by norm_num : 2≤4)).trans j4
    have ks : (J:ℝ)^2≤(k:ℝ)^2 := jj.trans (by nlinarith only [mul_le_mul_of_nonneg_left k1 kp.le])
    nlinarith only [mul_le_mul_of_nonneg_left ks jr.le]
  have comb : (C:ℝ)*(J:ℝ)^2≤19*(k:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ jr
    nlinarith only [full',fourth,wings]
  have modbound : (k:ℝ)^2≤2*(D:ℝ) := by exact_mod_cast np.trans pp
  exact (div_le_div_iff₀ den jr).mpr (by linarith only [comb,modbound])

theorem variance_bound {p k m J : ℕ} [Fact p.Prime] (j2 : 2≤J) (size : J^8≤k)
    (np : k^2≤p) (room : m<p) (budget : m≤J*k) {s t : ℝ}
    (norm : s+t=1) (sp : 0<s) (tp : 0 ≤ t) (low : (k:ℝ)/2≤p*s) (high : s*k≤2)
    (rj : p*(s*t^m)≤J) :
    Green39WeightedSubsetAverage.avg s t univ (fun A : Finset (ZMod p) =>
      (fraction m A-law p m s t)^2) ≤ 164/(J:ℝ)^2 := by
  have jpos : 0<J^4 := by positivity
  have v := Green39ProgressionDirectionVariance.bound room jpos norm sp.le tp
  have a := cost_bound j2 size np budget (Nat.zero_le _) (by decide : 1≤2) norm sp tp low high rj
  have b := cost_bound j2 size np budget (le_rfl : J^4≤J^4) (by decide : 2≤2) norm sp tp low high rj
  have c := exceptional_bound j2 size np budget
  have g : law p m s t≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have w := mul_le_mul_of_nonneg_right g (cost_nonneg p m 0 1 norm sp.le tp)
  apply v.trans
  simp only [one_mul] at w
  rw [mul_assoc (2:ℝ)]
  refine (add_le_add (add_le_add b c) (mul_le_mul_of_nonneg_left (w.trans a) (by norm_num : 0≤(2:ℝ)))).trans_eq ?_
  ring

#print axioms variance_bound
#print axioms cost_bound

end Green39CriticalWindowError
