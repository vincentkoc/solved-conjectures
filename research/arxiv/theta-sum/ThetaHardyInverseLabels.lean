import ThetaHardyInverseHeight
import ThetaExtremeHardyLabels

/-! A large original even row is the image of a primitive pair in a square-root hyperbola. -/
noncomputable section
open Finset Real Filter
namespace Arxiv.«2501.03234».ThetaHardyInverseLabels
open ThetaDiagonal (U rep)
open ThetaHardyInverseHeight ThetaSmallHardySlope ThetaExtremeHardyLabels ThetaSignedRowRemainder

private lemma reduce {p u v : ℕ} [Fact p.Prime] (a : U p) (hu : 0<u) (hv : 0<v) (hvp : v<p)
    (hr : represents a u v) : ∃ i j : ℕ, 0 < i ∧ i ≤ u ∧ 0 < j ∧ j ≤ v ∧ i.Coprime j ∧ represents a i j := by
  obtain ⟨g,i,j,hg,hc,h₁,h₂⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left v hu)
  have hi : 0 < i := by
    by_contra! hz
    rw [show i=0 by omega,zero_mul] at h₁
    omega
  have hj : 0 < j := by
    by_contra! hz
    rw [show j=0 by omega,zero_mul] at h₂
    omega
  have hgu : g<p := (h₂ ▸ Nat.le_mul_of_pos_left g hj).trans_lt hvp
  have hgz : (g : ZMod p)≠0 := by
    intro hh
    have he := congrArg ZMod.val hh
    rw [ZMod.val_natCast_of_lt hgu,ZMod.val_zero] at he
    omega
  refine ⟨i,j,hi,h₁ ▸ Nat.le_mul_of_pos_right i hg,hj,h₂ ▸ Nat.le_mul_of_pos_right j hg,hc,?_⟩
  unfold represents at hr ⊢
  rw [h₁,h₂,Nat.cast_mul,Nat.cast_mul,← mul_assoc,← neg_mul] at hr
  exact hr.imp (fun h => mul_right_cancel₀ hgz h) (fun h => mul_right_cancel₀ hgz h)


lemma index_of_represents {p h u v : ℕ} [Fact p.Prime] (hp : p%2=1) (hh : h∈evenRows p)
    (hu : 0<u) (hv₀ : 0<v) (huP : u<p) (hvP : v<p)
    (hr : represents (unit p (p-h)) u v) : rowIndex p (u,v)=h := by
  obtain ⟨hI,he⟩ := mem_filter.mp hh
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hI
  let a := unit p (p-h)
  have hsmall : p-h<p := by omega
  have hv : rep a=p-h := by
    change ((unit p (p-h) : ZMod p)).val=_
    rw [unit_coe (by omega) hsmall,ZMod.val_natCast_of_lt hsmall]
  have ha : rep a%2=1 := by
    have h₀ := Nat.even_iff.mp he
    omega
  unfold rowIndex
  dsimp only
  rcases equal_slope a hu hv₀ huP hvP hr with h | h
  · rw [← h,liftOdd,if_pos ha,hv]
    omega
  · have h' : slope p u v = -a := by rw [h,neg_neg]
    have hn : rep (-a)%2≠1 := by rw [rep_neg,hv];have := Nat.even_iff.mp he;omega
    rw [h',liftOdd,if_neg hn,neg_neg,hv]
    omega

private lemma raw {p h m : ℕ} [Fact p.Prime] (hh : h∈evenRows p) {q : ℚ}
    (dm : q.den≤ m) (mp : m≤p) (two : 1< m/q.den) :
    0<(error h p q).natAbs ∧ q.den<p ∧ represents (unit p (p-h)) (error h p q).natAbs q.den := by
  obtain ⟨hI,_⟩ := mem_filter.mp hh
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hI
  have bp : q.den<p := by
    refine lt_of_le_of_ne (dm.trans mp) ?_
    rintro rfl
    have eq : m=q.den := by omega
    simp [eq,Nat.div_self q.den_pos] at two
  have zn {n : ℕ} (hn : 0<n) (np : n<p) : (n:ZMod p)≠0 := by
    intro e
    have eq := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt np,ZMod.val_zero] at eq
    omega
  let z := error h p q
  have modp : (z:ZMod p)=(h:ZMod p)*q.den := by simp [z,error]
  have nz : z≠0 := by
    intro hz
    rw [hz,Int.cast_zero] at modp
    exact mul_ne_zero (zn h₁ h₂) (zn q.den_pos bp) modp.symm
  refine ⟨Int.natAbs_pos.mpr nz,bp,?_⟩
  have neg : (unit p (p-h):ZMod p)*q.den=-(z:ZMod p) := by
    rw [unit_coe (by omega) (by omega),Nat.cast_sub h₂.le,modp]
    simp
  rcases le_or_gt 0 z with hz|hz
  · right
    have e : (z.natAbs:ℤ)=z := by rw [Int.natCast_natAbs,abs_of_nonneg hz]
    have eq := congrArg (fun i : ℤ => (i:ZMod p)) e
    exact neg.trans (congrArg Neg.neg (by simpa using eq.symm))
  · left
    have e : (z.natAbs:ℤ)= -z := by rw [Int.natCast_natAbs,abs_of_neg hz]
    have eq := congrArg (fun i : ℤ => (i:ZMod p)) e
    exact neg.trans (by simpa using eq.symm)

theorem original {t : ℝ} (ht : 0<t) : ∀ᶠ p : ℕ in atTop,∀ [Fact p.Prime],p%2=1 →
    ∀ h∈evenRows p,t*√(p:ℝ)< |(S' h p:ℝ)| → ∃ u v : ℕ,0<u ∧ 0<v ∧ u.Coprime v ∧
      (u*v:ℕ)<(48/t)*√(p:ℝ) ∧ rowIndex p (u,v)=h := by
  have lim : Tendsto (fun p : ℕ => √(p:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ThetaHardyInverseHeight.original ht,lim.eventually_gt_atTop (48/t)] with p cert big inst hp h hh hi
  have low : 24<t*√(p:ℝ) := by linarith only [(div_lt_iff₀ ht).mp big]
  obtain ⟨m,_,mp,q,aq,many⟩ := cert h hi
  have large : (1:ℝ)<(m/q.den:ℕ) := by linarith only [low,many]
  obtain ⟨zu,bp,rep₀⟩ := raw hh aq.1 mp (by exact_mod_cast large)
  obtain ⟨u,v,hu,uz,hv,vb,hc,hr⟩ := reduce _ zu q.den_pos bp rep₀
  have bound := product (Fact.out : p.Prime).pos aq ht many
  have uv : ((u*v:ℕ):ℝ)<(48/t)*√(p:ℝ) := by
    rw [Nat.cast_mul]
    exact (mul_le_mul (by exact_mod_cast uz) (by exact_mod_cast vb) (by positivity) (by positivity)).trans_lt bound
  have small : (48/t)*√(p:ℝ)<p := (mul_lt_mul_of_pos_right big (sqrt_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos))).trans_eq (mul_self_sqrt (Nat.cast_nonneg _))
  have uvp : u*v<p := by exact_mod_cast uv.trans small
  exact ⟨u,v,hu,hv,hc,uv,index_of_represents hp hh hu hv ((Nat.le_mul_of_pos_right u hv).trans_lt uvp) (vb.trans_lt bp) hr⟩

end Arxiv.«2501.03234».ThetaHardyInverseLabels
#print axioms Arxiv.«2501.03234».ThetaHardyInverseLabels.original
