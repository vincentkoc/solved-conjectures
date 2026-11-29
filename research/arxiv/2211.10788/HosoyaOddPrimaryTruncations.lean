import HosoyaOddPrimaryFirstLoss
import HosoyaPrimaryTowerDensity

/-! Finite and infinite truncations of a single odd primary divisor test. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Polynomial Finset Filter Topology DicksonModels DicksonDivisors PrimaryObstructions Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

def trunc (l r p : ℕ) := ∃ e, 0<e ∧ e≤r ∧ fails (l^e) p

private theorem descend {l p i j : ℕ} (le : i≤j) (x : ZMod p) :
    ∃ y : ZMod p, D (l^i) y=D (l^j) x := by
  obtain ⟨t,ht⟩ := pow_dvd_pow l le
  exact ⟨D t x,(compose (l^i) t x).symm.trans (by rw [←ht])⟩

private theorem fresh_disjoint {l p r : ℕ} (h : firstLoss l r p) : ¬trunc l r p := by
  rintro ⟨e,_,le,_,absent⟩
  obtain ⟨y,hy⟩ := h.2
  obtain ⟨x,hx⟩ := descend le (l:=l) y
  exact absent ⟨x,hx ▸ hy⟩

private theorem trunc_next {l p r : ℕ} [Fact p.Prime] (hp : 11<p) :
    trunc l (r+1) p ↔ trunc l r p ∨ firstLoss l r p := by
  constructor
  · rintro ⟨e,he,le,bad⟩
    by_cases old : trunc l r p
    · exact Or.inl old
    right
    have eq : e=r+1 := by by_contra! no; exact old ⟨e,he,by omega,bad⟩
    subst e
    refine ⟨bad,?_⟩
    cases r with
    | zero =>
      have hn : (11:ZMod p)≠0 := by
        exact_mod_cast (ZMod.natCast_eq_zero_iff 11 p).not.mpr (fun d => (Nat.le_of_dvd (by decide) d).not_gt hp)
      exact ⟨27/11,by simp [D,dickson_one]; field_simp⟩
    | succ r =>
      by_contra absent
      obtain ⟨x,hx⟩ := bad.1
      obtain ⟨y,hy⟩ := descend (Nat.le_succ (r+1)) (l:=l) x
      exact old ⟨r+1,Nat.succ_pos _,le_rfl,⟨y,hy.trans hx⟩,absent⟩
  · rintro (⟨e,he,le,bad⟩|h)
    · exact ⟨e,he,by omega,bad⟩
    · exact ⟨r+1,Nat.succ_pos _,le_rfl,h.1⟩

def fullMass (l : ℕ) : ℝ := l/((l:ℝ)^3-1)
def truncMass (l r : ℕ) : ℝ := fullMass l*(1-(1/(l:ℝ)^3)^r)

private theorem mass_next {l : ℕ} [Fact l.Prime] (r : ℕ) :
    truncMass l (r+1)=truncMass l r+(1/(l:ℝ)^2)*(1/(l:ℝ)^3)^r := by
  have gt : (1:ℝ)<l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have nz : (l:ℝ)≠0 := by linarith
  have den : (l:ℝ)^3-1≠0 := sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ gt (by decide : 3≠0)))
  unfold truncMass fullMass
  rw [pow_succ (1/(l:ℝ)^3) r]
  generalize (1/(l:ℝ)^3)^r=t
  field_simp
  ring

theorem trunc_mean {l : ℕ} [Fact l.Prime] (odd : Odd l) (r : ℕ) (A : PrimeAverage) :
    Tendsto (fun X => A.avg X (fun p => if trunc l r p then (1:ℝ) else 0)) atTop
      (𝓝 (truncMass l r)) := by
  induction r with
  | zero =>
    have z : (fun p => if trunc l 0 p then (1:ℝ) else 0)=0 := by ext p; simp [trunc]
    rw [show truncMass l 0=0 by simp [truncMass]]
    simp only [z,map_zero]
    exact tendsto_const_nhds
  | succ r ih =>
    let old := fun p => if trunc l r p then (1:ℝ) else 0
    let fresh := fun p => if firstLoss l r p then (1:ℝ) else 0
    have lim : Tendsto (fun X => A.avg X (old+fresh)) atTop (𝓝 (truncMass l (r+1))) := by
      simp only [map_add,mass_next]
      exact ih.add (first_loss_mean odd r A)
    apply CollisionLaw.mean_of_change A (b:=old+fresh) 11 _ lim
    intro p hp pr
    let : Fact p.Prime := ⟨pr⟩
    change (if trunc l (r+1) p then (1:ℝ) else 0)=old p+fresh p
    rw [trunc_next hp]
    by_cases yes : firstLoss l r p
    · simp [old,fresh,yes,fresh_disjoint yes]
    · simp [old,fresh,yes]

theorem truncMass_tendsto {l : ℕ} (prime : Nat.Prime l) :
    Tendsto (truncMass l) atTop (𝓝 (fullMass l)) := by
  have gt : (1:ℝ)<l := by exact_mod_cast prime.one_lt
  have dec := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤1/(l:ℝ)^3 by positivity)
    (show 1/(l:ℝ)^3<1 by exact (div_lt_one (by positivity)).mpr (one_lt_pow₀ gt (by decide : 3≠0)))
  change Tendsto (fun r : ℕ => fullMass l*(1-(1/(l:ℝ)^3)^r)) atTop _
  simpa only [sub_zero,mul_one] using (tendsto_const_nhds (x:=fullMass l)).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub dec)

#print axioms trunc_mean
#print axioms truncMass_tendsto
end
end Arxiv.«2211.10788».OddHosoyaAction
