import HosoyaOddPrimaryTruncations

/-! Survival of all the tests through a fixed depth at one auxiliary prime. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Polynomial Finset Filter Topology DicksonModels DicksonDivisors PrimaryObstructions Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

def levelAt (l : ℕ) {r : ℕ} (i : Fin r) := l^(i.val+1)
theorem level_dvd (l : ℕ) {r : ℕ} (i : Fin r) : levelAt l i ∣ l^r := pow_dvd_pow _ i.isLt

def survives {r : ℕ} (v : Fin r × Bool → ℕ) : ℝ :=
  if ∃ i : Fin r, 0<v (i,false) ∧ v (i,true)=0 then 0 else 1

private theorem prime_loss_iff {l p r : ℕ} [Fact l.Prime] [Fact p.Prime] (hp : 11<p) :
    trunc l r p ↔ ∃ i : Fin r, 0<primeRoots (model ℤ (levelAt l i) false) p ∧
      primeRoots (model ℤ (levelAt l i) true) p=0 := by
  have eq (i : Fin r) : fails (levelAt l i) p ↔ 0<primeRoots (model ℤ (levelAt l i) false) p ∧
      primeRoots (model ℤ (levelAt l i) true) p=0 := by
    have pos : 0<levelAt l i := pow_pos (Fact.out : l.Prime).pos _
    rw [model_roots pos (by omega),show primeRoots (model ℤ (levelAt l i) true) p=0 ↔ ¬0<primeRoots (model ℤ (levelAt l i) true) p by omega,
      model_roots pos (by omega)]
    simp [fails]
  constructor
  · rintro ⟨e,he,le,bad⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    exact ⟨⟨j,by omega⟩,(eq _).mp bad⟩
  · rintro ⟨i,hi⟩
    exact ⟨i.val+1,Nat.succ_pos _,i.isLt,(eq i).mpr hi⟩

theorem survives_prime {l p : ℕ} [Fact l.Prime] [Fact p.Prime] (hp : 11<p) (r : ℕ) :
    survives (fun i : Fin r × Bool => primeRoots (model ℤ (levelAt l i.1) i.2) p)=
      if trunc l r p then 0 else 1 := by
  unfold survives
  rw [prime_loss_iff hp]
  split_ifs <;> simp_all

instance level_ne_zero (l : ℕ) [NeZero l] {r : ℕ} (i : Fin r) : NeZero (levelAt l i) :=
  ⟨pow_ne_zero _ (NeZero.ne l)⟩

def motionSurvival (l : ℕ) [NeZero l] (r : ℕ) (M : Motion (l^r)) :=
  survives (fun i : Fin r × Bool => (M.reduce (level_dvd l i.1)).fixedCount i.2)

theorem motion_survival_mean (A : PrimeAverage) {l : ℕ} [Fact l.Prime] (odd : Odd l) (r : ℕ) :
    uniform (Motion (l^r)) (motionSurvival l r)=1-truncMass l r := by
  have law := divisor_root_mean A (n:=l^r) odd.pow (levelAt l (r:=r)) (level_dvd l) survives
  let keep := fun p => if trunc l r p then (0:ℝ) else 1
  let bad := fun p => if trunc l r p then (1:ℝ) else 0
  have one : keep=1-bad := by funext p; by_cases h : trunc l r p <;> simp [keep,bad,h]
  have eq : Tendsto (fun X => A.avg X keep) atTop (𝓝 (uniform (Motion (l^r)) (motionSurvival l r))) := by
    apply CollisionLaw.mean_of_change A (b:=fun p => survives (fun i : Fin r × Bool => primeRoots (model ℤ (levelAt l i.1) i.2) p)) 11 _ law
    intro p hp pr
    let : Fact p.Prime := ⟨pr⟩
    exact (survives_prime hp r).symm
  apply tendsto_nhds_unique eq
  simp only [one,map_sub]
  exact (constant_mean A).sub (trunc_mean odd r A)

#print axioms motion_survival_mean
end
end Arxiv.«2211.10788».OddHosoyaAction
