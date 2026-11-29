import HosoyaOddDivisorRootLaw
import HosoyaOddPrimePowerCounts
import HosoyaFiniteTowerDensity

/-! Ordinary finite-level first losses in every odd primary Hosoya tower. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Polynomial Finset Filter Topology DicksonModels DicksonDivisors PrimaryObstructions Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

/-- The target loses its last root on passing from l^e to l^(e+1), while the source still has a root. -/
def firstLoss (l e p : ℕ) : Prop :=
  fails (l^(e+1)) p ∧ ∃ y : ZMod p, 11*D (l^e) y=27

private def depth (l e : ℕ) (prev : Bool) := if prev then l^e else l^(e+1)
private def testWeight (xs : Bool × Bool → ℕ) : ℝ :=
  if 0<xs (false,false) ∧ xs (false,true)=0 ∧ 0<xs (true,true) then 1 else 0

private theorem prime_test {l p : ℕ} [Fact l.Prime] [Fact p.Prime] (hp : 11<p) (e : ℕ) :
    (if firstLoss l e p then (1:ℝ) else 0)=testWeight (fun i => primeRoots (model ℤ (depth l e i.1) i.2) p) := by
  unfold testWeight
  congr 1
  apply propext
  have source := model_roots (p:=p) (pow_pos (Fact.out : l.Prime).pos (e+1)) (by omega) false
  have target := model_roots (p:=p) (pow_pos (Fact.out : l.Prime).pos (e+1)) (by omega) true
  have prev := model_roots (p:=p) (pow_pos (Fact.out : l.Prime).pos e) (by omega) true
  simp only [depth,Bool.false_eq_true,if_false,if_true]
  rw [source,show primeRoots (model ℤ (l^(e+1)) true) p=0 ↔ ¬0<primeRoots (model ℤ (l^(e+1)) true) p by omega,target,prev]
  simp [firstLoss,fails,and_assoc]

theorem first_loss_mean {l : ℕ} [Fact l.Prime] (odd : Odd l) (e : ℕ) (A : PrimeAverage) :
    Tendsto (fun X => A.avg X (fun p => if firstLoss l e p then (1:ℝ) else 0)) atTop
      (𝓝 ((1/(l:ℝ)^2)*(1/(l:ℝ)^3)^e)) := by
  let dpos (b : Bool) : NeZero (depth l e b) := ⟨by cases b <;> simp [depth,NeZero.ne l]⟩
  have hd (b : Bool) : depth l e b∣l^(e+1) := by cases b; exact dvd_refl _; exact Motion.stepDvd l e
  have eq (M : Motion (l^(e+1))) : testWeight (fun i => (M.reduce (hd i.1)).fixedCount i.2)=
      (if Motion.fresh e M then (1:ℝ) else 0) := by
    have self : M.reduce (dvd_refl _) = M := by ext <;> simp [Motion.reduce]
    unfold testWeight Motion.fresh
    change (if 0<(M.reduce (dvd_refl _)).fixedCount false ∧ (M.reduce (dvd_refl _)).fixedCount true=0 ∧
      0<(M.reduce (Motion.stepDvd l e)).fixedCount true then (1:ℝ) else 0)=_
    rw [self]
    split_ifs <;> simp_all
  have law := divisor_root_mean A (n:=l^(e+1)) odd.pow (depth l e) hd testWeight
  simp_rw [eq] at law
  rw [Motion.first_mass] at law
  apply CollisionLaw.mean_of_change A (b:=fun p => testWeight (fun i => primeRoots (model ℤ (depth l e i.1) i.2) p)) 11 _ law
  intro p hp pr
  let : Fact p.Prime := ⟨pr⟩
  exact prime_test hp e

#print axioms first_loss_mean
end
end Arxiv.«2211.10788».OddHosoyaAction
