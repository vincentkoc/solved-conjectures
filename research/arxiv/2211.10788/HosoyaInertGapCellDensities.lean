import HosoyaInertGapAffineMass
import HosoyaOddDivisorRootLaw

/-! The Frobenius average of a prescribed local gap, valid for each prime
average that supplies the finite Galois root law. -/
namespace Arxiv.«2211.10788».NormOrderGaps
open OddHosoyaAction Finset Filter Topology DicksonModels Erdos478
open Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

def boundedIndex (R r : ℕ) : Fin (R+1) := ⟨min r R,by omega⟩
def readRoots {R : ℕ} (v : Fin (R+1) × Bool → ℕ) (r : ℕ) (b : Bool) :=
  v (boundedIndex R r,b)

theorem cell_congr {q h k : ℕ} (hk : h≤k) {v w : ℕ → Bool → ℕ}
    (same : ∀ r, r≤k+1 → ∀ b, v r b=w r b) : Cell q h k v ↔ Cell q h k w := by
  unfold Cell
  rw [same h (by omega),same (h+1) (by omega),same k (by omega),same (k+1) le_rfl]

def atom (q h k p : ℕ) : ℝ :=
  if hp : p.Prime then if @Gap q h k p ⟨hp⟩ then 1 else 0 else 0
def density (q h k : ℕ) : ℝ := ((q:ℝ)-1)/(q:ℝ)^(h+2*k+2)

theorem cell_mean {q h k : ℕ} [Fact q.Prime] (odd : Odd q) (hk : h≤k) (A : PrimeAverage) :
    Tendsto (fun X => A.avg X (atom q h k)) atTop (𝓝 (density q h k)) := by
  let R := k+1
  let d := fun i : Fin (R+1) => q^i.val
  let inst (i : Fin (R+1)) : NeZero (d i) := ⟨pow_ne_zero _ (Fact.out : q.Prime).ne_zero⟩
  let dv (i : Fin (R+1)) : d i∣q^R := pow_dvd_pow _ (by have := i.isLt; omega)
  let w := fun v : Fin (R+1) × Bool → ℕ => if Cell q h k (readRoots v) then (1:ℝ) else 0
  have law := divisor_root_mean A (n:=q^R) odd.pow d dv w
  have eq (M : Motion (q^R)) :
      w (fun a => (M.reduce (dv a.1)).fixedCount a.2)=motionWeight (h:=h) M := by
    have read (r : ℕ) (le : r≤R) (b : Bool) :
        readRoots (fun a : Fin (R+1) × Bool => (M.reduce (dv a.1)).fixedCount a.2) r b=
          (M.reduce (pow_dvd_pow q le)).fixedCount b := by
      rw [readRoots,show boundedIndex R r=⟨r,by omega⟩ from Fin.ext (min_eq_left le)]
    unfold w motionWeight
    rw [motion_cell hk M _ read]
    split_ifs <;> rfl
  simp_rw [eq] at law
  rw [motion_mass hk] at law
  apply CollisionLaw.mean_of_change A (b:=fun p => w (fun a => primeRoots (model ℤ (d a.1) a.2) p)) 11 _ law
  intro p big pr
  let : Fact p.Prime := ⟨pr⟩
  have eqv : Cell q h k (readRoots (fun a : Fin (R+1) × Bool => primeRoots (model ℤ (d a.1) a.2) p)) ↔ Gap q h k p := by
    apply Iff.trans (cell_congr hk (w:=fun r b => primeRoots (model ℤ (q^r) b) p) ?_) (prime_cell big (Fact.out : q.Prime))
    intro r le b
    simp [readRoots,boundedIndex,d,show r≤R from le]
  simp only [w,eqv,atom,dif_pos pr]

#print axioms cell_mean
end
end Arxiv.«2211.10788».NormOrderGaps
