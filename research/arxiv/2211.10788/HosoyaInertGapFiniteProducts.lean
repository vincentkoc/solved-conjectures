import HosoyaInertGapBoxes
import HosoyaOddCoprimeMotions

/-! Independence of square-sum index gaps at distinct odd auxiliary primes. -/
namespace Arxiv.«2211.10788».NormOrderGaps
open Finset Filter Topology DicksonModels OddHosoyaAction Erdos478
open Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

def boxWeight (q R : ℕ) (v : Fin (3*R+1) × Bool → ℕ) : ℝ :=
  if ∃ i : Box R, Cell q i.1 (top i.1 i.2) (readRoots v) then 0 else 1

theorem prime_weight {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (big : 11<p) (R : ℕ) :
    boxWeight q R (fun a => primeRoots (model ℤ (q^a.1.val) a.2) p)=
      if boxEvent q R p then 0 else 1 := by
  have eq (i : Box R) :
      Cell q i.1 (top i.1 i.2) (readRoots (fun a : Fin (3*R+1) × Bool => primeRoots (model ℤ (q^a.1.val) a.2) p)) ↔
      Gap q i.1 (top i.1 i.2) p := by
    apply Iff.trans (cell_congr (by unfold top;omega) (w:=fun r b => primeRoots (model ℤ (q^r) b) p) ?_)
      (prime_cell big (Fact.out : q.Prime))
    intro r le b
    have small : r≤3*R := by have := i.1.isLt;have := i.2.isLt;unfold top at le;omega
    simp [readRoots,boundedIndex,small]
  unfold boxWeight
  simp only [eq]
  have same : (∃ i : Box R,Gap q i.1 (top i.1 i.2) p) ↔ boxEvent q R p :=
    ⟨fun ⟨i,h⟩ => ⟨inferInstance,i,h⟩,fun ⟨_,i,h⟩ => ⟨i,h⟩⟩
  by_cases h : boxEvent q R p <;> simp [same,h]

abbrev boxLevel (q R : ℕ) (i : Fin (3*R+1)) := q^i.val
theorem boxDvd (q R : ℕ) (i : Fin (3*R+1)) : boxLevel q R i∣q^(3*R) :=
  pow_dvd_pow _ (by have := i.isLt;omega)
def boxMotion (q R : ℕ) [Fact q.Prime] (M : Motion (q^(3*R))) :=
  boxWeight q R (fun a => (M.reduce (boxDvd q R a.1)).fixedCount a.2)

theorem box_motion_mean {q : ℕ} [Fact q.Prime] (odd : Odd q) (R : ℕ) (A : PrimeAverage) :
    uniform (Motion (q^(3*R))) (boxMotion q R)=1-boxMass q R := by
  let inst (i : Fin (3*R+1)) : NeZero (boxLevel q R i) := ⟨pow_ne_zero _ (Fact.out : q.Prime).ne_zero⟩
  have law := divisor_root_mean A (n:=q^(3*R)) odd.pow (boxLevel q R) (boxDvd q R) (boxWeight q R)
  let keep := fun p => if boxEvent q R p then (0:ℝ) else 1
  have lim : Tendsto (fun X => A.avg X keep) atTop (𝓝 (uniform (Motion (q^(3*R))) (boxMotion q R))) := by
    apply CollisionLaw.mean_of_change A (b:=fun p => boxWeight q R (fun a => primeRoots (model ℤ (boxLevel q R a.1) a.2) p)) 11 _ law
    intro p big pr
    let : Fact p.Prime := ⟨pr⟩
    exact (prime_weight big R).symm
  have eq : keep=1-(fun p => if boxEvent q R p then (1:ℝ) else 0) := by
    funext p
    by_cases h : boxEvent q R p <;> simp [keep,h]
  apply tendsto_nhds_unique lim
  simp only [eq,map_sub]
  exact (constant_mean A).sub (box_mean odd R A)

private abbrev primeAt {s : Finset Nat.Primes} (i : s) := i.val.val
private instance {s : Finset Nat.Primes} (i : s) : Fact (primeAt i).Prime := ⟨i.val.property⟩

def finiteEvent (s : Finset Nat.Primes) (R p : ℕ) := ∃ i : s, boxEvent (primeAt i) R p

theorem product_mean (A : PrimeAverage) (s : Finset Nat.Primes) (odd : ∀ l∈s, Odd l.val) (R : ℕ) :
    Tendsto (fun X => A.avg X (fun p => if finiteEvent s R p then (0:ℝ) else 1)) atTop
      (𝓝 (∏ i : s, (1-boxMass (primeAt i) R))) := by
  let d := fun i : s => (primeAt i)^(3*R)
  let N := ∏ i,d i
  have oN : Odd N := prod_induction d Odd (fun _ _ => Odd.mul) odd_one (fun i _ => (odd i.val i.property).pow)
  let inst (i : s) : NeZero (d i) := ⟨pow_ne_zero _ i.val.property.ne_zero⟩
  let : NeZero N := ⟨oN.pos.ne'⟩
  let degree := fun t : s × Fin (3*R+1) => boxLevel (primeAt t.1) R t.2
  let instD (t : s × Fin (3*R+1)) : NeZero (degree t) := ⟨pow_ne_zero _ t.1.val.property.ne_zero⟩
  have dw (i : s) : d i∣N := dvd_prod_of_mem d (mem_univ i)
  have gd (t : s × Fin (3*R+1)) : degree t∣N := (boxDvd _ _ t.2).trans (dw t.1)
  have cop : Pairwise fun i j => (d i).Coprime (d j) := by
    intro i j ne
    exact (((Nat.coprime_primes i.val.property j.val.property).mpr (fun e => ne (Subtype.ext (Subtype.ext e)))).pow_left _).pow_right _
  let w := fun xs : (s × Fin (3*R+1)) × Bool → ℕ =>
    ∏ i : s,boxWeight (primeAt i) R (fun a => xs ((i,a.1),a.2))
  have eq (M : Motion N) : w (fun i => (M.reduce (gd i.1)).fixedCount i.2)=
      ∏ i : s, boxMotion (primeAt i) R (M.reduce (dw i)) := by
    unfold w boxMotion
    apply prod_congr rfl
    intro i _
    congr 1
    funext j
    rw [Motion.reduce_trans]
  have full : uniform (Motion N) (fun M => ∏ i : s, boxMotion (primeAt i) R (M.reduce (dw i)))=
      ∏ i : s, (1-boxMass (primeAt i) R) := by
    rw [Motion.coprime_product d cop]
    exact prod_congr rfl fun i _ => box_motion_mean (odd i.val i.property) R A
  have law := divisor_root_mean A oN degree gd w
  simp_rw [eq] at law
  rw [full] at law
  apply CollisionLaw.mean_of_change A (b:=fun p => w (fun i => primeRoots (model ℤ (degree i.1) i.2) p)) 11 _ law
  intro p big pr
  let : Fact p.Prime := ⟨pr⟩
  dsimp only [w,degree,boxLevel]
  simp_rw [prime_weight big]
  by_cases yes : finiteEvent s R p
  · obtain ⟨i,hit⟩ := yes
    rw [if_pos (show finiteEvent s R p from ⟨i,hit⟩)]
    symm
    apply prod_eq_zero (mem_univ i)
    exact if_pos hit
  · rw [if_neg yes]
    exact (prod_eq_one fun i _ => if_neg (fun hit => yes ⟨i,hit⟩)).symm

#print axioms box_motion_mean
#print axioms product_mean
end
end Arxiv.«2211.10788».NormOrderGaps
