import HosoyaOddQuarticCRT

/-! Exact finite-depth frequency of the quartic residual surviving all the selected odd tests. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.QuarticCRT
open Polynomial Finset Filter Topology DicksonModels PrimaryObstructions Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments QuadraticCRT
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def residual (s : Finset Nat.Primes) (v : ℕ → ℝ) := (∏ l∈s, localPass v l)/32

private def weight (s : Finset Nat.Primes) (r : ℕ) (xs : (s × Fin (r+1)) × Bool → ℕ) : ℝ :=
  ∏ i : s, survives (fun j : Fin (r+1) × Bool => xs ((i,j.1),j.2))

private theorem at_prime (s : Finset Nat.Primes) (r p : ℕ) [Fact p.Prime] (hp : 11<p) :
    weight s r (fun j => primeRoots (model ℤ (levelAt (primeAt j.1.1) j.1.2) j.2) p)=
      if boundedFailure s (r+1) p then 0 else 1 := by
  unfold weight
  simp_rw [survives_prime hp]
  by_cases hit : boundedFailure s (r+1) p
  · rw [if_pos hit]
    obtain ⟨l,hl,h⟩ := hit
    exact prod_eq_zero (mem_univ (⟨l,hl⟩ : s)) (if_pos (show trunc l.val (r+1) p from h))
  · rw [if_neg hit]
    exact prod_eq_one (fun i _ => if_neg (fun e => hit ⟨i.val,i.property,e⟩))

theorem truncated_extra (A : PrimeAverage) (s : Finset Nat.Primes) (odd : ∀ l∈s, Odd l.val)
    (h5 : five∈s) (h11 : eleven∈s) (r : ℕ) :
    Tendsto (fun X => A.avg X (fun p => if extraObstruction p ∧ ¬boundedFailure s (r+1) p
      then (1:ℝ) else 0)) atTop (𝓝 (residual s (fun l => truncMass l (r+1)))) := by
  have oN : Odd (modulus s r) := prod_induction (degree r) Odd (fun _ _ => Odd.mul) odd_one
    (fun i _ => (odd i.val i.property).pow)
  let : NeZero (modulus s r) := ⟨oN.pos.ne'⟩
  let d := fun j : s × Fin (r+1) => levelAt (primeAt j.1) j.2
  let instD (j : s × Fin (r+1)) : NeZero (d j) := level_ne_zero _ _
  have hd (j : s × Fin (r+1)) : d j∣modulus s r := (level_dvd _ _).trans (divides r j.1)
  let H5 : 5∣modulus s r := (baseDivides r ⟨five,h5⟩).trans (divides r ⟨five,h5⟩)
  let H11 : 11∣modulus s r := (baseDivides r ⟨eleven,h11⟩).trans (divides r ⟨eleven,h11⟩)
  let V := fun i : s => motionSurvival (primeAt i) (r+1)
  let F := fun M : Motion (modulus s r) => ∏ i : s, V i (M.reduce (divides r i))
  have eq (M : Motion (modulus s r)) : weight s r (fun j => (M.reduce (hd j.1)).fixedCount j.2)=F M := by
    apply prod_congr rfl
    intro i _
    unfold V motionSurvival
    congr 1
    funext j
    rw [Motion.reduce_trans]
  have law := extra_divisor_mean A oN H5 H11 d hd (weight s r)
  simp_rw [eq] at law
  have fac (M : Motion (modulus s r)) :
      (∏ i : s, positiveFactor r i (M.reduce (divides r i))*V i (M.reduce (divides r i)))=
      (1+slopeChar H5 M)*(1+slopeChar H11 M)*F M := by rw [prod_mul_distrib,prefix_product r h5 h11]
  have crt := Motion.coprime_product (degree (t:=s) r) (coprime r) (fun i M => positiveFactor r i M*V i M)
  simp_rw [fac] at crt
  rw [crt] at law
  have factors (i : s) := local_mean r A i (odd i.val i.property)
  change ∀ i : s, uniform _ (fun M => positiveFactor r i M*V i M)=_ at factors
  simp_rw [factors] at law
  unfold residual
  rw [←prod_coe_sort]
  apply CollisionLaw.mean_of_change A (b:=fun p => if extraObstruction p then
    weight s r (fun j => primeRoots (model ℤ (d j.1) j.2) p) else 0) 11 _ law
  intro p hp pr
  let : Fact p.Prime := ⟨pr⟩
  change (if extraObstruction p ∧ ¬boundedFailure s (r+1) p then (1:ℝ) else 0)=
    if extraObstruction p then weight s r _ else 0
  rw [at_prime s r p hp]
  by_cases e : extraObstruction p <;> by_cases b : boundedFailure s (r+1) p <;> simp [e,b]

#print axioms truncated_extra
end
end Arxiv.«2211.10788».OddHosoyaAction.QuarticCRT
