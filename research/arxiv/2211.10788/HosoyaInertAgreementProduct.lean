import HosoyaInertAgreementFactors
import HosoyaInertAgreementFrobenius
import HosoyaOddCoindexAgreement
import HosoyaPrimeIndexEulerFactors

/-! Finite odd prime-power agreement on the inert and the odd-coindex strata. -/
namespace Arxiv.«2211.10788».PrimeIndexStrata
open Polynomial Finset Filter Topology DicksonModels PrimaryObstructions OddHosoyaAction OddHosoyaAction.QuadraticCRT
open AlmostPrimeSupport SimultaneousPrimitive Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def bankWeight (s : Finset Nat.Primes) (r : ℕ) (xs : (s × Fin (r+1)) × Bool → ℕ) : ℝ :=
  ∏ i : s, agreement (fun j : Fin (r+1) × Bool => xs ((i,j.1),j.2))

theorem bank_weight_prime (s : Finset Nat.Primes) (r p : ℕ) :
    bankWeight s r (fun j => primeRoots (model ℤ (levelAt (primeAt j.1.1) j.1.2) j.2) p)=
    if oddTests s (r+1) p then 1 else 0 := by
  unfold bankWeight agreement
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h l mem e ep small
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
    exact h ⟨l,mem⟩ ⟨j,by omega⟩
  · intro h i j
    exact h i.val i.2 (j.val+1) (by omega) j.isLt

def inertMass (s : Finset Nat.Primes) (v : ℕ → ℝ) (half : Bool) :=
  (∏ l∈s, localValue v l)/(if half then 8 else 4)

theorem inert_bank_mean (A : PrimeAverage) (s : Finset Nat.Primes) (odds : ∀ l∈s,Odd l.val)
    (h5 : five∈s) (h11 : eleven∈s) (r : ℕ) (half : Bool) :
    Tendsto (fun X => A.avg X (fun p => if inertGate half p ∧ oddTests s (r+1) p then (1:ℝ) else 0))
      atTop (𝓝 (inertMass s (fun l => 2*truncMass l (r+1)) half)) := by
  have odd (i : s) : Odd (primeAt i) := odds i.val i.2
  have oN : Odd (modulus s r) := prod_induction (degree r) Odd (fun _ _ => Odd.mul) odd_one (fun i _ => (odd i).pow)
  let : NeZero (modulus s r) := ⟨oN.pos.ne'⟩
  let d := fun j : s × Fin (r+1) => levelAt (primeAt j.1) j.2
  let instD (j : s × Fin (r+1)) : NeZero (d j) := level_ne_zero _ _
  have hd (j : s × Fin (r+1)) : d j∣modulus s r := (level_dvd _ _).trans (divides r j.1)
  let H5 : 5∣modulus s r := (baseDivides r ⟨five,h5⟩).trans (divides r ⟨five,h5⟩)
  let H11 : 11∣modulus s r := (baseDivides r ⟨eleven,h11⟩).trans (divides r ⟨eleven,h11⟩)
  let V := fun i : s => motionAgreement (primeAt i) (r+1)
  let F := fun M : Motion (modulus s r) => ∏ i : s, V i (M.reduce (divides r i))
  have eq (M : Motion (modulus s r)) :
      bankWeight s r (fun j => (M.reduce (hd j.1)).fixedCount j.2)=F M := by
    apply prod_congr rfl
    intro i _
    unfold V motionAgreement
    congr 1
    funext j
    rw [Motion.reduce_trans]
  have law := inert_observable A oN H5 H11 d hd half (bankWeight s r)
  simp_rw [eq] at law
  rw [inert_projection H5 H11 half F] at law
  have fac (M : Motion (modulus s r)) :
      (∏ i : s, factor r i (M.reduce (divides r i))*V i (M.reduce (divides r i)))=
      (1-slopeChar H5 M)*(1-slopeChar H11 M)*F M := by rw [prod_mul_distrib,factor_product r h5 h11]
  have crt := Motion.coprime_product (degree (t:=s) r) (coprime r) (fun i M => factor r i M*V i M)
  simp_rw [fac] at crt
  rw [crt] at law
  have localMean (i : s) := local_average r A i (odd i)
  change ∀ i : s, uniform _ (fun M => factor r i M*V i M)=_ at localMean
  simp_rw [localMean] at law
  unfold inertMass
  rw [←prod_coe_sort]
  apply CollisionLaw.mean_of_change A (b:=fun p => if inertGate half p then
    bankWeight s r (fun j => primeRoots (model ℤ (d j.1) j.2) p) else 0) 11 _ law
  intro p hp pr
  rw [show bankWeight s r (fun j => primeRoots (model ℤ (d j.1) j.2) p)=_ from bank_weight_prime s r p]
  by_cases a : inertGate half p <;> by_cases b : oddTests s (r+1) p <;> simp [a,b]

theorem odd_bank_mean (A : PrimeAverage) (s : Finset Nat.Primes) (odds : ∀ l∈s,Odd l.val)
    (h5 : five∈s) (h11 : eleven∈s) (r : ℕ) :
    Tendsto (fun X => A.avg X (fun p => if oddPair p ∧ oddTests s (r+1) p then (1:ℝ) else 0))
      atTop (𝓝 (symmetricMass s (fun l => 2*truncMass l (r+1))/2)) := by
  have odd (i : s) : Odd (primeAt i) := odds i.val i.2
  have oN : Odd (modulus s r) := prod_induction (degree r) Odd (fun _ _ => Odd.mul) odd_one (fun i _ => (odd i).pow)
  let : NeZero (modulus s r) := ⟨oN.pos.ne'⟩
  let d := fun j : s × Fin (r+1) => levelAt (primeAt j.1) j.2
  let instD (j : s × Fin (r+1)) : NeZero (d j) := level_ne_zero _ _
  have hd (j : s × Fin (r+1)) : d j∣modulus s r := (level_dvd _ _).trans (divides r j.1)
  let H5 : 5∣modulus s r := (baseDivides r ⟨five,h5⟩).trans (divides r ⟨five,h5⟩)
  let H11 : 11∣modulus s r := (baseDivides r ⟨eleven,h11⟩).trans (divides r ⟨eleven,h11⟩)
  let U := uniform (Motion (modulus s r)) (fun M => if signProduct H5 H11 M=1 then
    bankWeight s r (fun j => (M.reduce (hd j.1)).fixedCount j.2) else 0)
  have full := signed_root_mean A oN H5 H11 d hd (bankWeight s r)
  have part := odd_pair_mean A oN H5 H11 d hd (bankWeight s r)
  have pa : padded s=s := by simp [padded,h5,h11]
  have atPrime (p : ℕ) : indexScore s r p=
      if IsSquare (-11:ZMod p) then bankWeight s r (fun j => primeRoots (model ℤ (d j.1) j.2) p) else 0 := by
    unfold indexScore
    rw [pa]
    by_cases a : IsSquare (-11:ZMod p)
    · rw [if_pos a,if_pos a]
      apply prod_congr rfl
      intro i _
      rw [if_pos i.property]
    · rw [if_neg a,if_neg a]
  have eq : U=symmetricMass s (fun l => 2*truncMass l (r+1)) := by
    have old := index_score_mean A s odds r
    rw [show indexScore s r=_ from funext atPrime] at old
    exact tendsto_nhds_unique full old
  change Tendsto _ _ (𝓝 (U/2)) at part
  rw [eq] at part
  apply CollisionLaw.mean_of_change A (b:=fun p => if oddPair p then
    bankWeight s r (fun j => primeRoots (model ℤ (d j.1) j.2) p) else 0) 11 _ part
  intro p hp pr
  rw [show bankWeight s r (fun j => primeRoots (model ℤ (d j.1) j.2) p)=_ from bank_weight_prime s r p]
  by_cases a : oddPair p <;> by_cases b : oddTests s (r+1) p <;> simp [a,b]

#print axioms inert_bank_mean
#print axioms odd_bank_mean
end
end Arxiv.«2211.10788».PrimeIndexStrata
