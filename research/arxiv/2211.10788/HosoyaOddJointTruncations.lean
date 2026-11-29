import HosoyaOddLocalSurvival
import HosoyaOddCoprimeMotions

/-! Independent truncated primary tests across any finite set of odd auxiliary primes. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Polynomial Finset Filter Topology DicksonModels DicksonDivisors PrimaryObstructions Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

private abbrev primeAt {s : Finset Nat.Primes} (i : s) := i.val.val
private instance {s : Finset Nat.Primes} (i : s) : Fact (primeAt i).Prime := ⟨i.val.property⟩

private theorem bounded_iff {s : Finset Nat.Primes} {r p : ℕ} :
    boundedFailure s r p ↔ ∃ i : s, trunc (primeAt i) r p := by
  constructor
  · rintro ⟨l,mem,e,he,le,bad⟩
    exact ⟨⟨l,mem⟩,e,he,le,bad⟩
  · rintro ⟨i,e,he,le,bad⟩
    exact ⟨i.val,i.property,e,he,le,bad⟩

private theorem aggregate {s : Finset Nat.Primes} {r p : ℕ} [Fact p.Prime] (hp : 11<p) :
    (∏ i : s, survives (fun j : Fin r × Bool => primeRoots (model ℤ (levelAt (primeAt i) j.1) j.2) p))=
      if boundedFailure s r p then 0 else 1 := by
  simp_rw [survives_prime hp]
  rw [bounded_iff]
  split_ifs with h
  · obtain ⟨i,hit⟩ := h
    exact prod_eq_zero (mem_univ i) (if_pos hit)
  · exact prod_eq_one fun i _ => if_neg (fun hit => h ⟨i,hit⟩)

private def jointWeight (s : Finset Nat.Primes) (r : ℕ) (xs : (s × Fin r) × Bool → ℕ) : ℝ :=
  ∏ i : s, survives (fun j : Fin r × Bool => xs ((i,j.1),j.2))

theorem survival_mean (A : PrimeAverage) (s : Finset Nat.Primes) (odd : ∀ l∈s, Odd l.val) (r : ℕ) :
    Tendsto (fun X => A.avg X (fun p => if boundedFailure s r p then (0:ℝ) else 1)) atTop
      (𝓝 (∏ i : s, (1-truncMass (primeAt i) r))) := by
  let d := fun i : s => (primeAt i)^r
  let N := ∏ i,d i
  have oN : Odd N := prod_induction d Odd (fun _ _ => Odd.mul) odd_one (fun i _ => (odd i.val i.property).pow)
  let inst (i : s) : NeZero (d i) := ⟨pow_ne_zero _ i.val.property.ne_zero⟩
  let : NeZero N := ⟨oN.pos.ne'⟩
  let degree := fun t : s × Fin r => levelAt (primeAt t.1) t.2
  let instD (t : s × Fin r) : NeZero (degree t) := ⟨pow_ne_zero _ t.1.val.property.ne_zero⟩
  have dw (i : s) : d i∣N := dvd_prod_of_mem d (mem_univ i)
  have gd (t : s × Fin r) : degree t∣N := (level_dvd _ _).trans (dw t.1)
  have cop : Pairwise fun i j => (d i).Coprime (d j) := by
    intro i j ne
    exact (((Nat.coprime_primes i.val.property j.val.property).mpr (fun e => ne (Subtype.ext (Subtype.ext e)))).pow_left _).pow_right _
  have eq (M : Motion N) : jointWeight s r (fun i => (M.reduce (gd i.1)).fixedCount i.2)=
      ∏ i : s, motionSurvival (primeAt i) r (M.reduce (dw i)) := by
    unfold jointWeight motionSurvival
    apply prod_congr rfl
    intro i _
    congr 1
    funext j
    rw [Motion.reduce_trans]
  have prod := Motion.coprime_product d cop (fun i => motionSurvival (primeAt i) r)
  have full : uniform (Motion N) (fun M => ∏ i : s, motionSurvival (primeAt i) r (M.reduce (dw i)))=
      ∏ i : s, (1-truncMass (primeAt i) r) :=
    calc
      _ = ∏ i : s, uniform (Motion ((primeAt i)^r)) (motionSurvival (primeAt i) r) := prod
      _ = _ := by
        apply prod_congr rfl
        intro i _
        exact motion_survival_mean A (odd i.val i.property) r
  have law := divisor_root_mean A oN degree gd (jointWeight s r)
  simp_rw [eq] at law
  rw [full] at law
  apply CollisionLaw.mean_of_change A (b:=fun p => jointWeight s r (fun i => primeRoots (model ℤ (degree i.1) i.2) p)) 11 _ law
  intro p hp pr
  let : Fact p.Prime := ⟨pr⟩
  exact (aggregate hp).symm

#print axioms survival_mean
end
end Arxiv.«2211.10788».OddHosoyaAction
