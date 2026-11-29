import HosoyaQuarticFixedEvents
import HosoyaJointExclusionCounts

/-! The three finite-field root tests and their consequences for both Hosoya diagonals. -/
namespace Arxiv.«2211.10788».QuarticTests
open Polynomial Erdos478 Erdos478.FrobeniusCounts DicksonDivisors
open scoped Classical
noncomputable section

def quarticObstruction (p : ℕ) : Prop :=
  (∃ x : ZMod p, D 4 x = -3) ∧ ¬∃ y : ZMod p, 11*D 4 y=27

def combinedObstruction (p : ℕ) : Prop :=
  cubicObstruction p ∨ JointExclusion.quadraticObstruction p ∨ quarticObstruction p

theorem combined_excludes {p : ℕ} (hp : p.Prime) (h : combinedObstruction p) :
    CubicDensity.missesBoth p := by
  rcases h with c|q|⟨⟨x,hx⟩,none⟩
  · exact cubic_excludes c
  · exact JointExclusion.union_excludes hp (Or.inr q)
  · intro n
    exact ⟨fun hit => none ⟨_,upper_preimage hit 4 x hx⟩,
      fun hit => none ⟨_,lower_preimage hit 4 x hx⟩⟩

private theorem dickson_four {R : Type*} [CommRing R] (x : R) : D 4 x=x^4-4*x^2+2 := by
  have step (n : ℕ) : D (n+2) x=x*D (n+1) x-D n x := by simp [D,dickson_add_two]
  have h0 : D 0 x=2 := by norm_num [D,dickson_zero]
  have h1 : D 1 x=x := by simp [D,dickson_one]
  have h2 : D 2 x=x*x-2 := (step 0).trans (by change x*D 1 x-D 0 x=_; rw [h1,h0])
  have h3 : D 3 x=x*D 2 x-x := (step 1).trans (by rw [h1])
  calc
    _ = x*D 3 x-D 2 x := step 2
    _ = _ := by rw [h3,h2]; ring

private theorem source_root_four {R : Type*} [CommRing R] (x : R) :
    (form R .sourceQuartic).IsRoot x ↔ D 4 x= -3 := by
  rw [dickson_four]
  simp [form,biquadratic,IsRoot,Polynomial.C_ofNat]
  constructor <;> intro h <;> linear_combination h

private theorem target_scale_four {R : Type*} [CommRing R] (y : R) :
    (form R .targetQuartic).eval (11*y)=11^3*(11*D 4 y-27) := by
  rw [dickson_four]
  simp [form,biquadratic,Polynomial.C_ofNat]
  ring

private theorem prime_has_root (p : ℕ) [Fact p.Prime] (i : Test) :
    0<primeRoots (form ℤ i) p ↔ ∃ x : ZMod p, (form (ZMod p) i).IsRoot x := by
  change 0 < Nat.card (RootPairs.solutions (form ℤ i) (ZMod p)) ↔ _
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨x,hx⟩⟩,_⟩
    exact ⟨x,by simpa only [←eval_map,form_map,IsRoot] using hx⟩
  · rintro ⟨x,hx⟩
    refine ⟨⟨⟨x,?_⟩⟩,inferInstance⟩
    simpa only [←eval_map,form_map,IsRoot] using hx

def cubicEvent (v : Test → ℕ) : Bool := decide (0<v .sourceCubic ∧ v .targetCubic=0)

def primeCounts (p : ℕ) (i : Test) := primeRoots (form ℤ i) p

theorem local_events {p : ℕ} [hp : Fact p.Prime] (h11 : p≠11) :
    cubicEvent (primeCounts p)=decide (cubicObstruction p) ∧
    quadraticEvent (primeCounts p)=decide (JointExclusion.quadraticObstruction p) ∧
    quarticEvent (primeCounts p)=decide (quarticObstruction p) := by
  let K := ZMod p
  have z (t : Test) : primeCounts p t=0 ↔ ¬∃ x : K, (form K t).IsRoot x := by
    rw [show primeCounts p t=0 ↔ ¬0<primeCounts p t by omega]
    exact not_congr (prime_has_root p t)
  have pos (t : Test) : 0<primeCounts p t ↔ ∃ x : K, (form K t).IsRoot x := prime_has_root p t
  have qs (d : K) : (∃ x : K, (quadratic d).IsRoot x) ↔ IsSquare d := by
    constructor
    · rintro ⟨x,hx⟩; exact ⟨x,by simpa only [pow_two] using ((quadratic_root d x).mp hx).symm⟩
    · rintro ⟨x,hx⟩; exact ⟨x,(quadratic_root d x).mpr (by simpa only [pow_two] using hx.symm)⟩
  have unit : (11:K)≠0 := by
    intro bad
    have dv : p∣11 := (ZMod.natCast_eq_zero_iff 11 p).mp bad
    exact h11 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp dv)
  have target (y : K) : (form K .targetQuartic).IsRoot (11*y) ↔ 11*D 4 y=27 := by
    rw [IsRoot.def,target_scale_four,mul_eq_zero]
    simp [pow_ne_zero _ unit,sub_eq_zero]
  have scaled : (∃ z : K, (form K .targetQuartic).IsRoot z) ↔ ∃ y : K, 11*D 4 y=27 := by
    constructor
    · rintro ⟨z,hz⟩
      have eq : (11:K)*(z/11)=z := mul_div_cancel₀ z unit
      exact ⟨z/11,(target (z/11)).mp (by rwa [eq])⟩
    · rintro ⟨y,hy⟩; exact ⟨11*y,(target y).mpr hy⟩
  refine ⟨?_,?_,?_⟩
  · apply decide_eq_decide.mpr
    simp only [pos,z,CubicFields.cubic_obstruction_iff h11,not_exists,form,K]
  · apply decide_eq_decide.mpr
    simp only [pos,z,JointExclusion.quadraticObstruction,form,qs,K]
  · apply decide_eq_decide.mpr
    simp only [pos,z,source_root_four,scaled,quarticObstruction,K]

#print axioms combined_excludes
#print axioms local_events
end
end Arxiv.«2211.10788».QuarticTests
