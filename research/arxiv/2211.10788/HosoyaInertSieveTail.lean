import HosoyaInertEulerProduct
import HosoyaInertFive

/-! Exact large-prime-power exceptions remaining after the inert finite sieve. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.Inert
open Finset Filter Topology PrimaryObstructions QuadraticCRT
open scoped Classical
noncomputable section

def constant : ℝ := (61504/112115:ℝ)*∏' l : Nat.Primes, (1-fullMass l.val)

/-- The reciprocal limit bounds every finite inert survival product from below. -/
theorem constant_le_finite (s : Finset Nat.Primes) (odd : ∀ l∈s, Odd l.val)
    (h5 : five∈s) (h11 : eleven∈s) : constant≤finiteMass s fullMass := by
  let f := fun l : OddPrime => 1-fullMass l.val.val
  let emb : s ↪ OddPrime := ⟨fun l => ⟨l.val,odd l.val l.property⟩,fun _ _ e => Subtype.ext (congrArg (fun v : OddPrime => v.val) e)⟩
  let t := (univ : Finset s).map emb
  have bound (l : OddPrime) : 0≤f l ∧ f l≤1 := by
    have two : (2:ℝ)≤l.val.val := by exact_mod_cast l.val.property.two_le
    have sq : (2:ℝ)≤(l.val.val:ℝ)^2 := by nlinarith [sq_nonneg ((l.val.val:ℝ)-2)]
    have size : (l.val.val:ℝ)≤(l.val.val:ℝ)^3-1 := by
      nlinarith [mul_le_mul_of_nonneg_left sq (show (0:ℝ)≤l.val.val by positivity)]
    have den : 0<(l.val.val:ℝ)^3-1 := by linarith
    exact ⟨sub_nonneg.mpr ((div_le_one den).mpr size),sub_le_self _ (div_nonneg (by positivity) den.le)⟩
  have h : (∏' l : OddPrime, f l) ≤ ∏ l∈t, f l := by
    apply le_of_tendsto (f:=fun v : Finset OddPrime => ∏ l∈v, f l) odd_product_converges
    filter_upwards [eventually_ge_atTop t] with v sub
    exact prod_le_prod_of_subset_of_le_one sub (fun l _ => (bound l).1) (fun l _ _ => (bound l).2)
  have eq : (∏ l∈t,f l)=∏ l∈s,(1-fullMass l.val) := by
    change (∏ l∈univ.map emb,f l)=_
    rw [prod_map]
    change (∏ i : s, (1-fullMass i.val.val))=_
    exact Finset.prod_coe_sort (s:=s) (f:=fun l : Nat.Primes => 1-fullMass l.val)
  rw [eq] at h
  change (∏' l : OddPrime, (1-fullMass l.val.val))≤_ at h
  rw [odd_euler_stephens] at h
  rw [full_value s h5 h11]
  unfold constant
  linarith only [h]

/-- A surviving but missing prime has an odd-primary failure outside the chosen set. -/
def escape (s : Finset Nat.Primes) (p : ℕ) : Prop :=
  sifted (towerFailure s) p ∧ ∃ l : Nat.Primes, l∉s ∧ l.val≠5 ∧ Odd l.val ∧ ∃ e, 0<e ∧ fails (l.val^e) p

theorem sifted_partition (s : Finset Nat.Primes) {p : ℕ} (pr : p.Prime) (pass : sifted (towerFailure s) p) :
    (¬∃ n, p∣lucasFibonacciSum n) ↔ escape s p := by
  let : Fact p.Prime := ⟨pr⟩
  constructor
  · intro miss
    have big : 11<p := by
      by_contra! small
      have inert := pass.1.1
      have pos := pr.two_le
      interval_cases p <;> norm_num at pr
      · exact inert (by decide)
      · exact miss ⟨3,by decide⟩
      · exact inert (by decide)
      · exact miss ⟨4,by decide⟩
      · exact inert (by decide)
    have no := mt (inert_support big pass.1.1).mpr miss
    obtain ⟨l,odd,e,he,bad⟩ : ∃ l : Nat.Primes, Odd l.val ∧ ∃ e, 0<e ∧ fails (l.val^e) p := by
      by_contra! none
      exact no ⟨pass.1.2,none⟩
    have nf : l.val≠5 := by
      rintro eq
      rw [eq] at bad
      exact five_never_fails big pass.1.1 e bad
    exact ⟨pass,l,fun mem => pass.2 ⟨l,mem,e,he,bad⟩,nf,odd,e,he,bad⟩
  · rintro ⟨_,l,_,_,_,e,_,bad⟩ ⟨n,h⟩
    exact (fails_excludes pr bad).1 n h

#print axioms constant_le_finite
#print axioms sifted_partition
end
end Arxiv.«2211.10788».OddHosoyaAction.Inert
