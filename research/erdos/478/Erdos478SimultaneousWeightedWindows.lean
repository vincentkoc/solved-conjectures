import Erdos478WeightedFamilyImages
import Erdos478WeightedWindowIntersections
import Erdos478SparseWindowPrimeCounts

/-! # Simultaneous scaled overlaps and joint deficits beyond the exact-quotient range -/
namespace Erdos478.AnchorQuotients
open Finset Real Filter Topology
open scoped Classical
noncomputable section

def Regular (a b g : ℝ) (p : ℕ) : Prop :=
  precision g p*weightedScore 1 0 p (powerWindow a p) (powerWindow b p)<1

theorem exceptional_eq (a b g : ℝ) (X : ℕ) :
    (Nat.primesLE X).filter (fun p => ¬Regular a b g p)=sparsePrimes a b g X := by
  simp only [Regular,not_lt,sparsePrimes,weightedBad]

theorem regular_root {a b g : ℝ} {p : ℕ} (hp : 0<p) (good : Regular a b g p) :
    sqrt (weightedScore 1 0 p (powerWindow a p) (powerWindow b p))≤((p:ℝ)^g)⁻¹ := by
  have pos : (0:ℝ)<p := Nat.cast_pos.mpr hp
  let t := (p:ℝ)^g
  have tp : 0<t := rpow_pos_of_pos pos _
  have eq : precision g p=t^2 := by
    dsimp [precision,t]
    rw [mul_comm,rpow_mul pos.le,rpow_two]
  unfold Regular at good
  rw [eq] at good
  apply (sqrt_le_left (inv_nonneg.mpr tp.le)).mpr
  rw [inv_pow]
  rw [←one_div]
  exact (le_div_iff₀ (sq_pos_of_pos tp)).mpr (by simpa only [mul_comm] using good.le)

theorem regular_overlap [hp : Fact p.Prime] {a b g : ℝ} (good : Regular a b g p)
    {ℓ v : ℕ} (prime : ℓ.Prime) (hv : 0<v) (A B : Anchor ℓ v p) {h k : ℕ}
    (qa : A.q≤powerWindow a p) (qb : B.q≤powerWindow a p) (ha : h≤powerWindow b p) (hb : k≤powerWindow b p)
    (va : A.s+h<p) (vb : B.s+k<p) {c e : ZMod p} (hc : c≠0) (apart : A≠B ∨ c≠e) :
    ((A.scaled h c ∩ B.scaled k e).card:ℝ)≤1+((max h k:ℕ):ℝ)/(p:ℝ)^g := by
  let m := (A.scaled h c ∩ B.scaled k e).card
  let K := max h k
  let W := weightedScore 1 0 p (powerWindow a p) (powerWindow b p)
  have nz : 0≤W := sum_nonneg (fun z _ => pairWeight_nonneg p z)
  have charge := Anchor.intersection_charge prime hv A B qa qb ha hb va vb hc apart
  change ((m*(m-1):ℕ):ℝ)≤(K:ℝ)^2*W at charge
  have sq : ((m-1:ℕ):ℝ)^2≤((m*(m-1):ℕ):ℝ) := by
    exact_mod_cast (show (m-1)^2≤m*(m-1) by rw [pow_two];exact Nat.mul_le_mul_right _ (Nat.sub_le ..))
  have lo : (m:ℝ)≤1+((m-1:ℕ):ℝ) := by exact_mod_cast (show m≤1+(m-1) by omega)
  have root : sqrt ((K:ℝ)^2*W)=(K:ℝ)*sqrt W := by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]
  have cut := Real.le_sqrt_of_sq_le (sq.trans charge)
  rw [root] at cut
  apply lo.trans
  rw [div_eq_mul_inv]
  exact add_le_add_right (cut.trans (mul_le_mul_of_nonneg_left (regular_root hp.out.pos good) (Nat.cast_nonneg K))) 1

theorem regular_family [hp : Fact p.Prime] {a b g : ℝ} (good : Regular a b g p)
    {ℓ v : ℕ} (prime : ℓ.Prime) (hv : 0<v) (S : Finset (Anchor ℓ v p)) (c : Anchor ℓ v p → ZMod p)
    {h : ℕ} (le : h≤powerWindow b p) (valid : ∀ A∈S,A.q≤powerWindow a p ∧ A.s+h<p ∧ c A≠0) :
    (S.card:ℝ)*(h+1)≤(S.biUnion (fun A => A.scaled h (c A))).card+(S.card:ℝ)^2+S.card*h/(p:ℝ)^g := by
  apply (Anchor.rescaled_family_bound prime hv S c le valid).trans
  rw [div_eq_mul_inv]
  gcongr
  exact regular_root hp.out.pos good

#print axioms exceptional_eq
#print axioms regular_root
#print axioms regular_overlap
#print axioms regular_family
end
end Erdos478.AnchorQuotients
