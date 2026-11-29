import Erdos478DenseReducedFractions
import Erdos478RationalAnchorFloors

/-! # An explicit dense family of rational factorial starts below the midpoint -/
namespace Erdos478.AnchorQuotients
open Finset
open scoped Classical
noncomputable section

private theorem odd_val (j : ℕ) : (2*(2*j+1)).factorization 2=1 := by
  rw [Nat.factorization_mul (by decide) (by omega),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (show ¬2∣2*j+1 by omega),add_zero]
  exact Nat.prime_two.factorization_self

def oddAnchor {p n : ℕ} [Fact p.Prime] (hp : 4*n<p) (z : orderedFractions n) : Anchor 2 1 p := by
  let i := z.val.1
  let j := z.val.2
  have primitive := (mem_filter.mp z.prop).1
  have ij := (mem_filter.mp z.prop).2
  have box := (mem_filter.mp primitive).1
  have red := (mem_filter.mp primitive).2
  have lt : j<n := mem_range.mp (mem_product.mp box).2
  have cmp : i≤j := ij
  have cop : (2*i+1).Coprime (2*(2*j+1)) := (Nat.coprime_two_right.mpr ⟨i,by omega⟩).mul_right red
  let A := Anchor.ofFraction (p:=p) (2*i+1) (2*(2*j+1)) (by omega) (by omega) (by omega) cop 2
  exact ⟨A.q,A.t,A.s,A.fraction_pos,A.proper,A.base_lt,A.start_pos,A.start_lt,A.reduced,odd_val j,A.pivot⟩

theorem oddAnchor_q {p n : ℕ} [Fact p.Prime] (hp : 4*n<p) (z : orderedFractions n) :
    (oddAnchor hp z).q=2*(2*z.val.2+1) := rfl

theorem oddAnchor_s {p n : ℕ} [Fact p.Prime] (hp : 4*n<p) (z : orderedFractions n) :
    (oddAnchor hp z).s=(2*z.val.1+1)*p/(2*(2*z.val.2+1)) := rfl

private theorem floor_strict {p q : ℕ} (hq : 0<q) (le : q≤p) : StrictMono (fun m : ℕ => m*p/q) := by
  apply strictMono_nat_of_lt_succ
  intro m
  apply (Nat.le_div_iff_mul_le hq).mpr
  have h := Nat.div_mul_le_self (m*p) q
  rw [Nat.succ_mul,Nat.succ_mul]
  omega

theorem oddAnchor_injective {p n : ℕ} [Fact p.Prime] (hp : 4*n<p) : Function.Injective (oddAnchor hp) := by
  intro x y eq
  have q := congrArg Anchor.q eq
  have s := congrArg Anchor.s eq
  simp only [oddAnchor_q] at q
  simp only [oddAnchor_s] at s
  have j : x.val.2=y.val.2 := by omega
  rw [j] at s
  have pcap := (oddAnchor hp y).base_lt.le
  rw [oddAnchor_q] at pcap
  have i := (floor_strict (by omega) pcap).injective s
  exact Subtype.ext (Prod.ext (by omega) j)

def oddCentres {p n : ℕ} [Fact p.Prime] (hp : 4*n<p) := (orderedFractions n).attach.image (oddAnchor hp)

theorem oddCentres_count {p n : ℕ} [Fact p.Prime] (hp : 4*n<p) :
    n^2≤36*(oddCentres hp).card := by
  simpa only [oddCentres,card_image_of_injective _ (oddAnchor_injective hp),card_attach] using ordered_fraction_count n

theorem oddCentres_range {p n : ℕ} [Fact p.Prime] (hp : 4*n<p) {A : Anchor 2 1 p} (m : A∈oddCentres hp) :
    A.q≤4*n ∧ 2*A.s≤p := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp m
  obtain ⟨primitive,ij⟩ := mem_filter.mp z.prop
  have lt := mem_range.mp (mem_product.mp (mem_filter.mp primitive).1).2
  rw [oddAnchor_q,oddAnchor_s]
  refine ⟨by omega,?_⟩
  let m := 2*z.val.1+1
  let d := 2*z.val.2+1
  have md : m≤d := by dsimp [m,d];omega
  have cap := (Nat.div_mul_le_self (m*p) (2*d)).trans (Nat.mul_le_mul_right p md)
  change 2*(m*p/(2*d))≤p
  have fin : (2*(m*p/(2*d)))*d≤p*d := by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using cap
  exact Nat.le_of_mul_le_mul_right fin (by dsimp [d];omega)

#print axioms oddAnchor_injective
#print axioms oddCentres_count
#print axioms oddCentres_range
end
end Erdos478.AnchorQuotients
