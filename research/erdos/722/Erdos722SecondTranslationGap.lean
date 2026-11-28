import Erdos722CommonHyperplanePair
import Erdos722DifferentHyperplanePair

/-! # Exponential suppression of a second nonidentity translation -/
namespace Erdos722.PathTransport
open Finset QuadCompletion QuadSwitch FourPoint BinaryFlats
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

/-- Uniform over the matching and every ordered pair of distinct nonzero translations. -/
theorem joint_mass_gap {q : ℕ} (hq : 2≤q) (M : Matching (Cube (q+1))) {t u : Cube (q+1) → Fibre}
    (ht : t≠0) (hu : u≠0) (diff : t≠u) :
    2^(blockNumber (2^(q+1))/32)*pairCount M t u≤planeMass q := by
  by_cases pos : 0<pairCount M t u
  · have pt := pos.trans_le (pair_le_fixed M t u)
    have pu := pos.trans_le ((pair_comm M t u).le.trans (pair_le_fixed M u t))
    have ct := zero_closed_of_fixed pt
    have cu := zero_closed_of_fixed pu
    have small (v : Cube (q+1) → Fibre) (closed : Closed (zeroSites v))
        (sz : 4*(zeroSites v).card≤2^(q+1)) :
        2^(blockNumber (2^(q+1))/32)*fixedCount M v≤planeMass q := by
      rw [fixed_count_zero_set,flat_mass closed]
      exact small_mass_gap hq closed sz
    rcases zero_dichotomy ht ct with st|st
    · rcases zero_dichotomy hu cu with su|su
      · by_cases common : zeroSites t=zeroSites u
        · exact same_plane_pair M t u diff common st
        · exact distinct_plane_pair hq M t u ct cu st su common
      · rw [pair_comm M t u]
        exact (Nat.mul_le_mul_left _ (pair_le_fixed M u t)).trans (small _ cu su)
    · exact (Nat.mul_le_mul_left _ (pair_le_fixed M t u)).trans (small _ ct st)
  · simp [Nat.eq_zero_of_not_pos pos]

/-- Total ordered incidence of two distinct nonidentity automorphisms. -/
def pairMass {d : ℕ} (M : Matching (Cube d)) :=
  ∑ t : Cube d → Fibre, ∑ u : Cube d → Fibre, if t≠0 ∧ u≠0 ∧ t≠u then pairCount M t u else 0

theorem joint_mass_total {q : ℕ} (hq : 2≤q) (M : Matching (Cube (q+1))) :
    2^(blockNumber (2^(q+1))/32)*pairMass M ≤ 16^(2^(q+1))*planeMass q := by
  let n := 2^(q+1)
  let H := planeMass q
  let G := Cube (q+1) → Fibre
  have cap (t u : G) : 2^(blockNumber n/32)*(if t≠0 ∧ u≠0 ∧ t≠u then pairCount M t u else 0)≤H := by
    split
    · rename_i h;exact joint_mass_gap hq M h.1 h.2.1 h.2.2
    · simp
  have card : Fintype.card G=4^n := by simp [G,n,Fibre,Cube]
  unfold pairMass
  rw [mul_sum]
  calc
    _≤∑ _t : G, ∑ _u : G,H := by
      apply sum_le_sum
      intro t _
      rw [mul_sum]
      exact sum_le_sum (fun u _ => cap t u)
    _=16^n*H := by simp only [sum_const,card_univ,card,nsmul_eq_mul,Nat.cast_id];rw [←mul_assoc,←mul_pow];rfl

#print axioms joint_mass_gap
#print axioms pairMass
#print axioms joint_mass_total
end
end Erdos722.PathTransport
