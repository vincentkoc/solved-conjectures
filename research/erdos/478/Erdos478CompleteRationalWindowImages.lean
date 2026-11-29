import Erdos478DisjointFareyWindows
import Erdos478SharpMixedAnchors

/-! # Near-injectivity on the union of all reduced rational factorial windows -/
namespace Erdos478.RisingOverlaps
open Finset AnchorQuotients Real Filter Topology
open scoped Classical
noncomputable section

/-- The original integer indices, directly from the reduced fractions m/q. -/
def fareyIntervals (p Q h : ℕ) : Finset ℕ :=
  (farey Q).biUnion fun x => Icc (x.2*p/x.1) (x.2*p/x.1+h)

theorem intervals_eq {p Q : ℕ} [Fact p.Prime] (qp : Q<p) (h : ℕ) :
    fareyIntervals p Q h=indices (allAnchors qp) h := by
  ext i
  constructor
  · intro mem
    obtain ⟨x,hx,hi⟩ := mem_biUnion.mp mem
    exact mem_biUnion.mpr ⟨fromFarey qp ⟨x,hx⟩,mem_image.mpr ⟨⟨x,hx⟩,mem_attach ..,rfl⟩,hi⟩
  · intro mem
    obtain ⟨a,ha,hi⟩ := mem_biUnion.mp mem
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact mem_biUnion.mpr ⟨x.val,x.prop,hi⟩

/-- One ordinary density-one set of primes gives an asymptotically full image on the actual
union of all the disjoint intervals. The host uses these same natural-number factorial residues. -/
theorem complete_farey_law {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (gap : 2*a<b) (exp : 4*a+5*b<1) :
    Tendsto (fun X : ℕ => (((Nat.primesLE X).filter (fun p => ¬Generic a b p)).card:ℝ)/X.primeCounting)
      atTop (𝓝 0) ∧ Tendsto (fun p : ℕ => (p:ℝ)^(2*a-b)) atTop (𝓝 0) ∧
    ∀ p : ℕ,p.Prime → 4≤p → Generic a b p →
      let Q := powerWindow a p
      let h := powerWindow b p
      let I := fareyIntervals p Q h
      I⊆Ico 1 p ∧ I.card=(∑ q∈Icc 2 Q,q.totient)*(h+1) ∧
        (I.card:ℝ)-((I.image (fun i => i.factorial%p)).card:ℝ)≤I.card*(p:ℝ)^(2*a-b) := by
  refine ⟨generic_density ha hb exp,share_decay gap,?_⟩
  intro p prime big good
  let _ : Fact p.Prime := ⟨prime⟩
  obtain ⟨qp,room⟩ := power_room hb exp prime
  have dis := power_separation hb exp big
  have size := full_index_card qp dis
  have bound := all_farey_share hb exp good
  dsimp only
  rw [intervals_eq qp, size]
  exact ⟨indices_sub_host (fun x hx => (allAnchors_valid qp room x hx).2),rfl,
    by simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using bound⟩

theorem sharp_every_large_prime {p : ℕ} [Fact p.Prime] (large : 2^40<p) :
    ∃ a b : Anchor 1 0 p,∃ c e : ZMod p,
      a.q=2 ∧ b.q=4 ∧ c≠0 ∧ e≠0 ∧ a.s+4<p ∧ b.s+4<p ∧
      (window a c 1 4 ∩ window b e 1 4).card=2 ∧ (a.scaled 4 c ∩ b.scaled 4 e).card=2 :=
  sharp_two_at_good (by omega) (no_hit_above_height (by decide) (by decide) (by exact large))

#print axioms complete_farey_law
#print axioms sharp_every_large_prime
end
end Erdos478.RisingOverlaps
