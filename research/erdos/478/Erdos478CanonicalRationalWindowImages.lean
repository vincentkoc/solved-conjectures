import Erdos478UnionOfRationalWindows
import Erdos478RationalAnchorFloors
import Erdos478PowerQuotientWindows

/-! # Density-one simultaneous control of canonical factorial images at rational anchors -/
namespace Erdos478.AnchorQuotients
open Finset Filter Topology
open scoped Classical
noncomputable section

def indices {ℓ v p : ℕ} (S : Finset (Anchor ℓ v p)) (H : ℕ) : Finset ℕ :=
  S.biUnion (fun a => Icc a.s (a.s+H))

theorem indices_sub_host {ℓ v p : ℕ} {S : Finset (Anchor ℓ v p)} {H : ℕ}
    (valid : ∀ a∈S,a.s+H<p) : indices S H ⊆ Ico 1 p := by
  intro i hi
  obtain ⟨a,m,lo,up⟩ := by simpa [indices] using hi
  exact mem_Ico.mpr ⟨a.start_pos.trans_le lo,up.trans_lt (valid a m)⟩

theorem canonical_image_eq {ℓ v p : ℕ} (S : Finset (Anchor ℓ v p)) (H : ℕ) :
    (indices S H).image (fun i => i.factorial%p)=
      (S.biUnion (fun a => a.scaled H 1)).image ZMod.val := by
  ext n
  constructor
  · intro hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨a,m,lo,up⟩ := by simpa [indices] using hi
    refine mem_image.mpr ⟨(i.factorial:ZMod p),mem_biUnion.mpr ⟨a,m,Anchor.mem_scaled.mpr
      ⟨i-a.s,by omega,?_⟩⟩,ZMod.val_natCast ..⟩
    simp only [one_mul,show a.s+(i-a.s)=i by omega]
  · intro hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    obtain ⟨a,m,mem⟩ := mem_biUnion.mp hz
    obtain ⟨j,le,rfl⟩ := Anchor.mem_scaled.mp mem
    refine mem_image.mpr ⟨a.s+j,mem_biUnion.mpr ⟨a,m,mem_Icc.mpr ⟨by omega,by omega⟩⟩,?_⟩
    simp only [one_mul,ZMod.val_natCast]

theorem canonical_union {p : ℕ} [Fact p.Prime] {ℓ v Q H : ℕ} (prime : ℓ.Prime) (hv : 0<v)
    (good : ¬Hit 1 0 p Q H) (S : Finset (Anchor ℓ v p))
    (valid : ∀ a∈S,a.q≤Q ∧ a.s+H<p) :
    S.card*(H+1)≤((indices S H).image (fun i => i.factorial%p)).card+S.card.choose 2 ∧
      ((indices S H).image (fun i => i.factorial%p))⊆(Ico 1 p).image (fun i => i.factorial%p) := by
  constructor
  · rw [canonical_image_eq,card_image_of_injective _ (ZMod.val_injective p)]
    exact Anchor.scaled_union_at_good prime hv good S (fun _ => 1)
      fun a m => ⟨(valid a m).1,(valid a m).2,one_ne_zero⟩
  · exact image_subset_image (indices_sub_host (fun a m => (valid a m).2))

theorem anchor_count {p ℓ v Q : ℕ} [Fact p.Prime] (S : Finset (Anchor ℓ v p)) (bounded : ∀ a∈S,a.q≤Q) :
    S.card≤Q^2 := by
  classical
  let f (a : Anchor ℓ v p) := (a.q,a.t)
  have inj : Function.Injective f := by
    intro a b eq
    have q : a.q=b.q := congrArg Prod.fst eq
    have t : a.t=b.t := congrArg Prod.snd eq
    have coord : a.coord 0 1 (by decide)=b.coord 0 1 (by decide) := by
      apply Forward.ext
      · exact q
      · simpa only [Anchor.coord,mul_zero,add_zero] using t
      · rfl
    exact (Anchor.coord_injective _ _ coord).1
  have cover : S.image f⊆(Icc 1 Q) ×ˢ (Icc 1 Q) := by
    rintro _ m
    obtain ⟨a,ma,rfl⟩ := mem_image.mp m
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨a.fraction_pos.trans a.proper,bounded a ma⟩,
      mem_Icc.mpr ⟨a.fraction_pos,a.proper.le.trans (bounded a ma)⟩⟩
  simpa only [card_image_of_injective _ inj,card_product,Nat.card_Icc,Nat.add_sub_cancel,pow_two] using card_le_card cover

theorem twice_missing_le {p : ℕ} [Fact p.Prime] {ℓ v Q H : ℕ} (prime : ℓ.Prime) (hv : 0<v)
    (good : ¬Hit 1 0 p Q H) (S : Finset (Anchor ℓ v p)) (valid : ∀ a∈S,a.q≤Q ∧ a.s+H<p) :
    2*(S.card*(H+1)-((indices S H).image (fun i => i.factorial%p)).card)≤S.card*(Q^2-1) := by
  have bound := (canonical_union prime hv good S valid).1
  have count := anchor_count S (fun a m => (valid a m).1)
  have deficit : S.card*(H+1)-((indices S H).image (fun i => i.factorial%p)).card≤S.card.choose 2 := by omega
  apply (Nat.mul_le_mul_left 2 deficit).trans
  rw [Nat.choose_two_right]
  exact (by omega : 2*(S.card*(S.card-1)/2)≤S.card*(S.card-1)).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right count 1))

/-- The same exceptional primes work for every valuation class and every selected family.
The union is evaluated using the pinned natural-number residue convention. -/
theorem power_canonical_windows {α β : ℝ} (ha : 0≤α) (hb : 0≤β) (exp : 4*α+5*β<1) :
    ∃ Good : ℕ → Prop,
      Tendsto (fun X : ℕ => (((Nat.primesLE X).filter (fun p => ¬Good p)).card:ℝ)/X.primeCounting) atTop (𝓝 0) ∧
      ∀ p : ℕ, ∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
        Good p → ∀ {ℓ v : ℕ}, ℓ.Prime → 0<v → ∀ H≤powerWindow β p, ∀ S : Finset (Anchor ℓ v p),
          (∀ a∈S,a.q≤powerWindow α p ∧ a.s+H<p) →
          S.card*(H+1)≤((indices S H).image (fun i => i.factorial%p)).card+S.card.choose 2 := by
  let G (p : ℕ) := ¬Hit 1 0 p (powerWindow α p) (powerWindow β p)
  refine ⟨G,?_,?_⟩
  · simpa only [G,not_not,exceptional] using power_density ha hb exp
  · intro p hp
    let _ : Fact p.Prime := ⟨hp⟩
    intro good ℓ v prime hv H le S val
    apply (canonical_union prime hv _ S val).1
    rintro ⟨z,m,dvd⟩
    exact good ⟨z,pairs_mono (le_refl _) le m,dvd⟩

#print axioms canonical_image_eq
#print axioms anchor_count
#print axioms twice_missing_le
#print axioms canonical_union
#print axioms power_canonical_windows
end
end Erdos478.AnchorQuotients
