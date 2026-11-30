import Erdos722IsolatedMarkDiscrepancy
import Erdos722MaximalPackingExtension
import Erdos722TwoBlockHitBound
import Erdos722TransportedRefinements

/-! The conflict graph of k-sets and point-permutation averaging on an
arbitrary prescribed partial Steiner system. -/
namespace Erdos722.UnavoidableOverlap
open Finset Equiv BlockRefinements CriticalOrbitPacking
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X] [Fintype X]

def rankConflict (r : ℕ) (A B : Finset X) : Prop := r≤(A∩B).card

omit [Fintype X] in
theorem target_degree {r : ℕ} (D : Finset (Finset X)) (good : compatible (rankConflict r) D) (Y : Finset X) :
    (D.filter fun A => rankConflict r A Y).card≤Y.card.choose r := by
  let T := D.filter fun A => rankConflict r A Y
  have existsR (A : Finset X) (h : A∈T) : ∃ U⊆A∩Y,U.card=r := exists_subset_card_eq (mem_filter.mp h).2
  let u (A : Finset X) := if h : A∈T then (existsR A h).choose else ∅
  have spec (A : Finset X) (h : A∈T) : u A⊆A∩Y ∧ (u A).card=r := by
    simpa only [u,dif_pos h] using (existsR A h).choose_spec
  rw [←card_powersetCard]
  apply card_le_card_of_injOn u
  · intro A hA
    exact mem_powersetCard.mpr ⟨(spec A hA).1.trans inter_subset_right,(spec A hA).2⟩
  · intro A hA B hB eq
    by_contra ne
    apply good A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 ne
    have sb : u A⊆A∩B := subset_inter ((spec A hA).1.trans inter_subset_left)
      (eq ▸ (spec B hB).1.trans inter_subset_left)
    change r≤(A∩B).card
    rw [←(spec A hA).2]
    exact card_le_card sb

omit [Fintype X] in
theorem transported_packing {D : Finset (Finset X)} {r k : ℕ} (g : Perm X) (h : packing r k D) :
    packing r k (transport g.toEmbedding D) := by
  constructor
  · intro A ha
    obtain ⟨B,hB,rfl⟩ := mem_transport.mp ha
    simpa using h.1 B hB
  · intro A ha B hb ne
    obtain ⟨U,hU,rfl⟩ := mem_transport.mp ha
    obtain ⟨V,hV,rfl⟩ := mem_transport.mp hb
    simpa only [←map_inter,card_map] using h.2 U hU V hV (fun eq => ne (congrArg (map g.toEmbedding) eq))

omit [Fintype X] in
theorem overlap_source_card (E D : Finset (Finset X)) (g : Perm X) :
    (E∩transport g.toEmbedding D).card=(D.filter (fun A => A.map g.toEmbedding∈E)).card := by
  have eq : E∩transport g.toEmbedding D=transport g.toEmbedding (D.filter (fun A => A.map g.toEmbedding∈E)) := by
    ext A
    constructor
    · intro ha
      obtain ⟨e,t⟩ := mem_inter.mp ha
      obtain ⟨B,hB,rfl⟩ := mem_transport.mp t
      exact mem_transport.mpr ⟨B,mem_filter.mpr ⟨hB,e⟩,rfl⟩
    · intro ha
      obtain ⟨B,hB,rfl⟩ := mem_transport.mp ha
      obtain ⟨inD,inE⟩ := mem_filter.mp hB
      exact mem_inter.mpr ⟨inE,mem_transport.mpr ⟨B,inD,rfl⟩⟩
  rw [eq,card_transport]

theorem overlap_total (E D : Finset (Finset X)) {k : ℕ} (uE : ∀ A∈E,A.card=k) (uD : ∀ A∈D,A.card=k) :
    (Fintype.card X).choose k*(∑ g : Perm X,(E∩transport g.toEmbedding D).card)=
      Fintype.card (Perm X)*D.card*E.card := by
  have line (g : Perm X) : (E∩transport g.toEmbedding D).card=∑ A∈D,if A.map g.toEmbedding∈E then 1 else 0 := by
    rw [overlap_source_card,←sum_filter];simp
  simp_rw [line]
  rw [sum_comm,mul_sum]
  calc
    _=∑ A∈D,Fintype.card (Perm X)*E.card := by
      apply sum_congr rfl
      intro A hA
      rw [←sum_filter]
      simpa [blockHit] using blockHit_count E uE (uD A hA)
    _=_ := by simp;ring

theorem prescribed_finite_barrier {D : Finset (Finset X)} {r k : ℕ} (p : packing r k D)
    {q δ : ℝ} (lo : 0≤q) (hi : q≤1) (pd : 0<δ) (half : δ≤1/2) (dp : 0<D.card)
    (small : q*(Fintype.card X).choose k*k.choose r≤δ*D.card/2)
    (room : 2*((Fintype.card X).factorial:ℝ)*Real.exp (-δ^2*(q*D.card))<1/2) :
    ∃ E : Finset (Finset X),packing r k E ∧ ∀ g : Perm X,
      (1-3*δ)*(q*D.card)<((E∩transport g.toEmbedding D).card:ℝ) ∧
      ((E∩transport g.toEmbedding D).card:ℝ)<(1+3*δ)*(q*D.card) := by
  let V := (univ : Finset X).powersetCard k
  let T (g : Perm X) := transport g.toEmbedding D
  have good (g : Perm X) : packing r k (T g) := transported_packing g p
  have compat (g : Perm X) : compatible (rankConflict r) (T g) := fun A ha B hb ne => ((good g).2 A ha B hb ne).not_ge
  have sub (g : Perm X) : T g⊆V := fun A ha => mem_powersetCard.mpr ⟨subset_univ _,(good g).1 A ha⟩
  have deg (g : Perm X) (Y : Finset X) (hY : Y∈V) : ((T g).filter fun A => rankConflict r A Y).card≤k.choose r := by
    simpa only [(mem_powersetCard.mp hY).2] using target_degree (T g) (compat g) Y
  obtain ⟨E,hE,ok,apart⟩ := simultaneous_marking V T sub (fun g => card_transport _ D) compat deg lo hi pd half dp
    (by simpa [V] using small) (by simpa only [Fintype.card_perm] using room)
  exact ⟨E,⟨fun A ha => (mem_powersetCard.mp (hE ha)).2,fun A ha B hb ne => lt_of_not_ge (ok A ha B hb ne)⟩,apart⟩

#print axioms target_degree
#print axioms overlap_source_card
#print axioms overlap_total
#print axioms prescribed_finite_barrier
end
end Erdos722.UnavoidableOverlap
