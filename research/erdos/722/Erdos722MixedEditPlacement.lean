import Erdos722AffineColourEdits

/-! # Placing free directional constraints after the prescribed plane constraints -/
namespace Erdos722.DiagonalPeriods

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

structure FreeRequest (d : ℕ) where
  axis : Cube d
  nz : axis≠0
  test : Datum d → Prop
  table : ∀ B : Block d, axis∈directionsOf B → ∃ q : Quasigroup,∀ v,Period q (restriction B v) ↔ test v

def vectorRequest (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (x : Cube d) (nx : x≠0) :
    FreeRequest d where
  axis := x
  nz := nx
  test v := evalAt x v+evalAt 0 v=0
  table B hit := block_pair_table hd g u B hit nx

def colourRequest (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) {c : Fibre} (hc : c≠0)
    (x : Cube d) (nx : x≠0) : FreeRequest d where
  axis := x
  nz := nx
  test v := slope c v x=0
  table B hit := block_line_table hd g u B hit nx hc

theorem residual_placement {I J : Type*} [Fintype I] [Fintype J] (hd : 3≤d)
    (fixed : I → Block d) (F : J → FreeRequest d) (budget : Fintype.card I+Fintype.card J≤d) :
    ∃ B : J → Block d,Function.Injective B ∧ ∀ j,0∉(B j).val ∧ (F j).axis∈directionsOf (B j) ∧
      ∀ i,B j≠fixed i := by
  let taken := univ.image fixed
  let t (j : J) := available (F j).axis \ taken
  have n (j : J) : Fintype.card J≤(t j).card := by
    have sz : taken.card≤Fintype.card I := card_image_le.trans (by rw [card_univ])
    have rem := card_le_card_sdiff_add_card (s:=available (F j).axis) (t:=taken)
    have plenty := available_card hd (F j).nz
    change _≤(available (F j).axis \ taken).card
    omega
  have hall (s : Finset J) : s.card≤(s.biUnion t).card := by
    rcases s.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · simp
    · exact (card_le_univ s).trans ((n j).trans (card_le_card (subset_biUnion_of_mem t hj)))
  obtain ⟨B,inj,mem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  refine ⟨B,inj,fun j => ?_⟩
  obtain ⟨good,notTaken⟩ := mem_sdiff.mp (mem j)
  exact ⟨(mem_filter.mp good).2.1,(mem_filter.mp good).2.2,fun i eq => notTaken (eq ▸ mem_image_of_mem fixed (mem_univ i))⟩

theorem assemble {I J : Type*} [Fintype I] [Fintype J]
    (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (c e : Fibre) (U V : Submodule (ZMod 2) (Cube d))
    (fixed : I → Block d) (inj : Function.Injective fixed) (out : ∀ i,0∉(fixed i).val)
    (q : I → Quasigroup) (F : J → FreeRequest d) (budget : Fintype.card I+Fintype.card J≤d)
    (test : ∀ v, ((∀ i,Period (q i) (restriction (fixed i) v)) ∧ (∀ j,(F j).test v)) ↔ Flat c U v ∧ Flat e V v) :
    ∃ b : AllFillings d,(changed (cosets g u) b).card≤Fintype.card I+Fintype.card J ∧
        automorphisms (design d hd b)=slopeGroup g c U ⊓ slopeGroup g e V := by
  obtain ⟨B,ib,safe⟩ := residual_placement hd fixed F budget
  choose q' hit using (fun j => (F j).table (B j) (safe j).2.1)
  let place : I ⊕ J → Block d := Sum.elim fixed B
  have ip : Function.Injective place := by
    rintro (i|j) (k|l) eq
    · exact congrArg Sum.inl (inj eq)
    · exact ((safe l).2.2 i eq.symm).elim
    · exact ((safe j).2.2 k eq).elim
    · exact congrArg Sum.inr (ib eq)
  have free : ∀ i,0∉(place i).val := by
    rintro (i|j)
    · exact out i
    · exact (safe j).1
  have trace (v : Datum d) : (∀ i, Period (Sum.elim q q' i) (restriction (place i) v)) ↔ Flat c U v ∧ Flat e V v := by
    rw [←test,Sum.forall]
    simp only [place,Sum.elim_inl,Sum.elim_inr,hit]
  simpa only [Fintype.card_sum] using fill_tests hd g u place ip free (Sum.elim q q') c e U V trace

#print axioms residual_placement
#print axioms assemble
end
end Erdos722.DiagonalPeriods
