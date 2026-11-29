import Erdos722DiagonalPointGroupPlacement
import Erdos722PrescribedDirectionTables

/-! # Exact edit distances for constancy of the full fibre vector on a subspace -/
namespace Erdos722.DiagonalPeriods

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem colour_delta (c : Fibre) (v : Datum d) (x : Cube d) :
    dot c (evalAt x v+evalAt 0 v)=slope c v x := (dotHom c).map_add ..

theorem span_test (c : Fibre) (v : Datum d) (U : Submodule (ZMod 2) (Cube d))
    {T : Finset (Cube d)} (span : Submodule.span (ZMod 2) (T : Set (Cube d))=U) :
    Flat c U v ↔ ∀ i : T, slope c v i.val=0 := by
  rw [flat_iff,←span,Submodule.span_le]
  exact ⟨fun h i => h i.prop,fun h x hx => h ⟨x,hx⟩⟩

theorem paired_order {c e : Fibre} (hc : c≠0) (he : e≠0) (ne : c≠e) (g : Gauge d)
    (U V : Submodule (ZMod 2) (Cube d)) :
    Nat.card (slopeGroup g c U ⊓ slopeGroup g e V : Subgroup (Perm (Fin (4*2^d)))) =
      2^(2*(d+1)-(Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) V)) := by
  let L := pairedSlope c e U V
  let K := slopeGroup g c U ⊓ slopeGroup g e V
  let φ (v : L.ker) : K := ⟨pointMap g v.val,(paired_kernel g c e U V v.val).mp v.prop⟩
  have inj : Function.Injective φ := fun _ _ h => Subtype.ext (pointMap_injective g (congrArg Subtype.val h))
  have sur : Function.Surjective φ := by
    rintro ⟨p,hp⟩
    obtain ⟨v,_,rfl⟩ := hp.1
    exact ⟨⟨v,(paired_kernel ..).mpr hp⟩,rfl⟩
  rw [←Nat.card_congr (Equiv.ofBijective φ ⟨inj,sur⟩),Module.natCard_eq_pow_finrank (K:=ZMod 2)]
  have dimensions := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (paired_onto hc he ne U V),finrank_top,
    Module.finrank_prod,Subspace.dual_finrank_eq,Subspace.dual_finrank_eq] at dimensions
  have dom : Module.finrank (ZMod 2) (Datum d)=2*(d+1) := by
    simp [Datum,Fibre,Module.finrank_pi_fintype,Module.finrank_prod,Nat.mul_comm]
  rw [dom] at dimensions
  rw [show Module.finrank (ZMod 2) L.ker=2*(d+1)-(Module.finrank (ZMod 2) U+Module.finrank (ZMod 2) V) by omega]
  simp

theorem full_vector_distance (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    {c e : Fibre} (hc : c≠0) (he : e≠0) (ne : c≠e) (U : Submodule (ZMod 2) (Cube d)) :
    IsLeast {n : ℕ | ∃ b : AllFillings d,(changed (cosets g u) b).card=n ∧
      automorphisms (design d hd b)=slopeGroup g c U ⊓ slopeGroup g e U}
      (Module.finrank (ZMod 2) U) := by
  obtain ⟨T,sz,nz,span⟩ := generators U
  have cap : Fintype.card T≤d := by rw [Fintype.card_coe,sz];simpa [Cube] using U.finrank_le
  obtain ⟨B,inj,off⟩ := place_directions hd (fun i : T => i.val)
    (fun i h => nz (h ▸ i.prop)) cap
  have table (i : T) := block_pair_table hd g u (B i) (off i).2 (show i.val≠0 from fun h => nz (h ▸ i.prop))
  choose q check using table
  have eqv : ∀ w : Fibre,w=0 ↔ dot c w=0 ∧ dot e w=0 :=
    (show ∀ c e : Fibre,c≠0 → e≠0 → c≠e → ∀ w : Fibre,w=0 ↔ dot c w=0 ∧ dot e w=0 by decide +kernel) c e hc he ne
  have test (v : Datum d) : (∀ i,Period (q i) (restriction (B i) v)) ↔ Flat c U v ∧ Flat e U v := by
    simp only [check,eqv,colour_delta,forall_and,span_test c v U span,span_test e v U span]
  obtain ⟨b,lim,eq⟩ := fill_tests hd g u B inj (fun i => (off i).1) q c e U U test
  rw [Fintype.card_coe,sz] at lim
  have lower (a : AllFillings d) (hit : automorphisms (design d hd a)=slopeGroup g c U ⊓ slopeGroup g e U) :
      Module.finrank (ZMod 2) U≤(changed (cosets g u) a).card := by
    have sub : slopeGroup g c U ⊓ slopeGroup g e U≤automorphisms (design d hd (cosets g u)) :=
      fun p h => by obtain ⟨v,_,rfl⟩ := h.1;exact (centre_points hd g u _).mpr ⟨v,rfl⟩
    have double := paired_lower hd g u a hc he ne U U (by rw [hit,inf_eq_right.mpr sub])
    omega
  exact ⟨⟨b,lim.antisymm (lower b eq),eq⟩,fun _ ⟨a,ha,eq⟩ => ha ▸ lower a eq⟩

#print axioms full_vector_distance
#print axioms paired_order
end
end Erdos722.DiagonalPeriods
