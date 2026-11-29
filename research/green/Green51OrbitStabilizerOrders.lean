import Green51OrbitPopulations
import Green51AffineMotionMass
import Green51FrameMass

/-! # Affine stabilizers in the four and three degree layers -/

open Finset Green50Downsets Green51SixteenSites Green51TenDimensions Green51SixteenOrbits
open Green51ElevenCone Green51FrameMass Green51FifteenModels
open scoped Classical
namespace Green51OrbitPopulations
local notation "V" => Cube 11
local notation "F" => ZMod 2

private theorem image_safe {A : Finset V} (nonempty : A.Nonempty) (s : ¬∃p,FlatAt A p)
    (g : V ≃ₗ[F] V) (t : V) : ¬∃p,FlatAt (A.image (fun y => g y+t)) p := by
  obtain ⟨x,hx⟩ := nonempty
  have good : x∈extensions (A.erase x) := mem_filter.mpr ⟨mem_univ _,notMem_erase _ _,by rwa [insert_erase hx]⟩
  have hit := (mem_extensions_image (A.erase x) g t x).mpr good
  have ok := (mem_filter.mp hit).2.2
  simpa only [←image_insert (f:=fun y : V => g y+t),insert_erase hx] using ok

theorem orbit_mass {n d : ℕ} (size : n=15 ∨ n=16) {A : Finset V} (mem : A∈layer n d) :
    (layer n d).card*Nat.card {g : Motion V // A.image (act g)=A}=1573079924978208093254925489963584716800 := by
  obtain ⟨⟨a,sa⟩,da⟩ := in_layer.mp mem
  have full (B : Finset V) : B∈layer n d ↔ ∃g : Motion V,A.image (act g)=B := by
    constructor
    · intro hb
      obtain ⟨⟨b,sb⟩,db⟩ := in_layer.mp hb
      have copy : AffineCopy A B := by
        rcases size with rfl|rfl
        · exact (Green51FifteenOrbits.degree_iff a b sa sb).mpr (da.trans db.symm)
        · exact (Green51SixteenOrbits.invariant_iff a b sa sb).mpr (da.trans db.symm)
      obtain ⟨g,t,eq⟩ := copy;exact ⟨(g,t),eq⟩
    · rintro ⟨⟨g,t⟩,rfl⟩
      have hne : A.Nonempty := card_pos.mp (by omega)
      exact in_layer.mpr ⟨⟨(card_image_of_injective _ (fun _ _ h => g.injective (add_right_cancel h))).trans a,
        image_safe hne sa g t⟩,(extension_count_image A g t).symm.trans da⟩
  let e : ↥(layer n d) ≃ {B : Finset V // ∃g : Motion V,A.image (act g)=B} := Equiv.subtypeEquivRight full
  have count : (layer n d).card=Nat.card {B : Finset V // ∃g : Motion V,A.image (act g)=B} := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr e
  rw [count,orbit_count,affine_group_order];decide +kernel

def sym15 : Fin 4 → ℕ := ![20643840,21504,31104,4608]
def sym16 : Fin 3 → ℕ := ![20160,3072,768]

theorem symmetries_fifteen {A : Finset V} (i : Fin 4) (h : A∈layer 15 (degree i)) :
    Nat.card {g : Motion V // A.image (act g)=A}=sym15 i := by
  have m := orbit_mass (Or.inl rfl) h
  rw [populations.2 i] at m
  exact Nat.eq_of_mul_eq_mul_left (show 0<totals15 i by fin_cases i <;> decide)
    (m.trans (show 1573079924978208093254925489963584716800=totals15 i*sym15 i by fin_cases i <;> decide))

theorem symmetries_sixteen {A : Finset V} (i : Fin 3) (h : A∈layer 16 (midDegree i)) :
    Nat.card {g : Motion V // A.image (act g)=A}=sym16 i := by
  have m := orbit_mass (Or.inr rfl) h
  rw [populations.1 i] at m
  exact Nat.eq_of_mul_eq_mul_left (show 0<totals16 i by fin_cases i <;> decide)
    (m.trans (show 1573079924978208093254925489963584716800=totals16 i*sym16 i by fin_cases i <;> decide))

end Green51OrbitPopulations
#print axioms Green51OrbitPopulations.symmetries_sixteen
