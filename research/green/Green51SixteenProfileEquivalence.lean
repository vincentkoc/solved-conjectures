import Green51SixteenRelationTypes
import Green51AffineCodeOrbits
import Green51AffineSubsetCounts

/-! # Physical affine equivalence at sixteen points -/

open Finset Green50Downsets Green51TenDimensions Green51AffineCodeOrbits Green51ColumnWeights
open scoped Classical
namespace Green51SixteenPhysical
local notation "F" => ZMod 2
local notation "V" => Cube 11

theorem equivalent_of_counts {A B : Finset V} (ca : A.card=16) (cb : B.card=16)
    (sa : ¬∃p,FlatAt A p) (sb : ¬∃p,FlatAt B p)
    (ha : (subsets A 10).card=(subsets B 10).card) (hb : (subsets A 12).card=(subsets B 12).card) :
    ∃(g : V ≃ₗ[F] V) (t : V), A.image (fun x => g x+t)=B := by
  obtain ⟨a,ar,_,pa⟩ := presentation ca sa
  obtain ⟨b,br,_,pb⟩ := presentation cb sb
  have codes : Equivalent (Green51SimplexSection.augmented a).ker (Green51SimplexSection.augmented b).ker := by
    rcases pa with ⟨a₁,a₂,A₀⟩|⟨a₁,a₂,A₁⟩|⟨a₁,a₂,A₂⟩ <;>
      rcases pb with ⟨b₁,b₂,B₀⟩|⟨b₁,b₂,B₁⟩|⟨b₁,b₂,B₂⟩
    all_goals first
      | exact same_signature (by decide : (10:ℕ)≠0) (Or.inl rfl) A₀ B₀
      | exact same_signature (by decide : (12:ℕ)≠0) (Or.inr (Or.inl rfl)) A₁ B₁
      | exact same_signature (by decide : (10:ℕ)≠0) (Or.inr (Or.inr ⟨rfl,rfl⟩)) A₂ B₂
      | omega
  obtain ⟨g,t,hit⟩ := (orbit_iff (0 : Fin 16) a b a.injective).mpr codes
  exact ⟨g,t,by simpa only [ar,br] using hit⟩

theorem equivalent_iff {A B : Finset V} (ca : A.card=16) (cb : B.card=16)
    (sa : ¬∃p,FlatAt A p) (sb : ¬∃p,FlatAt B p) :
    (∃(g : V ≃ₗ[F] V) (t : V),A.image (fun x => g x+t)=B) ↔
    (subsets A 10).card=(subsets B 10).card ∧ (subsets A 12).card=(subsets B 12).card := by
  constructor
  · rintro ⟨g,t,rfl⟩
    exact ⟨(affine_subset_count A g t 10 (by decide)).symm,
           (affine_subset_count A g t 12 (by decide)).symm⟩
  · rintro ⟨h,k⟩
    exact equivalent_of_counts ca cb sa sb h k

end Green51SixteenPhysical
#print axioms Green51SixteenPhysical.equivalent_iff
