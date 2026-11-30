import Green39CountingAffineCovers
import Green39ReflectedCentres

/-! # The least affine-image budget of a sample -/

open Finset Green39CountingAffineCovers Green39CyclicAffineCatalogue Green39CatalogueTails
open Green39SampledCentreMaps
open scoped Classical Pointwise

namespace Green39AffineCoverNumber

noncomputable local instance (priority := 2000) (p : ℕ) : DecidableEq (ZMod p) :=
  fun a b => Classical.propDecidable (a=b)

theorem zero_iff {p c : ℕ} [NeZero p] (A : Finset (ZMod p)) (s : Shape p c) :
    holes (transforms s) A=0 ↔ A+images (transforms s) A=univ := by
  simp [holes]

theorem monotone {p c d : ℕ} [NeZero p] (A : Finset (ZMod p)) (le : c≤d) :
    complete p c A → complete p d A := by
  classical
  rintro ⟨s,hit⟩
  let s' : Shape p d := fun i =>
    if h : i.val<c then s ⟨i,h⟩ else (1,0)
  refine ⟨s',(zero_iff A s').mpr ?_⟩
  have included : images (transforms s) A ⊆ images (transforms s') A := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    apply mem_biUnion.mpr
    refine ⟨i.castLE le,mem_univ _,?_⟩
    simpa [transforms,s',i.isLt] using hi
  apply eq_univ_of_forall
  intro x
  have h : x∈A+images (transforms s) A := by rw [(zero_iff A s).mp hit];exact mem_univ _
  obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp h
  exact mem_add.mpr ⟨a,ha,b,included hb,eq⟩

theorem nonempty_full {p : ℕ} [NeZero p] {A : Finset (ZMod p)} (hA : A.Nonempty) :
    complete p p A := by
  obtain ⟨a,ha⟩ := hA
  let v : Fin p → ZMod p := ZMod.finEquiv p
  refine ⟨Green39ReflectedCentres.shapes v,(zero_iff _ _).mpr ?_⟩
  apply eq_univ_of_forall
  intro x
  apply (Green39ReflectedCentres.cover_iff _ _ _).mpr
  refine ⟨(ZMod.finEquiv p).symm x,?_⟩
  simp only [v,RingEquiv.apply_symm_apply,sub_self]
  exact mem_sub.mpr ⟨a,ha,a,ha,sub_self _⟩

/-- The least budget whenever a cover exists, and zero when the family is empty. -/
noncomputable def number (p : ℕ) [NeZero p] (A : Finset (ZMod p)) : ℕ :=
  if h : ∃ c, complete p c A then Nat.find h else 0

theorem bounds {p l u : ℕ} [NeZero p] (A : Finset (ZMod p))
    (small : ¬complete p l A) (big : complete p u A) :
    l < number p A ∧ number p A ≤ u := by
  have ex : ∃ c, complete p c A := ⟨u,big⟩
  rw [number,dif_pos ex]
  exact ⟨lt_of_not_ge (fun le => small (monotone A le (Nat.find_spec ex))),Nat.find_min' ex big⟩

#print axioms zero_iff
#print axioms nonempty_full
#print axioms bounds

end Green39AffineCoverNumber
