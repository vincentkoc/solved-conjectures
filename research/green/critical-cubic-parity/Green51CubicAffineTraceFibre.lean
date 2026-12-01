import Green51RandomCubicCoverageWindow

/-! # relating affine trace fibres to omissions at the critical dimension -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51PowerSubspaceCovers Green51PowerOrbitOptima
open Green51CubicRelationRanks Green51FrobeniusCubicOrbit Green51EvenRelationCovers
open scoped Classical

namespace Green51CriticalCubicParity

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I]

theorem coordinate (u b : I → K) (s y : K) (i : I) :
    modelMap u b (s,y) i = Algebra.trace F K ((b i/u i)*s+y/u i) := by
  change Algebra.trace F K ((b i/u i)*s) + Algebra.trace F K ((y+0*0+0*0^2)/u i) = _
  simp [map_add]

theorem omission_model {m : ℕ} (hm : 2 ≤ m) (card : Fintype.card K = 2^m)
    (u b z : I → K) (nu : ∀ i,u i ≠ 0) (e : ℕ) :
    ¬ Covers u b z e ↔ ∃ p : K×K,p.1 ∈ orbit K (2^(e+m)-3) ∧
      modelMap u b p = -parityVector K I := by
  rw [Green51RandomCubicWindow.omission hm card u b z nu e]
  constructor
  · rintro ⟨s,ins,y,good⟩
    exact ⟨(s,y),ins,funext fun i => (coordinate u b s y i).trans (good i)⟩
  · rintro ⟨⟨s,y⟩,ins,eq⟩
    exact ⟨s,ins,y,fun i => (coordinate u b s y i).symm.trans (congrFun eq i)⟩

theorem even_sufficient {m : ℕ} (hm : 2 ≤ m) (dim : Module.finrank F K = m) (ev : Even m)
    (u b z : I → K) (nu : ∀ i,u i ≠ 0) (e : ℕ) (S : Finset I) (odd : Odd S.card)
    (ru : (∑ i ∈ S,(u i)⁻¹)=0) (rb : (∑ i ∈ S,b i/u i)=0) : Covers u b z e := by
  by_contra miss
  have card : Fintype.card K = 2^m := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim]
  obtain ⟨p,_,eq⟩ := (omission_model hm card u b z nu e).mp miss
  rw [even_target dim ev] at eq
  have one := (image_relations u b (fun _ => (1:F))).mp ⟨p,eq⟩ S ru rb
  have castZero : (S.card:F)=0 := by simpa using one
  have dv : 2 ∣ S.card := (ZMod.natCast_eq_zero_iff S.card 2).mp castZero
  exact odd.not_two_dvd_nat dv

theorem full_orbit {m : ℕ} (hm : 2 ≤ m) (card : Fintype.card K = 2^m)
    (u b z : I → K) (nu : ∀ i,u i ≠ 0) (e : ℕ)
    (full : ∀ s : K,s ≠ 0 ↔ s ∈ orbit K (2^(e+m)-3)) :
    Covers u b z e ↔ ∀ p : K×K,modelMap u b p = -parityVector K I → p.1=0 := by
  have miss := omission_model hm card u b z nu e
  constructor
  · intro covered p eq
    by_contra nz
    exact (miss.mpr ⟨p,(full _).mp nz,eq⟩) covered
  · intro test
    by_contra failure
    obtain ⟨p,ins,eq⟩ := miss.mp failure
    exact ((full _).mpr ins) (test p eq)

end Green51CriticalCubicParity

#print axioms Green51CriticalCubicParity.coordinate
#print axioms Green51CriticalCubicParity.omission_model
#print axioms Green51CriticalCubicParity.even_sufficient
#print axioms Green51CriticalCubicParity.full_orbit
