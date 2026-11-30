import MinModulusDoublingHole
import MinModulusCyclicHoleCount
/-! A quantitative linear deficit above the occupied order-three coset bound. -/
noncomputable section
open Finset
namespace Arxiv.«2607.08366».SubgroupPacking
variable {N : ℕ} [NeZero N]
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K] [IsAddCyclic K]

theorem linear_deficit {A : Finset (G N)} (v : IsValidMod A) (ha : 0∈A)
    {d : G N} (da : d∈A) (order : addOrderOf d=3) (φ : G N →+ K)
    (hd : φ d=0) (three : kernelSize φ=3) :
    (A.card-2)+6*2^(A.card-2) ≤ 5+6*Fintype.card K := by
  classical
  let E := exterior A {d}
  let U := E.powerset.image (fun t => φ (subsetSum t))
  let P := E.image φ
  have dn : d≠0 := by rintro rfl;simp at order
  have sub : ({d} : Finset (G N))⊆A.erase 0 := singleton_subset_iff.mpr (mem_erase.mpr ⟨dn,da⟩)
  have dense : kernelSize φ<2*2^({d} : Finset (G N)).card := by simp [three]
  have inj : Set.InjOn (fun t => φ (subsetSum t)) (E.powerset : Set (Finset (G N))) := by
    intro s hs t ht h
    exact congrArg Subtype.val (exterior_injective v ha sub φ (by simpa using hd) dense (a₁:=⟨s,hs⟩) (a₂:=⟨t,ht⟩) h)
  have cardU : U.card=2^E.card := (card_image_of_injOn inj).trans (card_powerset E)
  have single (x : G N) (hx : x∈E) : {x}∈E.powerset := mem_powerset.mpr (singleton_subset_iff.mpr hx)
  have cardP : P.card=E.card := by
    apply card_image_of_injOn
    intro x hx y hy eq
    exact Finset.singleton_inj.mp (inj (single x hx) (single y hy) (by simpa [subsetSum] using eq))
  have nonzero : 0∉P := by
    intro h
    obtain ⟨x,hx,eq⟩ := mem_image.mp h
    have bad : ({x} : Finset (G N))=∅ := inj (single x hx) (by simp) (by simpa [subsetSum] using eq)
    exact (singleton_ne_empty x) bad
  have equiv (y : K) : y∈U ↔ represented A d φ y := by simp [U,represented,E,mem_powerset]
  have hit (y : K) (hy : y∈P) (h3 : 3 • y≠0) (h4 : 4 • y≠0) : 2 • y∈Uᶜ ∨ 4 • y∈Uᶜ := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have xA : x∈A := mem_of_mem_erase (mem_sdiff.mp hx).1
    have hole := scalar_hole v ha da xA order φ hd three h3 h4
    by_cases two : 2 • φ x∈U
    · exact Or.inr (mem_compl.mpr (fun four => hole ⟨(equiv _).mp two,(equiv _).mp four⟩))
    · exact Or.inl (mem_compl.mpr two)
  have H := cyclic_hole_count P Uᶜ nonzero hit
  have count : E.card=A.card-2 := by
    change (A.erase 0 \ {d}).card=_
    rw [card_sdiff_of_subset sub,card_erase_of_mem ha,card_singleton]
    omega
  have le := U.card_le_univ
  rw [cardP,card_compl,cardU,count] at H
  rw [cardU,count] at le
  omega

#print axioms Arxiv.«2607.08366».SubgroupPacking.linear_deficit
end Arxiv.«2607.08366».SubgroupPacking
