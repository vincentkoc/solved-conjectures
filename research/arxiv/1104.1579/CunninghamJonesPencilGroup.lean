import CunninghamJonesAffinePlaces
import CunninghamJonesToricMonodromy
import CunninghamJonesSplittingGroupOrder

/-! Individual Jones pencils have full symmetric group at every nonzero rational-parameter scale. -/
namespace CunninghamChain.JonesJointFields
open Polynomial JonesMonodromy MulAction
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

omit [IsAlgClosed K] [CharZero K] in
theorem pencil_as_cover (p : K[X]) (b s : K) :
    pencil p b s=coveredFibre p b s⁻¹ 1 := by
  simp [pencil,coveredFibre,coverPolynomial,parameter,RatFunc.algebraMap_X,RatFunc.algebraMap_C,
    RatFunc.algebraMap_eq_C,add_comm]

omit [IsAlgClosed K] in
theorem geom_pencil_shape {n : ℕ} (hn : 1<n) {b s : K} (ns : s≠0) :
    let f := pencil (geom K n) b s
    f.Monic ∧ f.Separable ∧ f.natDegree=n := by
  let p := geom K n
  have sh := geom_shape (K:=K) n
  have pos : 0<p.natDegree := by rw [show p.natDegree=n from sh.2];omega
  have mg := map_generic_to_cover pos b s⁻¹ (inv_ne_zero ns) (by decide : 0<1)
  rw [←pencil_as_cover] at mg
  have mf := genericFibre_minpoly sh.1 pos
  have g := genericFibre_shape sh.1 pos
  have integ : IsIntegral (baseField p) (RatFunc.X : RatFunc K) := by
    by_contra no
    exact g.1.ne_zero (mf.trans (minpoly.eq_zero no))
  have sep : (genericFibre p).Separable := mf ▸ (minpoly.irreducible integ).separable
  refine ⟨mg ▸ g.1.map _,mg ▸ sep.map,?_⟩
  change (pencil p b s).natDegree=n
  rw [←mg,natDegree_map,g.2,sh.2]

theorem geom_pencil_rank {n : ℕ} (hn : 1<n) {b s : K} (ns : s≠0)
    (regular : (geom K n-C b).Separable) :
    Module.finrank (RatFunc K) (pencil (geom K n) b s).SplittingField=n.factorial := by
  rw [pencil_as_cover,regular_power_cover_degree (geom_shape n).1
    (by rw [(geom_shape n).2];omega) regular (inv_ne_zero ns) (by decide)]
  exact (jones_geometric_symmetric hn).2

theorem geom_pencil_symmetric {n : ℕ} (hn : 1<n) {b s : K} (ns : s≠0)
    (regular : (geom K n-C b).Separable) :
    let f := pencil (geom K n) b s
    Function.Bijective (toPermHom f.Gal (f.rootSet f.SplittingField)) := by
  obtain ⟨_,sep,deg⟩ := geom_pencil_shape hn (b:=b) ns
  exact symmetric_of_splitting_degree sep ((geom_pencil_rank hn ns regular).trans (congrArg Nat.factorial deg.symm))

#print axioms geom_pencil_shape
#print axioms geom_pencil_rank
#print axioms geom_pencil_symmetric
end
end CunninghamChain.JonesJointFields
