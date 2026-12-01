import Erdos722OnePencilFalsePositives

/-! A permutation outside the projective semilinear group can pass at most
one pole, even if the subfield used is chosen separately at every pole. -/
namespace Erdos722.SublinePencils
open OnePoint Finset HoleGeometry
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

theorem semi_sends_all {u : Equiv.Perm (OnePoint K)} (hs : projectiveSemilinear u)
    (E : Subfield K) [Fintype E] (t : OnePoint K) : sendsPencil E u t := by
  obtain ⟨g,e,he⟩ := hs
  have rep : u=(fieldLift e).trans (MulAction.toPerm g) := Equiv.ext he
  rw [rep]
  exact sends_trans (sends_field E e t) (sends_projective E g _)

theorem isolated_pencil {u : Equiv.Perm (OnePoint K)} (hu : ¬projectiveSemilinear u)
    (E F : Subfield K) [Fintype E] [Fintype F] (ep : E≠⊤) (fp : F≠⊤)
    (ec : 2<Fintype.card E) (fc : 2<Fintype.card F) {t s : OnePoint K}
    (ht : sendsPencil E u t) (hs : sendsPencil F u s) : t=s := by
  by_contra ne
  exact hu ((two_pencils_iff E F ep fp ec fc ne u).mp ⟨ht,hs⟩)

omit [DecidableEq K] in
theorem proper_degree {E : Subfield K} (ep : E≠⊤) : 1<Module.finrank E K := by
  by_contra! h
  have pos : 0<Module.finrank E K := Module.finrank_pos
  have eq : Module.finrank E K=1 := by omega
  apply ep
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' (K:=E) (1:K) one_ne_zero).mp eq x
  change (c:K)*1=x at hc
  rw [mul_one] at hc
  exact hc ▸ c.property

theorem proper_pencil_has_exception (E : Subfield K) [Fintype E] (ep : E≠⊤) (ec : 2<Fintype.card E)
    (t : OnePoint K) : ∃ u : Equiv.Perm (OnePoint K),sendsPencil E u t ∧ ¬projectiveSemilinear u := by
  obtain ⟨p,hp⟩ := CharP.exists K
  have : CharP K p := hp
  obtain ⟨e,hp',size⟩ := FiniteField.card (K:=E) p
  have : Fact p.Prime := ⟨hp'⟩
  let m := Module.finrank E K-1
  have gt := proper_degree ep
  have dim : Module.finrank E K=m+1 := by dsimp [m];omega
  obtain ⟨s,ne⟩ : ∃ s : OnePoint K,s≠t := by
    cases t with
    | infty => exact ⟨↑(0:K),coe_ne_infty _⟩
    | coe x => exact ⟨∞,infty_ne_coe _⟩
  obtain ⟨u,ut,us⟩ := exists_false_positive p E E ep ep ec ec (m:=m) (by dsimp [m];omega) size dim ne.symm
  exact ⟨u,ut,fun h ↦ us (semi_sends_all h E s)⟩

#print axioms semi_sends_all
#print axioms isolated_pencil
#print axioms proper_degree
#print axioms proper_pencil_has_exception
end Erdos722.SublinePencils
