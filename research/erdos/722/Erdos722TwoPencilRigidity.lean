import Erdos722NormalizedPencilPair

/-! Two prescribed pencils of finite subfield sublines, even of different
orders, already recognize precisely the projective semilinear group. The
all-pencils characterization is classical (Halevi and Kaplan, Thm. 2.14). -/
namespace Erdos722.SublinePencils
open OnePoint Finset Matrix HoleGeometry
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

theorem third_of_card {V : Type*} [Fintype V] (hV : 2<Fintype.card V) (t s : V) :
    ∃ z : V,z≠t ∧ z≠s := by
  classical
  by_contra! h
  have sub : (univ : Finset V)⊆{t,s} := by
    intro x _
    by_cases ht : x=t
    · simp [ht]
    · simp [h x ht]
  have bound := card_le_card sub
  rw [card_univ] at bound
  have pair := card_insert_le t ({s} : Finset V)
  rw [card_singleton] at pair
  omega

theorem two_pencils_iff (E F : Subfield K) [Fintype E] [Fintype F]
    (ep : E≠⊤) (fp : F≠⊤) (ec : 2<Fintype.card E) (fc : 2<Fintype.card F)
    {t s : OnePoint K} (ts : t≠s) (u : Equiv.Perm (OnePoint K)) :
    sendsPencil E u t ∧ sendsPencil F u s ↔
      ∃ (g : GL (Fin 2) K) (e : K ≃+* K),∀ p,u p=g • fieldLift e p := by
  constructor
  · rintro ⟨ut,us⟩
    have ambient : 2<Fintype.card (OnePoint K) := by
      rw [show Fintype.card (OnePoint K)=Fintype.card K+1 from Fintype.card_option]
      have := Fintype.one_lt_card (α:=K)
      omega
    obtain ⟨z,zt,zs⟩ := third_of_card ambient t s
    obtain ⟨a,ai,az,ao⟩ := Sublines.exists_frame ts zt.symm zs.symm
    obtain ⟨b,bi,bz,bo⟩ := Sublines.exists_frame (u.injective.ne ts) (u.injective.ne zt.symm) (u.injective.ne zs.symm)
    let v := ((MulAction.toPerm a).trans u).trans (MulAction.toPerm b⁻¹)
    have fixed (p : OnePoint K) (hb : b • p=u (a • p)) : v p=p := by
      change b⁻¹ • u (a • p)=p
      rw [←hb,inv_smul_smul]
    have transport (L : Subfield K) [Fintype L] (p : OnePoint K) (hp : sendsPencil L u (a • p)) :
        sendsPencil L v p :=
      sends_trans (sends_trans (sends_projective L a p) hp) (sends_projective L b⁻¹ _)
    obtain ⟨c,c0,c1⟩ := third_of_card ec 0 1
    obtain ⟨d,d0,d1⟩ := third_of_card fc 0 1
    obtain ⟨e,he⟩ := normalized_pencil_pair E F ep fp c c0 c1 d d0 d1
      (fixed _ (ai ▸ bi)) (fixed _ (az ▸ bz)) (fixed _ (ao ▸ bo))
      (transport E ∞ (ai ▸ ut)) (transport F (↑(0:K)) (az ▸ us))
    refine ⟨b*((a⁻¹).map e.toRingHom),e,fun p ↦ ?_⟩
    have hh := congrArg (fun w : Equiv.Perm (OnePoint K) ↦ w (a⁻¹ • p)) he
    change b⁻¹ • u (a • a⁻¹ • p)=fieldLift e (a⁻¹ • p) at hh
    rw [smul_inv_smul,fieldLift_smul] at hh
    simpa only [mul_smul] using inv_smul_eq_iff.mp hh
  · rintro ⟨g,e,h⟩
    have rep : u=(fieldLift e).trans (MulAction.toPerm g) := Equiv.ext h
    rw [rep]
    exact ⟨sends_trans (sends_field E e t) (sends_projective E g _),
      sends_trans (sends_field F e s) (sends_projective F g _)⟩

#print axioms third_of_card
#print axioms two_pencils_iff
end Erdos722.SublinePencils
