import Green51WordAction
import Green51AffineCodeOrbits

/-! # Site permutations preserving all affine relations -/
open Finset Green50Downsets Green50Sharp Green51SimplexSection Green51SiteStabilizer
namespace Green51NineteenSymmetry
local notation "V" => Cube 12
local notation "F" => ZMod 2

theorem symmetry_iff {n : ℕ} (o : Fin n) (s : Fin n → V) (σ : Equiv.Perm (Fin n)) :
    σ∈group s ↔ ∀ z : Cube n,augmented s z=0 ↔ augmented s (fun i => z (σ.symm i))=0 := by
  constructor
  · intro member z
    let g : group s := ⟨σ,member⟩
    constructor
    · intro h
      exact (wordAction s g ⟨z,h⟩).property
    · intro h
      have back := (wordAction s g⁻¹ ⟨(fun i => z (σ.symm i)),h⟩).property
      change augmented s (fun i => z (σ.symm (σ i)))=0 at back
      simpa using back
  · intro stable
    have ker : (augmented s).ker=(augmented (fun i => s (σ i))).ker := by
      ext z
      change augmented s z=0 ↔ augmented (fun i => s (σ i)) z=0
      have h := augmented_reindex s σ.symm z
      simp only [Equiv.symm_symm] at h
      rw [h]
      exact stable z
    obtain ⟨g,t,act⟩ := affine_of_relations o s _ ker
    exact ⟨g,t,fun i => (act i).symm⟩


noncomputable def wordLinear {n : ℕ} (s : Fin n → V) (g : group s) :
    (augmented s).ker ≃ₗ[F] (augmented s).ker where
  toEquiv := wordAction s g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {n d : ℕ} (s : Fin n → V) (e : Cube d ≃ₗ[F] (augmented s).ker)

def column (i : Fin n) : Cube d →ₗ[F] F :=
  (LinearMap.proj i).comp ((augmented s).ker.subtype.comp e.toLinearMap)

theorem unique_word_action (g : group s) : ∃! u : Cube d ≃ₗ[F] Cube d,
    ∀ i, (column s e (g.val i)).comp u.toLinearMap=column s e i := by
  let u := (e.trans (wordLinear s g)).trans e.symm
  have acts (i : Fin n) : (column s e (g.val i)).comp u.toLinearMap=column s e i := by
    apply LinearMap.ext
    intro x
    change (e (e.symm (wordLinear s g (e x)))).val (g.val i)=(e x).val i
    rw [e.apply_symm_apply]
    change (e x).val (g.val.symm (g.val i))=(e x).val i
    rw [g.val.symm_apply_apply]
  refine ⟨u,acts,?_⟩
  intro v hv
  apply LinearEquiv.ext
  intro x
  apply e.injective
  apply Subtype.ext
  funext j
  obtain ⟨i,rfl⟩ := g.val.surjective j
  exact (LinearMap.congr_fun (hv i) x).trans (LinearMap.congr_fun (acts i) x).symm


theorem symmetry_of_action (o : Fin n) (σ : Equiv.Perm (Fin n)) (u : Cube d ≃ₗ[F] Cube d)
    (acts : ∀ i,(column s e (σ i)).comp u.toLinearMap=column s e i) : σ∈group s := by
  apply (symmetry_iff o s σ).mpr
  intro z
  have value (x : Cube d) (i : Fin n) : (e (u x)).val (σ i)=(e x).val i :=
    LinearMap.congr_fun (acts i) x
  constructor
  · intro hz
    obtain ⟨x,hx⟩ := e.surjective ⟨z,hz⟩
    have eq : (e (u x)).val=(fun i => z (σ.symm i)) := by
      funext i
      simpa only [hx,Equiv.apply_symm_apply] using value x (σ.symm i)
    exact eq ▸ (e (u x)).property
  · intro hz
    obtain ⟨x,hx⟩ := e.surjective ⟨(fun i => z (σ.symm i)),hz⟩
    have eq : (e (u.symm x)).val=z := by
      funext i
      simpa only [u.apply_symm_apply,hx,Equiv.symm_apply_apply] using (value (u.symm x) i).symm
    exact eq ▸ (e (u.symm x)).property

noncomputable def dualPerm (u : Cube d ≃ₗ[F] Cube d) : Equiv.Perm (Cube d →ₗ[F] F) where
  toFun v := v.comp u.symm.toLinearMap
  invFun v := v.comp u.toLinearMap
  left_inv v := LinearMap.ext (fun x => by simp)
  right_inv v := LinearMap.ext (fun x => by simp)

private theorem test_iff (σ : Equiv.Perm (Fin n)) (u : Cube d ≃ₗ[F] Cube d) :
    (∀ i,(column s e (σ i)).comp u.toLinearMap=column s e i) ↔
      ∀ i,column s e (σ i)=dualPerm u (column s e i) := by
  constructor
  · intro h i
    apply LinearMap.ext
    intro x
    have m := LinearMap.congr_fun (h i) (u.symm x)
    simpa [dualPerm] using m
  · intro h i
    apply LinearMap.ext
    intro x
    have m := LinearMap.congr_fun (h i) (u x)
    simpa [dualPerm] using m

/-- A site symmetry is equivalent to a dual linear change and a compatible permutation of the sites. -/
noncomputable def symmetryPairs (o : Fin n) :
    {p : (Cube d ≃ₗ[F] Cube d) × Equiv.Perm (Fin n) //
      ∀ i,column s e (p.2 i)=dualPerm p.1 (column s e i)} ≃ group s := by
  let f (p : {p : (Cube d ≃ₗ[F] Cube d) × Equiv.Perm (Fin n) //
      ∀ i,column s e (p.2 i)=dualPerm p.1 (column s e i)}) : group s :=
    ⟨p.val.2,symmetry_of_action s e o _ _ ((test_iff s e _ _).mpr p.property)⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q eq
    have same : p.val.2=q.val.2 := congrArg Subtype.val eq
    have up := (test_iff s e _ _).mpr p.property
    have uq := (test_iff s e _ _).mpr q.property
    rw [←same] at uq
    exact Subtype.ext (Prod.ext ((unique_word_action s e (f p)).unique up uq) same)
  · intro g
    obtain ⟨u,act,_⟩ := unique_word_action s e g
    exact ⟨⟨(u,g.val),(test_iff s e _ _).mp act⟩,Subtype.ext rfl⟩

end Green51NineteenSymmetry
#print axioms Green51NineteenSymmetry.symmetry_iff
#print axioms Green51NineteenSymmetry.unique_word_action
#print axioms Green51NineteenSymmetry.symmetry_of_action
#print axioms Green51NineteenSymmetry.symmetryPairs
