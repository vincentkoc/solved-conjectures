import Green51SiteStabilizer
import Green51TwentyRelationLists

/-! # Action of affine site symmetries on the binary relation table -/
open Finset Green50Downsets Green50Sharp Green51SimplexSection Green51SystematicChecks
open Green51TwentyCodeModels
namespace Green51SiteStabilizer
local notation "F" => ZMod 2
local notation "V" => Cube 12

private theorem carry {n : ℕ} (s : Fin n → V) (g : group s) (z : (augmented s).ker) :
    (fun i => z.val (g.val.symm i)) ∈ (augmented s).ker := by
  obtain ⟨l,t,act⟩ := g.property
  have data : (fun i => s (g.val i))=(fun i => l (s i)+t) := funext act
  change augmented s (fun i => z.val (g.val.symm i))=0
  rw [←augmented_reindex s g.val.symm]
  change augmented (fun i => s (g.val i)) z.val=0
  rw [data]
  have h : augmented s z.val=0 := z.property
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  change (∑ i, z.val i • ((1:F),s i)).1=0 at a
  change (∑ i, z.val i • ((1:F),s i)).2=0 at b
  simp only [Prod.fst_sum] at a
  change (∑ i,z.val i * (1:F))=0 at a
  simp only [mul_one] at a
  simp only [Prod.snd_sum] at b
  change (∑ i,z.val i • s i)=0 at b
  apply Prod.ext
  · simpa [augmented,Fintype.linearCombination_apply,Prod.fst_sum] using a
  · simp [augmented,Fintype.linearCombination_apply,Prod.snd_sum,smul_add,
      sum_add_distrib,←map_smul,←map_sum,←sum_smul,a,b]

noncomputable def wordAction {n : ℕ} (s : Fin n → V) (g : group s) :
    Equiv.Perm (augmented s).ker where
  toFun z := ⟨_,carry s g z⟩
  invFun z := ⟨_,carry s g⁻¹ z⟩
  left_inv z := Subtype.ext <| funext (fun i => by
    change z.val (g.val.symm (g.val i))=z.val i
    simp)
  right_inv z := Subtype.ext <| funext (fun i => by
    change z.val (g.val (g.val.symm i))=z.val i
    simp)

def incident (k : Fin 21) (i : Fin 20) (w : Fin 128) : Bool := (row k w).testBit i.val

theorem acts (k : Fin 21) (g : group (site k)) : ∃ τ : Equiv.Perm (Fin 128),
    ∀ i w,incident k (g.val i) (τ w)=incident k i w := by
  let τ := ((code k).trans (wordAction (site k) g)).trans (code k).symm
  refine ⟨τ,fun i w => ?_⟩
  have h : (code k (τ w)).val (g.val i)=(code k w).val i := by
    simp only [τ,Equiv.trans_apply,Equiv.apply_symm_apply]
    change (code k w).val (g.val.symm (g.val i))=(code k w).val i
    simp
  rw [code_apply,code_apply] at h
  unfold incident
  unfold point at h
  split at h <;> split at h <;> simp_all
end Green51SiteStabilizer
#print axioms Green51SiteStabilizer.acts
