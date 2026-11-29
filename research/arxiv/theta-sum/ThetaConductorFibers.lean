import ThetaAllConductorEnergy

/-! Grouping all primitive theta modes at their exact conductors. -/
namespace Arxiv.«2501.03234».ThetaConductorFibers
open Finset Complex DirichletCharacter ThetaPrimitiveMomentLower ThetaSpectralVariance
open ThetaConductorDecay ThetaLevelCoefficients ThetaPrimitiveSpectrum ThetaConductorLayerLower
noncomputable section

def block (q : ℕ) : Finset Mode := if h : _root_.Odd q ∧ 1<q then @layer q ⟨h.1.pos.ne'⟩ else ∅

theorem modulus {q : ℕ} {u : Mode} (h : u∈block q) : u.modulus=q := by
  unfold block at h
  split at h
  next e => let : NeZero q := ⟨e.1.pos.ne'⟩;exact mem_layer h
  next => simp at h

theorem contains (u : Mode) (hn : u.mass≠0) : u∈block u.modulus := by
  classical
  obtain ⟨q,hq,χ,hχ⟩ := u
  let : NeZero q := ⟨hq.ne'⟩
  change ‖value χ‖^2≠0 at hn
  have hv : value χ≠0 := fun e => hn (by rw [e,norm_zero];norm_num)
  have hne : χ≠1 := by rintro rfl;exact hv (by simp [value])
  have hq' : 1<q := by by_contra! h;exact hne (χ.level_one' (by omega))
  have hc : χ.conductor=q := hχ
  have ho : _root_.Odd q := by
    by_contra h
    exact hv (by simp [value,hne,hc,h])
  have hod : χ.Odd := by
    by_contra h
    have he := χ.even_or_odd.resolve_right h
    have hi : (χ⁻¹).IsPrimitive := (conductor_inv χ).trans hχ
    have he' : (χ⁻¹).Even := by
      change χ⁻¹ (-1)=1
      rw [MulChar.inv_apply_eq_inv',he,inv_one]
    apply hv
    rw [primitive_value χ hχ hne ho]
    simp [coefficient,ThetaDirichletEuler.initial,ThetaPrimitiveParity.parity_zero χ⁻¹ hi he' ho hq']
  let e : {ψ // ψ∈good q} → Mode := fun ψ => ⟨q,hq,ψ.val,((mem_good _).mp ψ.prop).2⟩
  change _ ∈ block q
  rw [block,dif_pos ⟨ho,hq'⟩]
  change _∈(good q).attach.image e
  let w : {ψ // ψ∈good q} := ⟨χ,(mem_good _).mpr ⟨hod,hχ⟩⟩
  exact mem_image.mpr ⟨w,mem_attach _ _,rfl⟩

def mass (q : ℕ) : ℝ := ∑ u∈block q,u.mass

theorem measure (q : ℕ) : mass q=if _root_.Odd q ∧ 1<q then ThetaAllConductorEnergy.energy q else 0 := by
  unfold mass block
  split
  next h =>
    let : NeZero q := ⟨h.1.pos.ne'⟩
    simp only [ThetaAllConductorEnergy.at_level]
  next _ => simp

theorem fiber (q : ℕ) : ∑' u : Mode.modulus ⁻¹' ({q}:Set ℕ),u.val.mass=mass q := by
  classical
  rw [_root_.tsum_subtype]
  calc
    _ = ∑ u∈block q,((Mode.modulus ⁻¹' ({q}:Set ℕ)).indicator Mode.mass) u := by
      apply tsum_eq_sum;intro u hu
      by_cases hm : u.modulus=q
      · have hz : u.mass=0 := by by_contra hn;exact hu (hm ▸ contains u hn)
        simp [Set.indicator,hz]
      · simp [Set.indicator,hm]
    _ = _ := sum_congr rfl (fun u hu => Set.indicator_of_mem (show u∈Mode.modulus ⁻¹' ({q}:Set ℕ) from modulus hu) Mode.mass)

#print axioms contains
#print axioms fiber
end
end Arxiv.«2501.03234».ThetaConductorFibers
