import ThetaUpperResonanceModulus
import ThetaReciprocalRowTransform

/-! Both Fourier coordinates are permutations. Outside the short congruences one is large. -/
namespace Arxiv.«2501.03234».ThetaSeparatedRowFrequency
open Finset Real ThetaReciprocalRowTransform ThetaRowDivisorIncidence ThetaUpperResonanceModulus
noncomputable section

private theorem one_axis {u : ℕ} [NeZero u] (f : ZMod u → ZMod u)
    (hI : Function.Injective f) (h₀ : f 0=0) :
    ∑ t∈univ.erase (0:ZMod u),reciprocal (f t).valMinAbs≤2*(harmonic (u/2):ℝ) := by
  let g := fun t => (f t).valMinAbs
  have hg : Set.InjOn g (univ.erase (0:ZMod u)) := by
    intro t _ s _ h
    apply hI
    simpa only [g,ZMod.coe_valMinAbs] using congrArg (fun z : ℤ => (z:ZMod u)) h
  have hs : (univ.erase (0:ZMod u)).image g⊆signed (u/2) := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    have hn : f t≠0 := fun e => (mem_erase.mp ht).1 (hI (e.trans h₀.symm))
    exact mem_signed.mpr ⟨by simpa [g] using hn,(f t).natAbs_valMinAbs_le⟩
  rw [←signed_mass]
  have h := sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => show 0≤reciprocal z by unfold reciprocal;positivity)
  rwa [sum_image hg] at h

theorem bound {p u H : ℕ} [NeZero u] (hu : u%2=1) (hc : p.Coprime u)
    (hbad : ¬u∣modulus p H) : (H:ℝ)*freqCost p u≤4*(harmonic (u/2):ℝ) := by
  let f := fun t : ZMod u => 2*t
  let g := fun t : ZMod u => f t*(p:ZMod u)⁻¹
  obtain ⟨v,hv⟩ := ThetaFourier.two_unit (p:=u) hu
  have hf : Function.Injective f := by
    intro a b h;change 2*a=2*b at h;rw [←hv] at h;simpa using h
  have hid (t : ZMod u) : g t*(p:ZMod u)=f t := by
    dsimp [g];rw [mul_assoc,mul_comm ((p:ZMod u)⁻¹),ZMod.coe_mul_inv_eq_one p hc,mul_one]
  have hg : Function.Injective g := by intro a b h;apply hf;rw [←hid a,←hid b,h]
  let T := univ.erase (0:ZMod u)
  have hterm (t : ZMod u) (ht : t∈T) :
      (H:ℝ)*(1/((mag (f t):ℝ)*(mag (g t):ℝ)))≤reciprocal (f t).valMinAbs+reciprocal (g t).valMinAbs := by
    let a := (f t).valMinAbs
    let b := (g t).valMinAbs
    have ha : a≠0 := by
      have h : f t≠0 := fun h => (mem_erase.mp ht).1 (hf (h.trans (by simp [f])))
      simpa [a] using h
    have hb : b≠0 := by
      have h : g t≠0 := fun h => (mem_erase.mp ht).1 (hg (h.trans (by simp [g,f])))
      simpa [b] using h
    have hd : (u:ℤ)∣form p (a,b) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simp only [form,a,b,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.coe_valMinAbs]
      rw [mul_comm (p:ZMod u),hid,sub_self]
    have hsplit : H<a.natAbs ∨ H<b.natAbs := by
      by_contra! h
      exact hbad (captures (mem_product.mpr ⟨mem_signed.mpr ⟨ha,h.1⟩,mem_signed.mpr ⟨hb,h.2⟩⟩) hd)
    have hposA : 0<(a.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
    have hposB : 0<(b.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hb
    change (H:ℝ)*(1/((a.natAbs:ℝ)*b.natAbs))≤(a.natAbs:ℝ)⁻¹+(b.natAbs:ℝ)⁻¹
    field_simp
    rcases hsplit with h|h
    · have h' : (H:ℝ)≤a.natAbs := by exact_mod_cast h.le
      linarith
    · have h' : (H:ℝ)≤b.natAbs := by exact_mod_cast h.le
      linarith
  have h := sum_le_sum hterm
  rw [←mul_sum,sum_add_distrib] at h
  exact h.trans ((add_le_add (one_axis f hf (by simp [f])) (one_axis g hg (by simp [g,f]))).trans_eq (by ring))

#print axioms bound
end
end Arxiv.«2501.03234».ThetaSeparatedRowFrequency
