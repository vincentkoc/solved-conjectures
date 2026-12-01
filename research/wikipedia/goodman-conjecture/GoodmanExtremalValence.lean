import GoodmanDiskQuotientBound
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! A disk-regular rational extremizer for the last interpolation weight. -/
open Set Polynomial
namespace GoodmanConjecture.RationalCoefficients

noncomputable def mobius (z : ℂ) := z/(1-z)
noncomputable def extremal (p : ℕ) (z : ℂ) := (mobius z)^p

private theorem disk_ne {z : ℂ} (hz : z ∈ Metric.ball 0 1) : 1-z ≠ 0 := by
  intro h
  have : z=1 := by linear_combination -h
  simp [this] at hz

private theorem disk_injective : Set.InjOn mobius (Metric.ball 0 1) := by
  intro x hx y hy he
  have eq := (div_eq_div_iff (disk_ne hx) (disk_ne hy)).mp he
  linear_combination eq

private theorem fiber_le {p : ℕ} (hp : 0 < p) (w : ℂ) :
    {z ∈ Metric.ball (0 : ℂ) 1 | extremal p z=w}.encard ≤ p := by
  classical
  let T := {z ∈ Metric.ball (0 : ℂ) 1 | extremal p z=w}
  have inj : Set.InjOn mobius T := disk_injective.mono (fun _ hz => hz.1)
  change T.encard ≤ _
  rw [← inj.encard_image]
  have incl : mobius '' T ⊆ (nthRootsFinset p w : Set ℂ) := by
    rintro _ ⟨z,hz,rfl⟩
    exact (mem_nthRootsFinset hp w).mpr hz.2
  apply (Set.encard_le_encard incl).trans
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (show (nthRootsFinset p w).card ≤ p by
    rw [nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots p w))

private theorem small_preimage {ζ : ℂ} (hζ : ‖ζ‖=1) :
    ζ/(4+ζ) ∈ Metric.ball 0 1 ∧ mobius (ζ/(4+ζ))=ζ/4 := by
  have bound := norm_sub_le (4+ζ) ζ
  rw [add_sub_cancel_right,hζ] at bound
  norm_num at bound
  have pos : 0 < ‖4+ζ‖ := by linarith
  have ne : 4+ζ ≠ 0 := norm_pos_iff.mp pos
  have nz : 1-ζ/(4+ζ) ≠ 0 := by
    intro eq
    field_simp [ne] at eq
    norm_num at eq
  refine ⟨?_,?_⟩
  · rw [Metric.mem_ball,dist_zero_right,norm_div,hζ]
    apply (div_lt_one pos).mpr
    linarith
  · unfold mobius
    field_simp [nz,ne]
    ring

theorem extremal_valent {p : ℕ} (hp : 0 < p) : IsPValent (extremal p) p := by
  classical
  refine ⟨hp,?_,fiber_le hp,?_⟩
  · intro z hz
    have h : AnalyticAt ℂ (extremal p) z := by
      unfold extremal mobius
      have ne := disk_ne hz
      fun_prop
    exact h.analyticWithinAt
  · let R := nthRootsFinset p (1 : ℂ)
    let g := fun z : ℂ => z/(4+z)
    have h (z : ℂ) (hz : z ∈ R) := small_preimage
      (Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hp 1).mp hz) hp.ne')
    have inj : Set.InjOn g (R : Set ℂ) := by
      intro a ha b hb eq
      have hh := congrArg mobius eq
      change mobius (a/(4+a))=mobius (b/(4+b)) at hh
      rw [(h a ha).2,(h b hb).2] at hh
      linear_combination 4*hh
    have incl : g '' (R : Set ℂ) ⊆
        {z ∈ Metric.ball (0 : ℂ) 1 | extremal p z=(1/4 : ℂ)^p} := by
      rintro _ ⟨a,ha,rfl⟩
      refine ⟨(h a ha).1,?_⟩
      change (mobius (a/(4+a)))^p=_
      rw [(h a ha).2,div_pow,(mem_nthRootsFinset hp 1).mp ha,div_pow]
      simp
    have card := Set.encard_le_encard incl
    rw [inj.encard_image,Set.encard_coe_eq_coe_finsetCard] at card
    have hc : R.card=p := (Complex.isPrimitiveRoot_exp p hp.ne').card_nthRootsFinset
    rw [hc] at card
    exact ⟨_,le_antisymm (fiber_le hp _) card⟩

theorem extremal_normalized {p : ℕ} (hp : 0 < p) : IsNormalized (extremal p) :=
  ⟨by simp [extremal,mobius,zero_pow hp.ne']⟩

theorem extremal_quotient (p : ℕ) : DiskQuotient (extremal p) p := by
  refine ⟨X^p,(1-X)^p,by simp,?_,?_,?_⟩
  · calc
      _ ≤ p*(1-X : Polynomial ℂ).natDegree := natDegree_pow_le
      _ ≤ p*1 := Nat.mul_le_mul_left _ (natDegree_sub_le .. |>.trans (by simp))
      _ = p := Nat.mul_one _
  · intro z hz
    simp only [eval_pow,eval_sub,eval_one,eval_X]
    exact pow_ne_zero _ (disk_ne (by simpa [Metric.mem_ball] using hz))
  · apply Filter.Eventually.of_forall
    intro z
    simp [extremal,mobius,div_pow]

#print axioms GoodmanConjecture.RationalCoefficients.extremal_valent
#print axioms GoodmanConjecture.RationalCoefficients.extremal_normalized
#print axioms GoodmanConjecture.RationalCoefficients.extremal_quotient
end GoodmanConjecture.RationalCoefficients
