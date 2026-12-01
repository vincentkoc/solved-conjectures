import Erdos722FoldedCoverIncidence

/-! The stabilizer of an affine row and a single matched pole in the folded family. -/

namespace Erdos722.FoldedSystems
open OnePoint Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

def semiaffine (e : Equiv.Perm K) : Prop :=
  ∃ (a b : K) (σ : K ≃+* K), a≠0 ∧ ∀ x,e x=a*σ x+b

omit [CharP K 2] [DecidableEq K] in
theorem carries_trans {e f : Equiv.Perm K} {s t r : OnePoint K}
    (he : carriesRow e s t) (hf : carriesRow f t r) : carriesRow (e.trans f) s r := by
  intro B hB
  have emb : (e.trans f).toEmbedding=e.toEmbedding.trans f.toEmbedding := by ext; rfl
  rw [emb,←map_map]
  exact hf _ (he B hB)

omit [DecidableEq K] in
theorem affine_carries (u b : K) (hu : u≠0) (r : OnePoint K) :
    carriesRow (affinePerm u b hu) r (extendedPoints (affinePerm u b hu) r) :=
  fun B hb ↦ (affine_transport r B u b hu).mpr hb

/-- Forward images in just two specified systems suffice when the finite pole is matched. -/
theorem semiaffine_of_two_rows (e : Equiv.Perm K) (t : K)
    (aff : carriesRow e ∞ ∞) (inv : carriesRow e (↑t) (↑(e t))) : semiaffine e := by
  let a := e (1+t)-e t
  have ha : a≠0 := sub_ne_zero.mpr (e.injective.ne (by simp))
  let front := affinePerm (1:K) t one_ne_zero
  let back := affinePerm a⁻¹ (-(a⁻¹*e t)) (inv_ne_zero ha)
  let g := (front.trans e).trans back
  have g0 : g 0=0 := by change a⁻¹*e (1*0+t)+_ =0; simp
  have g1 : g 1=1 := by
    change a⁻¹*e (1*1+t)+(-(a⁻¹*e t))=1
    rw [one_mul,←sub_eq_add_neg,←mul_sub]
    exact inv_mul_cancel₀ ha
  have A : carriesRow g ∞ ∞ :=
    carries_trans (carries_trans (affine_carries 1 t one_ne_zero ∞) aff)
      (affine_carries _ _ (inv_ne_zero ha) ∞)
  have start : carriesRow front (↑(0:K)) (↑t) := by
    have h := affine_carries 1 t one_ne_zero (↑(0:K))
    change carriesRow front (↑(0:K)) (↑(1*0+t)) at h
    simpa only [mul_zero,zero_add] using h
  have stop : carriesRow back (↑(e t)) (↑(0:K)) := by
    have h := affine_carries a⁻¹ (-(a⁻¹*e t)) (inv_ne_zero ha) (↑(e t))
    change carriesRow back (↑(e t)) (↑(a⁻¹*e t+(-(a⁻¹*e t)))) at h
    simpa only [add_neg_cancel] using h
  obtain ⟨σ,hσ⟩ := normalized_two_rows g g0 g1 A (carries_trans (carries_trans start inv) stop)
  refine ⟨a,e t-a*σ t,σ,ha,fun x ↦ ?_⟩
  have hx := hσ (x-t)
  change a⁻¹*e (1*(x-t)+t)+(-(a⁻¹*e t))=σ (x-t) at hx
  rw [one_mul,sub_add_cancel,map_sub,←sub_eq_add_neg,←mul_sub] at hx
  have prod := congrArg (a*·) hx
  rw [←mul_assoc,mul_inv_cancel₀ ha,one_mul] at prod
  linear_combination prod

omit [DecidableEq K] [CharP K 2] in
theorem field_row {L : Type*} [Field L] [Fintype L] (σ : K ≃+* L) (t : OnePoint K) (B : Finset K) :
    B.map σ.toEquiv.toEmbedding∈row ((σ.toEquiv.optionCongr t : OnePoint L)) ↔ B∈row t := by
  rw [mem_row (K:=L) (σ.toEquiv.optionCongr t : OnePoint L) _,mem_row (K:=K) t B,card_map,sum_map]
  have coord (x : K) : coordinates ((σ.toEquiv.optionCongr t : OnePoint L)) (σ.toEquiv x) = σ (coordinates t x) := by
    cases t with
    | infty => rfl
    | coe t =>
      change (σ x-σ t)⁻¹=σ (x-t)⁻¹
      rw [map_inv₀,map_sub]
  simp only [Equiv.coe_toEmbedding,coord,←map_sum,map_eq_zero_iff σ σ.injective]

#print axioms carries_trans
#print axioms affine_carries
#print axioms semiaffine_of_two_rows
#print axioms field_row
end Erdos722.FoldedSystems
