import PittelOccupiedWorkerSets

/-! Factor weights count only preferences of workers occurring in a rank list. -/

set_option pp.fullNames true
open Finset
open scoped Classical

namespace Arxiv.«1701.08900».RankPatterns

noncomputable def weight {n : ℕ} {W : Type*} [Fintype W] (f : ℕ → ℝ) (r : Rows n W) :=
  avg (fun w : W → Equiv.Perm (Fin n) => f (slotCount r w))

theorem avg_const {X : Type*} [Fintype X] [Nonempty X] (c : ℝ) :
    avg (fun _ : X => c)=c := by
  simp [avg, nsmul_eq_mul, Fintype.card_ne_zero]

theorem weight_subtype {n : ℕ} {W : Type*} [Fintype W] (s : Finset W)
    (f : ℕ → ℝ) (r : Rows n s) :
    weight f (includeRows (Function.Embedding.subtype (· ∈ s)) r)=weight f r := by
  classical
  simp only [weight,count_include]
  let e := Equiv.piEquivPiSubtypeProd (· ∈ s) (fun _ : W => Equiv.Perm (Fin n))
  let g := fun p : (↥s → Equiv.Perm (Fin n)) ×
      ({w : W // w ∉ s} → Equiv.Perm (Fin n)) => f (slotCount r p.1)
  change avg (fun w => g (e w)) = _
  rw [avg_equiv e g]
  rw [avg_prod (fun w _ => f (slotCount r w))]
  simp only [avg_const]
  congr 1
  apply Subsingleton.elim

theorem weight_equiv {n : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (f : ℕ → ℝ) (r : Rows n V) :
    weight f (includeRows e.toEmbedding r)=weight f r := by
  simp only [weight,count_include]
  exact avg_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Equiv.Perm (Fin n))))
    (fun w => f (slotCount r w))

noncomputable def coefficient (n k : ℕ) (f : ℕ → ℝ) : ℝ := by
  classical
  exact ∑ r : {r : Rows n (Fin k) // Covers r}, weight f r.val

theorem fibre_weight {n : ℕ} {W : Type*} [Fintype W] (s : Finset W) (f : ℕ → ℝ) :
    ∑ r : {r : Rows n W // support r=s}, weight f r.val = coefficient n s.card f := by
  classical
  let e : s ≃ Fin s.card := Fintype.equivFinOfCardEq (by simp)
  let a := @supportFibre n W s
  let b := @coversEquiv n _ _ e
  rw [← a.symm.sum_comp (fun r => weight f r.val)]
  rw [← b.symm.sum_comp (fun r => weight f (a.symm r).val)]
  apply sum_congr rfl
  intro r _
  change weight f (includeRows (Function.Embedding.subtype (· ∈ s))
    (includeRows e.symm.toEmbedding r.val))=_
  rw [weight_subtype,weight_equiv]

#print axioms Arxiv.«1701.08900».RankPatterns.weight_subtype
#print axioms Arxiv.«1701.08900».RankPatterns.fibre_weight

end Arxiv.«1701.08900».RankPatterns
