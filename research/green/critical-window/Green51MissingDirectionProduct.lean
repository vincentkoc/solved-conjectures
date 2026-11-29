import Green51TileFailureMass
import Green51GradedMissingDirections
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! # Bernoulli avoidance factors over cosets of a span -/

open scoped Pointwise

namespace Green51PoissonRows
open Green51DirectionCounts Green51DirectionProfiles Polynomial Finset
open scoped Polynomial Pointwise Classical
variable {I V W : Type*} [Fintype I] [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    [AddCommGroup W] [Module F W] [Fintype W] [DecidableEq W]

theorem weight_odds (B : Finset V) {p : ℝ} (hp : p<1) :
    rowWeight p B=(1-p)^(Fintype.card V)*(p/(1-p))^B.card := by
  have ne := (sub_pos.mpr hp).ne'
  have split : (1-p)^Fintype.card V=(1-p)^(Fintype.card V-B.card)*(1-p)^B.card := by
    rw [←pow_add,Nat.sub_add_cancel B.card_le_univ]
  rw [split,mul_assoc,←mul_pow]
  have cancel : (1-p)*(p/(1-p))=p := by field_simp
  rw [cancel,rowWeight,mul_comm]

theorem weighted_enumerator (a : I → V) {p : ℝ} (hp : p<1) :
    mass p (univ.filter fun B : Finset V => ∀ i,a i∉B+B) =
    (1-p)^(Fintype.card V)*(enumerator a).eval₂ (Nat.castRingHom ℝ) (p/(1-p)) := by
  classical
  let R := univ.filter fun B : Finset V => ∀ i,a i∉B+B
  let z := p/(1-p)
  have castRows := R.sum_subtype (F:=inferInstance) (p:=fun B : Finset V => ∀ i,a i∉B+B) (by simp [R]) (rowWeight p)
  have weightEq (B : {B : Finset V // ∀ i,a i∉B+B}) :
      weight ((setMaskEquiv a B).val)=B.val.card := by
    change (∑ t : V, if decide (t∈B.val) then 1 else 0)=_
    simp
  calc
    _ = ∑ B : {B : Finset V // ∀ i, a i∉B+B}, rowWeight p B.val := castRows
    _ = (1-p)^Fintype.card V*∑ B : {B : Finset V // ∀ i, a i∉B+B}, z^weight (setMaskEquiv a B).val := by
      rw [mul_sum]
      apply sum_congr rfl
      intro B _
      rw [weightEq,weight_odds _ hp]
    _ = (1-p)^Fintype.card V * ∑ f : Masks a, z^weight f.val := by rw [(setMaskEquiv a).sum_comp (fun f => z^weight f.val)]
    _ = _ := by
      apply congrArg (fun x : ℝ => (1-p)^Fintype.card V*x)
      unfold enumerator
      rw [eval₂_finsetSum]
      apply sum_congr (by ext; simp)
      intro f _
      simp [eval₂_pow,eval₂_X,z]

theorem survival_eval (S : Finset V) {p : ℝ} (hp : p<1) :
    survival S p=(1-p)^(Fintype.card V)*(enumerator ((↑) : S → V)).eval₂ (Nat.castRingHom ℝ) (p/(1-p)) := by
  simpa [survival] using weighted_enumerator ((↑) : S → V) hp

theorem embedded_survival (L : V →ₗ[F] W) (inj : Function.Injective L) (S : Finset V)
    {p : ℝ} (hp : p<1) : ∃ w : ℕ, Fintype.card W=w*Fintype.card V ∧
    survival (S.image L) p=(survival S p)^w := by
  classical
  obtain ⟨w,card,poly⟩ := embedded_polynomial L inj ((↑) : S → V)
  refine ⟨w,card,?_⟩
  have h := weighted_enumerator (fun i : S => L i) hp
  have setEq : (univ.filter fun B : Finset W => ∀ i : S,L i∉B+B) =
      (univ.filter fun B : Finset W => ∀ u∈S.image L,u∉B+B) := by ext B; simp
  rw [setEq] at h
  rw [survival,h,card,poly,eval₂_pow,survival_eval S hp,mul_pow,Nat.mul_comm,pow_mul]

end Green51PoissonRows

#print axioms Green51PoissonRows.weight_odds
#print axioms Green51PoissonRows.weighted_enumerator
#print axioms Green51PoissonRows.survival_eval
#print axioms Green51PoissonRows.embedded_survival
