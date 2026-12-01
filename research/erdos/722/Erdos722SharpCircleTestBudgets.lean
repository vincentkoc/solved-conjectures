import Erdos722PointSignatureBudgets
import Erdos722SwapToleranceCounts

/-! Necessary size for any self-recognition family, including families
chosen without using projective symmetries. -/
namespace Erdos722.CircleTestDistance
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem necessary_circle_budget {q r : ℕ} {D T : Finset (Finset V)} (st : D.IsBlockDesign 3 (q+1))
    (large : 2<q) (order : Fintype.card V=q^2+1) (sub : T⊆D) (pos : 0<r)
    (recognizes : ∀ X : Finset (Finset V),X.card<r → ∀ u : Equiv.Perm V,
      (∀ B∈T\X,B.map u.toEmbedding∈D) → ∀ B∈D,B.map u.toEmbedding∈D) :
    2*q^2≤T.card*(q+2) ∧ 2*q≤T.card+3 ∧
    (q^2+1)*q^2*r≤2*T.card*(q+1)*(q^2-q) := by
  classical
  have distance := fun x y (ne : x≠y) ↦ swap_tolerance st large order sub recognizes ne
  have sep : Function.Injective (signature T) := by
    intro x y eq
    by_contra ne
    obtain ⟨B,hB⟩ := card_pos.mp (pos.trans_le (distance x y ne))
    obtain ⟨bt,niff⟩ := mem_filter.mp hB
    apply niff
    have hx : B∈signature T x ↔ x∈B := by simp [signature,bt]
    have hy : B∈signature T y ↔ y∈B := by simp [signature,bt]
    rw [eq] at hx
    exact hx.symm.trans hy
  have sz := fun B (hb : B∈T) ↦ st.1 B (sub hb)
  have sb := signature_budget T (q+1) sz sep
  change 2*Fintype.card V≤T.card*(q+2)+2 at sb
  rw [order] at sb
  have budget : 2*q^2≤T.card*(q+2) := by omega
  have gap : 2*q≤T.card+3 := by
    by_contra! violation
    have h := Nat.mul_le_mul_right (q+2) (show T.card+4≤2*q by omega)
    nlinarith
  have pairs := separated_pairs_budget T sz distance
  rw [order,Nat.add_sub_cancel,Nat.add_sub_add_right] at pairs
  exact ⟨budget,gap,pairs⟩

end Erdos722.CircleTestDistance

#print axioms Erdos722.CircleTestDistance.necessary_circle_budget
