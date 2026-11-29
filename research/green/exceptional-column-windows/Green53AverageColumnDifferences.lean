import Green53IncidencePatternTransfer
import Green53SubcriticalIncidenceBudget

/-! # Pattern counts and full sumsets under an average column budget -/

open scoped Pointwise

namespace Green53ExceptionalColumns
open Finset Filter Topology Green53SparseFrameReadings Green53WalshSyndromeCounts
open Green53AlignedBallPatterns (outside)
open scoped Classical Pointwise
variable {I P : Type*} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]

theorem average_patterns (b : (n:ℕ) → I → V (Fin n) ≃ₗ[F] V (Fin n))
    (T : (n:ℕ) → Finset (V (Fin n))) (R : ℕ → ℕ)
    (a:ℝ) (ap:0<a) (room:∀ᶠ n in atTop, 2*(R n:ℝ)+a*Real.sqrt n≤n)
    (small:Tendsto (fun n:ℕ => ((∑ j,incidence (b n) j:ℕ):ℝ)/((n:ℝ)*Real.sqrt n)) atTop (𝓝 0))
    (erased : Tendsto (fun n => ((T n).card:ℝ)/(2:ℝ)^n) atTop (𝓝 0)) :
    ∃ η:ℝ, 0<η ∧ ∀ᶠ n in atTop, ∀ (c:I → V (Fin n)) (p:P → V (Fin n)),
      η≤((univ.filter (fun x:V (Fin n) => ∀ u,x+p u∈outside (b n) c (R n) \ T n)).card:ℝ)/(2:ℝ)^n := by
  obtain ⟨D,L,sd,little,degree⟩ := budget_trim b small
  apply exceptional_patterns b T R D L little a ap room sd _ erased
  filter_upwards with n j hj
  exact degree n j hj

theorem pair_frequency_full {n:ℕ} (A:Finset (V (Fin n))) (d:ℝ) (η:ℝ) (ep:0<η)
    (all : ∀ p:Bool → V (Fin n),η≤((univ.filter (fun x:V (Fin n) => ∀ u,x+p u∈A)).card:ℝ)/d) : A+A=univ := by
  classical
  apply eq_univ_of_forall
  intro y
  let p (u:Bool) : V (Fin n) := if u then y else 0
  let G := univ.filter (fun x:V (Fin n) => ∀ u,x+p u∈A)
  have pos : 0<(G.card:ℝ)/d := by
    apply ep.trans_le
    convert all p using 1 <;> congr! 12 <;> first | rfl | exact Subsingleton.elim _ _
  have positive : 0<G.card := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at pos
  obtain ⟨x,hx⟩ := card_pos.mp positive
  have values := (mem_filter.mp hx).2
  exact mem_add.mpr ⟨x,by simpa [p] using values false,x+y,by simpa [p] using values true,
    by rw [←add_assoc,ZModModule.add_self,zero_add]⟩

theorem exceptional_sumset (b : (n:ℕ) → I → V (Fin n) ≃ₗ[F] V (Fin n))
    (T : (n:ℕ) → Finset (V (Fin n))) (R D : ℕ → ℕ) (L:(n:ℕ) → Finset (Fin n))
    (little:Tendsto (fun n:ℕ => (((L n)ᶜ : Finset (Fin n)).card:ℝ)/n) atTop (𝓝 0))
    (a:ℝ) (ap:0<a) (room:∀ᶠ n in atTop, 2*(R n:ℝ)+a*Real.sqrt n≤n)
    (sparse : Tendsto (fun n:ℕ => (D n:ℝ)/Real.sqrt n) atTop (𝓝 0))
    (incidence : ∀ᶠ n in atTop, ∀ j∈L n,
      (univ.filter (fun e:I×Fin n => b n e.1 (Pi.single j 1) e.2 ≠ 0)).card≤D n)
    (erased : Tendsto (fun n => ((T n).card:ℝ)/(2:ℝ)^n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ c:I → V (Fin n),
      (outside (b n) c (R n) \ T n)+(outside (b n) c (R n) \ T n)=univ := by
  obtain ⟨η,ep,hit⟩ := exceptional_patterns (P:=Bool) b T R D L little a ap room sparse incidence erased
  filter_upwards [hit] with n hn c
  apply pair_frequency_full (n:=n) (outside (b n) c (R n) \ T n) ((2:ℝ)^n) η ep
  intro p
  convert hn c p using 1 <;> congr! 12 <;> first | rfl | exact Subsingleton.elim _ _

theorem average_sumset (b : (n:ℕ) → I → V (Fin n) ≃ₗ[F] V (Fin n))
    (T : (n:ℕ) → Finset (V (Fin n))) (R : ℕ → ℕ)
    (a:ℝ) (ap:0<a) (room:∀ᶠ n in atTop, 2*(R n:ℝ)+a*Real.sqrt n≤n)
    (small:Tendsto (fun n:ℕ => ((∑ j,incidence (b n) j:ℕ):ℝ)/((n:ℝ)*Real.sqrt n)) atTop (𝓝 0))
    (erased : Tendsto (fun n => ((T n).card:ℝ)/(2:ℝ)^n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ c:I → V (Fin n),
      (outside (b n) c (R n) \ T n)+(outside (b n) c (R n) \ T n)=univ := by
  obtain ⟨η,ep,hit⟩ := average_patterns (P:=Bool) b T R a ap room small erased
  filter_upwards [hit] with n hn c
  apply pair_frequency_full (n:=n) (outside (b n) c (R n) \ T n) ((2:ℝ)^n) η ep
  intro p
  convert hn c p using 1 <;> congr! 12 <;> first | rfl | exact Subsingleton.elim _ _
end Green53ExceptionalColumns

#print axioms Green53ExceptionalColumns.average_patterns
#print axioms Green53ExceptionalColumns.pair_frequency_full
#print axioms Green53ExceptionalColumns.exceptional_sumset
#print axioms Green53ExceptionalColumns.average_sumset
