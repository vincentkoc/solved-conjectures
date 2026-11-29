import Green53UniformPatternCentres

/-! # Full sumsets after erasing a vanishing fraction outside sparse-column balls -/

open scoped Pointwise

namespace Green53CorrelatedReadings
open Finset Filter Topology Green53SparseFrameReadings Green53WalshSyndromeCounts
open Green53AlignedBallPatterns (outside)
open scoped Classical Pointwise
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem full_sumset (b : (n:ℕ) → I → V (Fin n) ≃ₗ[F] V (Fin n))
    (T : (n:ℕ) → Finset (V (Fin n))) (R D : ℕ → ℕ)
    (a:ℝ) (ap:0<a) (room:∀ᶠ n in atTop, 2*(R n:ℝ)+a*Real.sqrt n≤n)
    (sparse : Tendsto (fun n:ℕ => (D n:ℝ)/Real.sqrt n) atTop (𝓝 0))
    (incidence : ∀ᶠ n in atTop, ∀ j:Fin n,
      (univ.filter (fun e:I×Fin n => b n e.1 (Pi.single j 1) e.2 ≠ 0)).card≤D n)
    (erased : Tendsto (fun n => ((T n).card:ℝ)/(2:ℝ)^n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ c:I → V (Fin n),
      (outside (b n) c (R n) \ T n)+(outside (b n) c (R n) \ T n)=univ := by
  classical
  obtain ⟨η,hη,many⟩ := uniform_pattern_frequency (P:=Bool) b T R D a ap room sparse incidence erased
  filter_upwards [many] with n h c
  apply eq_univ_of_forall
  intro y
  let p (u:Bool) : V (Fin n) := if u then y else 0
  let S := outside (b n) c (R n) \ T n
  let G := univ.filter (fun x:V (Fin n) => ∀ u,x+p u∈S)
  have freq := h c p
  have frac : 0<(G.card:ℝ)/(2:ℝ)^n := by
    apply hη.trans_le
    convert freq using 1 <;> congr! 12 <;> first | rfl | exact Subsingleton.elim _ _
  have pos : 0<G.card := by
    by_contra! bad
    have zero := Nat.eq_zero_of_le_zero bad
    simp [zero] at frac
  obtain ⟨x,hx⟩ := card_pos.mp pos
  have values := (mem_filter.mp hx).2
  have left : x∈S := by simpa [p] using values false
  have right : x+y∈S := by simpa [p] using values true
  exact mem_add.mpr ⟨x,left,x+y,right,by rw [←add_assoc,ZModModule.add_self,zero_add]⟩
end Green53CorrelatedReadings

#print axioms Green53CorrelatedReadings.full_sumset
