import Green33SingleAnchorLift
import Green33OptimizedRadixCost

/-! For a nonempty seed missing e≥1 strict sums, the cost is
k−1+2√e. Its original progression supplies the first unit of long width. -/
namespace Green33AnchoredRepair
open Finset Green33ApproximateCovers Green33MaximalOrders
open scoped Pointwise
variable {M : ℕ+}

theorem optimized_lifts (A : Finset (ZMod M)) (nonempty : A.Nonempty)
    (missing : 0<(strictSums A)ᶜ.card) :
    ∃ s:ℕ, 0<s ∧ ∀ l:ℕ,let Q:=s*l+1
      ∃ N:ℕ+,N.val=Q^2*M.val ∧ ∃ B:Finset (ZMod N),B+B=univ ∧
        (B.card:ℝ)≤((A.card:ℝ)-1+2*Real.sqrt (strictSums A)ᶜ.card)*Q+
          (A.card*s+(strictSums A)ᶜ.card+1:ℕ) := by
  obtain ⟨a,ha⟩:=nonempty
  let s:=A.card.factorial*M.val
  refine ⟨s,Nat.mul_pos A.card.factorial_pos M.pos,?_⟩
  intro l
  let Q:=s*l+1
  let _ : NeZero Q:=⟨Nat.succ_ne_zero _⟩
  obtain ⟨d,fit,cost⟩:=optimized_radix (strictSums A)ᶜ.card Q missing
  obtain ⟨N,order,B,full,cap⟩:=single_anchor_lift A a ha (s:=s) rfl (l:=l) (Q:=Q) rfl d fit
  refine ⟨N,order,B,full,?_⟩
  have raw : (B.card:ℝ)≤A.card*((s:ℝ)+Q)+((d-Q:ℕ):ℝ)+(strictSums A)ᶜ.card*(Q^2/d+1:ℕ) := by
    exact_mod_cast cap
  dsimp only [Q] at cost raw
  push_cast at cost raw ⊢
  nlinarith only [raw,cost]

theorem improved_certificate (A : Finset (ZMod M)) (nonempty : A.Nonempty)
    (missing : 0<(strictSums A)ᶜ.card) :
    (M:ℝ)≤orderConstant*((A.card:ℝ)-1+2*Real.sqrt (strictSums A)ᶜ.card)^2 := by
  obtain ⟨s,hs,all⟩:=optimized_lifts A nonempty missing
  have k : (1:ℝ)≤A.card:=by exact_mod_cast card_pos.mpr nonempty
  have e : (0:ℝ)<(strictSums A)ᶜ.card:=by exact_mod_cast missing
  have c : 0<(A.card:ℝ)-1+2*Real.sqrt (strictSums A)ᶜ.card:=by linarith [Real.sqrt_pos.mpr e]
  exact lift_certificate s (A.card*s+(strictSums A)ᶜ.card+1) hs (Nat.succ_pos _) _ c all

#print axioms optimized_lifts
#print axioms improved_certificate
end Green33AnchoredRepair
