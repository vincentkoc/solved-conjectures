import Green33SharedRadixLift
import Green33AnchoredRepairCost

/-! A finite weighted certificate for the common limiting maximal order.
One short progression may serve several missing layers. -/
namespace Green33AnchoredRepair
open Finset Green33ApproximateCovers Green33MaximalOrders
open scoped Pointwise
variable {M : ℕ+}

theorem weighted_certificate (A L : Finset (ZMod M)) (nonempty : A.Nonempty)
    (b d : ZMod M→ℕ) (base : ∀ a∈A,1≤b a) (positive : ∀ u∈L,0<d u)
    (cover : ∀ z∉strictSums A,∃ a∈A,∃ u∈L,a+u=z ∧ d u≤b a) :
    (M:ℝ)≤orderConstant*((∑ a∈A,(b a:ℝ))+∑ u∈L,(1:ℝ)/d u)^2 := by
  let s:=A.card.factorial*M.val
  let c:ℝ:=(∑ a∈A,(b a:ℝ))+∑ u∈L,(1:ℝ)/d u
  have cpos : 0<c:=by
    obtain ⟨a,ha⟩:=nonempty
    have t : b a≤∑ v∈A,b v:=single_le_sum (fun _ _=>Nat.zero_le _) ha
    have p : (0:ℝ)<∑ v∈A,(b v:ℝ):=by exact_mod_cast (base a ha).trans t
    exact add_pos_of_pos_of_nonneg p (sum_nonneg fun _ _=>by positivity)
  apply lift_certificate s (A.card*s+L.card+1) (Nat.mul_pos A.card.factorial_pos M.pos)
    (Nat.succ_pos _) c cpos
  intro l
  let Q:=s*l+1
  let _ : NeZero Q:=⟨Nat.succ_ne_zero _⟩
  obtain ⟨N,order,B,full,bound⟩:=weighted_lift (s:=s) (Q:=Q) (l:=l) A L rfl rfl b d base positive cover
  refine ⟨N,order,B,full,?_⟩
  have div (u:ZMod M) (hu:u∈L) : ((Q/d u:ℕ):ℝ)≤(1/(d u:ℝ))*(Q:ℝ) := by
    have dp : (0:ℝ)<d u:=by exact_mod_cast positive u hu
    rw [one_div,inv_mul_eq_div]
    apply (le_div_iff₀ dp).mpr
    exact_mod_cast Nat.div_mul_le_self Q (d u)
  have cap : ∑ u∈L,((Q/d u:ℕ):ℝ)≤(∑ u∈L,(1:ℝ)/d u)*(Q:ℝ) :=
    (sum_le_sum div).trans_eq (sum_mul ..).symm
  have h : (B.card:ℝ)≤A.card*(s:ℝ)+(∑ a∈A,(b a:ℝ))*(Q:ℝ)+
      (∑ u∈L,((Q/d u:ℕ):ℝ))+(L.card:ℝ) := by
    rw [sum_add_distrib] at bound
    simpa [add_assoc] using (show (B.card:ℝ)≤(_ : ℕ) from Nat.cast_le.mpr bound)
  dsimp only [c]
  dsimp only [Q] at h cap
  push_cast at h cap ⊢
  nlinarith only [h,cap]

#print axioms weighted_certificate
end Green33AnchoredRepair
