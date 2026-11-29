import Green33ArbitraryCofactorRepair
import Green33SmallIndexArms
import Green33OptimizedRadixCost

/-! Every sufficiently large cofactor retains the optimized repair
coefficient, with a uniform fourth-root end correction. -/
namespace Green33AllCofactorRepair
open Finset Filter Green33ApproximateCovers Green33AnchoredRepair
open scoped Pointwise
variable {M : ℕ+}

theorem cofactor_cost {k e n h g K : ℕ} (missing : 0<e) (lower : n.sqrt≤h)
    (upper : h≤n.sqrt+K*(n.sqrt.sqrt+1)) (index : g≤n.sqrt.sqrt) :
    ∃ d:ℕ,0<d ∧ ((k*h+(d-h)+e*(n/d+g):ℕ):ℝ)≤
      ((k:ℝ)-1+2*Real.sqrt e)*n.sqrt+(k*K+4*e+4:ℕ)*(n.sqrt.sqrt+1:ℕ) := by
  let r:=n.sqrt
  let U:=r.sqrt+1
  obtain ⟨d,fit,bound⟩:=optimized_radix e (r+1) missing
  have dp : 0<d:=by omega
  have div : n/d≤(r+1)^2/d:=Nat.div_le_div_right (Nat.lt_succ_sqrt' n).le
  have short : d-h≤d-(r+1)+1:=by dsimp only [r] at *;omega
  have first : k*h≤k*(r+K*U):=Nat.mul_le_mul_left _ upper
  have idx : e*g≤e*U:=Nat.mul_le_mul_left _ (by dsimp only [U,r];omega)
  have main : k*h+(d-h)+e*(n/d+g)≤k*(r+K*U)+(d-(r+1))+1+
      e*((r+1)^2/d+1)+e*U := by
    have prod:=Nat.mul_le_mul_left e div
    rw [Nat.mul_add]
    nlinarith only [first,short,prod,idx,Nat.zero_le e]
  have c : ((k*h+(d-h)+e*(n/d+g):ℕ):ℝ)≤
      (k:ℝ)*(r+K*(U:ℝ))+((d-(r+1):ℕ):ℝ)+1+(e:ℝ)*(((r+1)^2/d+1:ℕ):ℝ)+e*U := by exact_mod_cast main
  have root : Real.sqrt e≤e:=by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨Nat.cast_nonneg _,?_⟩
    have p : (1:ℝ)≤e:=by exact_mod_cast missing
    nlinarith only [mul_le_mul_of_nonneg_right p (Nat.cast_nonneg e : (0:ℝ)≤_)]
  have Upos : (1:ℝ)≤U:=by exact_mod_cast Nat.le_add_left 1 r.sqrt
  have surplus : (3*(e:ℝ)+4)*1≤(3*e+4)*U:=mul_le_mul_of_nonneg_left Upos (by positivity)
  refine ⟨d,dp,?_⟩
  change _≤((k:ℝ)-1+2*Real.sqrt e)*(r:ℝ)+((k*K+4*e+4:ℕ):ℝ)*(U:ℝ)
  push_cast at bound c ⊢
  nlinarith only [bound,c,root,surplus]

theorem all_cofactor_strict (A : Finset (ZMod M)) (nonempty : A.Nonempty)
    (missing : 0<(strictSums A)ᶜ.card) : ∃ K:ℕ,∀ᶠ P:ℕ+ in atTop,
      ∃ B:Finset (ZMod (M*P)),strictSums B=univ ∧ (B.card:ℝ)≤
        ((A.card:ℝ)-1+2*Real.sqrt (strictSums A)ᶜ.card)*P.val.sqrt+
          (K:ℝ)*(P.val.sqrt.sqrt+1:ℕ) := by
  obtain ⟨a,ha⟩:=nonempty
  let a':A:=⟨a,ha⟩
  obtain ⟨K,all⟩:=small_index_arms A
  refine ⟨A.card*K+4*(strictSums A)ᶜ.card+6,?_⟩
  filter_upwards [all,eventually_ge_atTop (3:ℕ+)] with P present three
  obtain ⟨w,h,lower,upper,idx,pair⟩:=present
  obtain ⟨d,dp,cost⟩:=cofactor_cost (k:=A.card) missing lower upper (idx a')
  have big : 2 < (M*P).val := (show 2 < P.val from three).trans_le
    (Nat.le_mul_of_pos_left _ M.pos)
  obtain ⟨B,full,cap⟩:=repaired_strict_fibers A a' w h d dp pair big
  refine ⟨B,full,?_⟩
  have added := (Nat.cast_le (α:=ℝ)).mpr cap
  push_cast at added cost ⊢
  nlinarith only [added,cost,Nat.cast_nonneg (α:=ℝ) P.val.sqrt.sqrt]

theorem all_cofactor_repair (A : Finset (ZMod M)) (nonempty : A.Nonempty)
    (missing : 0<(strictSums A)ᶜ.card) : ∃ K:ℕ,∀ᶠ P:ℕ+ in atTop,
      ∃ B:Finset (ZMod (M*P)),B+B=univ ∧ (B.card:ℝ)≤
        ((A.card:ℝ)-1+2*Real.sqrt (strictSums A)ᶜ.card)*P.val.sqrt+
          (K:ℝ)*(P.val.sqrt.sqrt+1:ℕ) := by
  obtain ⟨a,ha⟩:=nonempty
  let a':A:=⟨a,ha⟩
  obtain ⟨K,all⟩:=small_index_arms A
  refine ⟨A.card*K+4*(strictSums A)ᶜ.card+4,?_⟩
  filter_upwards [all] with P present
  obtain ⟨w,h,lower,upper,idx,pair⟩:=present
  obtain ⟨d,dp,cost⟩:=cofactor_cost (k:=A.card) missing lower upper (idx a')
  obtain ⟨B,full,cap⟩:=repaired_fibers A a' w h d dp pair
  exact ⟨B,full,(Nat.cast_le.mpr cap).trans cost⟩

#print axioms all_cofactor_strict
#print axioms cofactor_cost
#print axioms all_cofactor_repair
end Green33AllCofactorRepair
