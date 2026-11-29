import Green33QuantitativeSupportGap
import Green33QuotientSupportTransfer

/-! A uniform numerical coefficient for supported ordinary cyclic bases,
with the same half-label correction as the ordered-row relaxation. -/
namespace Green33SupportStability
open Finset Green33SupportProfile Green33ForcedCycles Green33CycleProfiles Green33ForcedLift
open scoped Classical Pointwise
variable {M:ℕ+}

def gapFactor (S:Finset (ZMod M)) : ℕ := 25*S.card*min S.card Sᶜ.card

noncomputable def supportCoefficient (S:Finset (ZMod M)):ℝ :=
  Real.sqrt (2*S.card*((M:ℝ)-1)*gapFactor S / (((S.card:ℝ)-1)*gapFactor S-1))

theorem factor_pos (S:Finset (ZMod M)) (two:2≤S.card) (missing:S.card<M.val-1) :
    0<((S.card:ℝ)-1)*gapFactor S-1 := by
  have width:1 ≤ min S.card Sᶜ.card := by rw [le_min_iff,card_compl,ZMod.card];omega
  have d:2≤gapFactor S := (show 2≤25*S.card by omega).trans (Nat.le_mul_of_pos_right _ width)
  have s:(2:ℝ)≤S.card:=by exact_mod_cast two
  have b:(2:ℝ)≤gapFactor S:=by exact_mod_cast d
  have m:=mul_le_mul_of_nonneg_right (show 1≤(S.card:ℝ)-1 by linarith) (Nat.cast_nonneg (α:=ℝ) (gapFactor S))
  linarith

theorem profile_cost (S:Finset (ZMod M)) (two:2≤S.card) (missing:S.card<M.val-1)
    (w:S→ℝ) (fit:Feasible (sumRows (fun i:S=>(i:ZMod M))) w) :
    supportCoefficient S≤∑ i,w i := by
  let ℓ (i:S):ZMod M:=i
  have onS (x:ZMod M) (no:x∉S):projectWeight ℓ w x=0 := by
    have ne (i:S):ℓ i≠x:=fun eq=>no (eq ▸ i.property)
    simp [projectWeight,ne]
  have floor (z:ZMod M):2≤row (projectWeight ℓ w) z := by rw [project_row];exact fit.2 z
  have gap:=quantitative_gap M S (projectWeight ℓ w) 2 two missing onS floor
  rw [project_mass] at gap
  have factor: (gapFactor S:ℝ)=25*(S.card:ℝ)*(min S.card Sᶜ.card:ℕ) := by
    simp only [gapFactor,Nat.cast_mul,Nat.cast_ofNat]
  rw [←factor] at gap
  apply Real.sqrt_le_iff.mpr ⟨sum_nonneg (fun i _=>fit.1 i),?_⟩
  apply (div_le_iff₀ (factor_pos S two missing)).mpr
  linarith only [gap]

theorem coefficient_gain (S:Finset (ZMod M)) (two:2≤S.card) (missing:S.card<M.val-1) :
    Real.sqrt (2*S.card*((M:ℝ)-1)/(S.card-1:ℝ))<supportCoefficient S := by
  have s:1<(S.card:ℝ):=by exact_mod_cast (show 1<S.card by omega)
  have m:1<(M:ℝ):=by exact_mod_cast (show 1<M.val by omega)
  have pos:0<2*(S.card:ℝ)*((M:ℝ)-1):=by positivity
  apply Real.sqrt_lt_sqrt (by positivity)
  apply (div_lt_div_iff₀ (sub_pos.mpr s) (factor_pos S two missing)).mpr
  linarith only [pos]

theorem basis_cost {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (π:G→+ZMod M) (A:Finset G) (full:A+A=univ) (S:Finset (ZMod M))
    (two:2≤S.card) (missing:S.card<M.val-1) (support:∀ a∈A,π a∈S)
    (n:ℕ) (pos:0<n) (fibers:∀ z,n≤(part π univ z).card) :
    supportCoefficient S*Real.sqrt n≤(A.card:ℝ)+S.card/2 := by
  simpa only [Fintype.card_coe] using profile_lower π A full (fun i:S=>(i:ZMod M)) Subtype.val_injective
    (fun x hx=>⟨⟨π x,support x hx⟩,rfl⟩) n pos fibers _ (profile_cost S two missing)

theorem cyclic_basis_cost (M P:ℕ+) (A:Finset (ZMod (M*P))) (full:A+A=univ)
    (S:Finset (ZMod M)) (two:2≤S.card) (missing:S.card<M.val-1) (support:∀ a∈A,reduction M P a∈S) :
    supportCoefficient S*Real.sqrt P≤(A.card:ℝ)+S.card/2 :=
  basis_cost (reduction M P) A full S two missing support P.val P.property (cyclic_fiber_lower M P)

#print axioms factor_pos
#print axioms profile_cost
#print axioms coefficient_gain
#print axioms basis_cost
#print axioms cyclic_basis_cost
end Green33SupportStability
