import Green33CyclicProperSupport
import Green33QuotientSupportTransfer

/-! Strict inequalities on finite nonnegative profile programs give a positive
gap uniform over every lift with the same quotient support. -/
namespace Green33SupportProfile
open Finset Green33ForcedCycles Green33CycleProfiles Green33ForcedLift
open scoped Classical Pointwise
variable {I Z : Type*} [Fintype I]

theorem profile_gap (R : Z→Finset (I×I)) (r : ℝ)
    (strict : ∀ w:I→ℝ, Feasible R w → r<∑ i,w i) :
    ∃ c:ℝ,r<c ∧ ∀ w:I→ℝ,Feasible R w → c≤∑ i,w i := by
  let box:=Set.univ.pi (fun _:I=>Set.Icc (0:ℝ) (r+1))
  let rows:Set (I→ℝ):=⋂ z:Z,{w | 2≤∑ p∈R z,w p.1*w p.2}
  have compact : IsCompact box := isCompact_univ_pi (fun _=>isCompact_Icc)
  have closed : IsClosed rows := by
    apply isClosed_iInter
    intro z
    apply isClosed_le continuous_const
    fun_prop
  let T:=box∩rows
  have fit (w:I→ℝ) (hw:w∈T) : Feasible R w :=
    ⟨fun i=>(hw.1 i (Set.mem_univ i)).1,Set.mem_iInter.mp hw.2⟩
  have mem (w:I→ℝ) (hw:Feasible R w) (small : (∑ i,w i)≤r+1) : w∈T := by
    refine ⟨fun i _=>⟨hw.1 i,?_⟩,Set.mem_iInter.mpr hw.2⟩
    exact (single_le_sum (fun j _=>hw.1 j) (mem_univ i)).trans small
  by_cases ex:T.Nonempty
  · have cont : Continuous (fun w:I→ℝ=>∑ i,w i) := by fun_prop
    obtain ⟨u,hu,least⟩:=(compact.inter_right closed).exists_isMinOn ex cont.continuousOn
    refine ⟨min (∑ i,u i) (r+1),lt_min (strict u (fit u hu)) (by linarith),fun w hw=>?_⟩
    by_cases small:(∑ i,w i)≤r+1
    · exact (min_le_left ..).trans (least (mem w hw small))
    · exact (min_le_right ..).trans (le_of_not_ge small)
  · refine ⟨r+1,by linarith,fun w hw=>?_⟩
    by_contra! small
    exact ex ⟨w,mem w hw small.le⟩

variable {M : ℕ+}
theorem cyclic_profile_gap (S : Finset (ZMod M)) (two : 2≤S.card) (missing : S.card<M.val-1) :
    ∃ c:ℝ,Real.sqrt (2*S.card*((M:ℝ)-1)/(S.card-1:ℝ))<c ∧
      ∀ w:S→ℝ,Feasible (sumRows (fun i:S=>(i:ZMod M))) w → c≤∑ i,w i := by
  let ℓ (i:S) : ZMod M := i
  apply profile_gap
  intro w fit
  have outside (x:ZMod M) (no:x∉S) : projectWeight ℓ w x=0 := by
    have ne (i:S) : ℓ i≠x := fun eq=>no (eq ▸ i.property)
    simp [projectWeight,ne]
  have good (z:ZMod M) : 2≤row (projectWeight ℓ w) z := by rw [project_row];exact fit.2 z
  have q:=cyclic_strict_floor M S (projectWeight ℓ w) 2 (by norm_num) outside good two missing
  rw [project_mass] at q
  have denom : 0<(S.card:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<S.card by omega))
  have sq : 2*S.card*((M:ℝ)-1)/(S.card-1:ℝ)<(∑ i,w i)^2 := (div_lt_iff₀ denom).mpr (by linarith only [q])
  have nn:0≤∑ i,w i := sum_nonneg (fun i _=>fit.1 i)
  have nonneg : 0≤2*S.card*((M:ℝ)-1)/(S.card-1:ℝ) := by
    have m:(1:ℝ)≤M := by exact_mod_cast M.property
    positivity
  exact (Real.sqrt_lt' (by nlinarith only [nn,nonneg.trans_lt sq])).mpr sq

theorem cyclic_basis_gap (S : Finset (ZMod M)) (two : 2≤S.card) (missing : S.card<M.val-1) :
    ∃ c:ℝ,Real.sqrt (2*S.card*((M:ℝ)-1)/(S.card-1:ℝ))<c ∧
      ∀ {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (π:G→+ZMod M) (A:Finset G),
        A+A=univ → (∀ a∈A,π a∈S) → ∀ n:ℕ,0<n → (∀ z,n≤(part π univ z).card) →
          c*Real.sqrt n≤(A.card:ℝ)+S.card/2 := by
  obtain ⟨c,large,all⟩:=cyclic_profile_gap S two missing
  refine ⟨c,large,?_⟩
  intro G _ _ _ π A full support n pos fibers
  simpa only [Fintype.card_coe] using profile_lower π A full (fun i:S=>(i:ZMod M)) Subtype.val_injective
    (fun a ha=>⟨⟨π a,support a ha⟩,rfl⟩) n pos fibers c all

#print axioms profile_gap
#print axioms cyclic_profile_gap
#print axioms cyclic_basis_gap
end Green33SupportProfile
