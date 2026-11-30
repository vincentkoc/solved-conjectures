import Green51SparseObstructionFrontier
import Green51FibreSizeIntervals

/-! # The three exact affine dimensions allowed by small omission budgets -/

open scoped Pointwise

open Finset Real Filter Module Green53ParityThreshold Green50Sharp
open scoped Classical Pointwise Topology
namespace Green51ShellCompletions

def dimensions (n : ℕ) (α : ℝ) (M : ℕ) : Set ℕ :=
  {d | ∃ A : Finset (𝔽₂ n),α ≤ (A.dens : ℝ) ∧
    (A+A)ᶜ.card ≤ M ∧ maxCosetDim F (𝔽₂ n) ↑(A+A) = d}

theorem small_dimension {n : ℕ} (A : Finset (𝔽₂ n)) (small : (A+A)ᶜ.card ≤ n) :
    n - 1 ≤ maxCosetDim F (𝔽₂ n) ↑(A+A) := by
  obtain ⟨S,sub,hi⟩ := small_complement (A+A)ᶜ small
  apply (show n-1 ≤ finrank F S.direction by omega).trans
  apply le_csSup
  · refine ⟨n,?_⟩
    rintro _ ⟨P,_,rfl⟩
    simpa [𝔽₂,𝔽] using Submodule.finrank_le P.direction
  · exact ⟨S,by simpa using sub,rfl⟩

theorem one_hole (n : ℕ) (hn : 6 ≤ n) :
    ∃ A : Finset (𝔽₂ n),(A.dens : ℝ) = 1/2 ∧ (A+A)ᶜ.card = 1 ∧
      maxCosetDim F (𝔽₂ n) ↑(A+A) = n-1 := by
  classical
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  have row := Green51PossibleRootFibres.quarter_sizes j
  have extended := Green51PossibleRootFibres.grow_row row
    (show 16*2^j ≤ 32*2^j by omega) (show 2*(32*2^j) ≤ 2^(6+j) by rw [pow_add];norm_num;omega)
  obtain ⟨A,u,size,_,_,only⟩ := extended
  have holes : (A+A)ᶜ = {u} := by rw [only];ext x;simp
  refine ⟨A,?_,by rw [holes,card_singleton],le_antisymm ?_ (small_dimension A (by rw [holes,card_singleton];omega))⟩
  · rw [nnratCast_dens,size]
    simp only [𝔽₂,𝔽,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [pow_add];norm_num;field_simp <;> norm_num
  · apply csSup_le
    · exact ⟨0,⊥,by simp,by simp⟩
    · rintro _ ⟨S,sub,rfl⟩
      by_cases bot : S = ⊥
      · rw [bot,AffineSubspace.direction_bot];simp
      · have ne := (AffineSubspace.nonempty_iff_ne_bot S).mpr bot
        have proper : S.direction ≠ ⊤ := by
          intro top
          have eq := (AffineSubspace.direction_eq_top_iff_of_nonempty ne).mp top
          have mem := sub (show u ∈ S by rw [eq];trivial)
          rw [only] at mem
          exact notMem_erase _ _ mem
        have lt := Submodule.finrank_lt proper
        have dim : finrank F (𝔽₂ (6+j)) = 6+j := by simp [𝔽₂,𝔽]
        rw [dim] at lt
        omega

theorem three_phases {c : ℝ} (lower : 1/√(2*π) < c) (upper : 2*π*c^2 < 2) :
    ∃ K : ℕ,0 < K ∧ ∀ᶠ n : ℕ in atTop,∀ M : ℕ,M*K < n^2 →
      IsLeast (dimensions n (1/2-c/√(n:ℝ)) M) (if M = 0 then n else if M ≤ n then n-1 else n-2) := by
  classical
  obtain ⟨K,pos,law⟩ := sparse_frontier lower upper
  refine ⟨K,pos,?_⟩
  filter_upwards [law,eventually_ge_atTop (6 : ℕ)] with n stage big
  intro M budget
  have cp : 0 ≤ c := (lt_trans (by positivity) lower).le
  have α : 1/2-c/√(n:ℝ) ≤ 1/2 := sub_le_self _ (by positivity)
  split_ifs with zero small
  · subst M
    constructor
    · refine ⟨univ,α.trans (by simp <;> norm_num),by simp,?_⟩
      rw [show (univ : Finset (𝔽₂ n))+univ = univ by simp,coe_univ,maxCosetDim_univ]
      simp [𝔽₂,𝔽]
    · rintro _ ⟨A,_,hc,rfl⟩
      have empty := card_eq_zero.mp (Nat.le_zero.mp hc)
      have full : A+A = univ := by simpa using congrArg (fun Y : Finset (𝔽₂ n) => Yᶜ) empty
      rw [full,coe_univ,maxCosetDim_univ];simp [𝔽₂,𝔽]
  · obtain ⟨A,dense,hole,dim⟩ := one_hole n big
    exact ⟨⟨A,dense ▸ α,by omega,dim⟩,fun _ ⟨B,_,cap,eq⟩ => eq ▸ small_dimension B (cap.trans small)⟩
  · exact stage M (by omega) budget

end Green51ShellCompletions

#print axioms Green51ShellCompletions.dimensions
#print axioms Green51ShellCompletions.small_dimension
#print axioms Green51ShellCompletions.one_hole
#print axioms Green51ShellCompletions.three_phases
