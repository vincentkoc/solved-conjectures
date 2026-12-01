import Green51CubicOmissionCoordinates

/-! # The kernel dimension bound for simultaneous genuine cubics -/

open scoped Pointwise

open Finset Green51FibreGraphs
open scoped Classical Pointwise

namespace Green51CubicOmissions

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] {I : Type*} [Fintype I]

noncomputable def vertical (L : K×K →ₗ[F] (I → F)) : K →ₗ[F] (I → F) := L.comp (LinearMap.inr F K K)

theorem zero_count {V W : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W] [DecidableEq W] (L : V →ₗ[F] W) :
    (univ.filter (fun v : V => L v=0)).card=2^(Module.finrank F L.ker) := by
  classical
  have eq : univ.filter (fun v : V => L v=0)=(L.ker : Set V).toFinset := by ext v;simp
  rw [eq,Set.toFinset_card]
  change Fintype.card L.ker=_
  rw [Module.card_eq_pow_finrank (K := F),ZMod.card]

theorem kernel_split (L : K×K →ₗ[F] (I → F)) :
    (univ.filter (fun p : K×K => p.1≠0 ∧ L p=0)).card + 2^(Module.finrank F (vertical L).ker) =
      2^(Module.finrank F L.ker) := by
  classical
  let S := univ.filter (fun p : K×K => L p=0)
  have drop : (S.filter (fun p => p.1=0)).card = (univ.filter (fun v => vertical L v=0)).card := by
    apply card_bij' (fun p _ => p.2) (fun v _ => (0,v))
    · intro p hp;exact Prod.ext ((mem_filter.mp hp).2).symm rfl
    · intro v _;rfl
    · rintro ⟨h,v⟩ hp
      obtain ⟨h0,eq⟩ := mem_filter.mp hp
      change h=0 at eq;subst h
      simp only [S,mem_filter,mem_univ,true_and] at h0
      exact mem_filter.mpr ⟨mem_univ _,h0⟩
    · intro v mem
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp mem).2⟩,rfl⟩
  have total := card_filter_add_card_filter_not (s := S) (fun p => p.1=0)
  have remain : S.filter (fun p => ¬p.1=0)=univ.filter (fun p : K×K => p.1≠0 ∧ L p=0) := by
    ext p;simp [S,and_comm]
  rw [drop,zero_count,remain,add_comm] at total
  exact total.trans (zero_count L)

theorem genuine_lower (u b a z : I → K) (non : ∀ i,u i≠0) [Nonempty I]
    (odd : Algebra.trace F K 1=1) {m : ℕ} (dim : Module.finrank F K=m) :
    2^(2*m-Fintype.card I) ≤ (missed (fun i => cubic (u i) (b i) (a i) (z i))).card+2^(m-1) := by
  classical
  let L := phases u b a
  have not_bot : (vertical L).range ≠ ⊥ := by
    intro bot
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨y,hy⟩ := Algebra.trace_surjective F K 1
    have nonzero : (vertical L (u i*y)) i = 1 := by
      change Algebra.trace F K (((u i*y)+b i*0+a i*0^2)/(u i))=1
      simpa [non i] using hy
    have h : vertical L (u i*y) ∈ (vertical L).range := ⟨_,rfl⟩
    rw [bot] at h
    have eq : vertical L (u i*y)=0 := h
    simpa [eq] using nonzero
  have plus := (vertical L).finrank_range_add_finrank_ker
  have pos := Submodule.one_le_finrank_iff.mpr not_bot
  have bound : Module.finrank F (vertical L).ker ≤ m-1 := by rw [dim] at plus;omega
  have rk := L.finrank_range_add_finrank_ker
  rw [Module.finrank_prod,dim] at rk
  have cod := Submodule.finrank_le L.range
  have codim : Module.finrank F (I→F) = Fintype.card I := by simp
  rw [codim] at cod
  have large : 2*m-Fintype.card I ≤ Module.finrank F L.ker := by omega
  rw [missed_coordinates u b a z non odd]
  have split := kernel_split L
  apply (Nat.pow_le_pow_right (show 0 < 2 by decide) large).trans
  rw [←split]
  apply Nat.add_le_add _ (Nat.pow_le_pow_right (show 0 < 2 by decide) bound)
  apply card_le_card
  intro x hx
  simpa only [mem_filter,mem_univ,true_and,L] using hx

end Green51CubicOmissions

#print axioms Green51CubicOmissions.zero_count
#print axioms Green51CubicOmissions.kernel_split
#print axioms Green51CubicOmissions.genuine_lower
