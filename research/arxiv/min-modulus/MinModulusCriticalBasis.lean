import MinModulusFullProfiles
import MinModulusCriticalFibers

/-! A rank-deficient tuple of distinct witnesses has a basis coming from a table missing a pattern. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08366».CriticalProfiles

open Finset Submodule Module RandomValidity

theorem row_basis {K : Type} [Field K] {k n r : ℕ} (v : Matrix (Fin k) (Fin n) K)
    (rank : v.rank = r) : ∃ a : Fin r → Fin k, Function.Injective a ∧
      span K (Set.range (fun i => v (a i))) = span K (Set.range v.row) := by
  classical
  obtain ⟨ι,t,ht,hs,hi⟩ := exists_linearIndependent' K v.row
  let := Fintype.ofInjective t ht
  have count : Fintype.card ι = r := by
    rw [← finrank_span_eq_card hi,hs,← Matrix.rank_eq_finrank_span_row, rank]
  let e := (Fintype.equivFinOfCardEq count).symm
  refine ⟨t ∘ e, ht.comp e.injective, ?_⟩
  change span K (Set.range ((v.row ∘ t) ∘ e)) = _
  rw [e.surjective.range_comp,hs]

theorem table_of_rows {r n p : ℕ} (v : Fin r → Fin n → ZMod p)
    (hv : ∀ i, v i ∈ witnesses n p) :
    ∃ T : Table r n, Balanced T ∧ deviations T = v := by
  classical
  have profile (i) : ∃ m ∈ profiles n n, mask p m = v i :=
    mem_image.mp (mem_erase.mp (hv i)).2
  choose m hm he using profile
  let T : Table r n := fun j i => ⟨m i j, Nat.lt_succ_of_le (entry_bound (hm i) j)⟩
  exact ⟨T,fun i => mem_profiles.mp (hm i), funext he⟩

theorem poor_basis {k n p r : ℕ} [Fact p.Prime] (v : Matrix (Fin k) (Fin n) (ZMod p))
    (hn : 3 ≤ n) (hp : 2*n+r+4 < p) (rank : v.rank=r) (hr : r<k)
    (distinct : Function.Injective v.row) (mem : ∀ i, v i ∈ witnesses n p) :
    ∃ T ∈ poor r n, ∀ i, v i ∈ span (ZMod p) (Set.range (deviations (p:=p) T)) := by
  classical
  obtain ⟨a,_,hs⟩ := row_basis v rank
  obtain ⟨T,bal,hT⟩ := table_of_rows (fun i => v (a i)) (fun i => mem (a i))
  have sub (i) : v i ∈ span (ZMod p) (Set.range (deviations (p:=p) T)) := by
    rw [hT,hs]
    exact subset_span (Set.mem_range_self i)
  refine ⟨T,mem_filter.mpr ⟨mem_univ _, bal, ?_⟩,sub⟩
  intro rich
  have surj : Function.Surjective a := by
    intro i
    obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun (ZMod p)).mp (sub i)
    have atcol (j) := congrFun hc j
    obtain zero | ⟨t,eq⟩ := no_extra_row hp _ (rich_patterns hn rich) (v i)
      (witness_admissible (mem i)) c (fun j => by simpa using (atcol j).symm)
    · exact ((mem_erase.mp (mem i)).1 zero).elim
    · exact ⟨t,distinct (by change v (a t) = v i; rw [hT] at eq; exact eq.symm)⟩
  have := Fintype.card_le_of_surjective a surj
  simp only [Fintype.card_fin] at this
  omega

#print axioms Arxiv.«2607.08366».CriticalProfiles.row_basis
#print axioms Arxiv.«2607.08366».CriticalProfiles.table_of_rows
#print axioms Arxiv.«2607.08366».CriticalProfiles.poor_basis

end Arxiv.«2607.08366».CriticalProfiles
