import MinModulusValidSetBound

/-! # A union bound over all nonconstant multiplicity profiles -/

open Finset Function
namespace Arxiv.«2607.08366».RandomValidity

noncomputable def ones (n : ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 1)

theorem ones_apply {n : ℕ} (i : Fin n) : ones n i=1 := rfl

noncomputable def alternatives (n : ℕ) := (profiles n n).erase (ones n)

theorem alternatives_count (n : ℕ) :
    (alternatives n).card=(2*n-1).choose n-1 := by
  have hm : ones n ∈ profiles n n := mem_profiles.mpr (by simp [ones_apply])
  rw [alternatives,card_erase_of_mem hm,profile_count,two_mul]

noncomputable def plane {n p : ℕ} [NeZero p] (m : Fin n →₀ ℕ) :=
  (univ : Finset (Fin n → ZMod p)).filter (fun x => dotMap (fun i => (m i:ZMod p)-1) x=0)

theorem plane_count {n p : ℕ} [Fact p.Prime] (hn : 0<n) (h : n<p)
    {m : Fin n →₀ ℕ} (hm : m ∈ alternatives n) : p*(plane (p:=p) m).card=p^n := by
  apply dot_count
  obtain ⟨hne,hm⟩ := mem_erase.mp hm
  by_contra! hall
  apply hne
  ext i
  rw [ones_apply]
  have he : (m i:ZMod p)=(1:ℕ) := by simpa only [Nat.cast_one] using sub_eq_zero.mp (hall i)
  have mod := (ZMod.natCast_eq_natCast_iff ..).mp he
  change m i % p = 1 % p at mod
  simpa only [Nat.mod_eq_of_lt ((entry_bound hm i).trans_lt h),Nat.mod_eq_of_lt (by omega : 1<p)] using mod

theorem exists_bad_profile {n p : ℕ} [NeZero p] {v : Fin n → ZMod p} (hv : ¬indexedValid v) :
    ∃ m ∈ alternatives n, v ∈ plane m := by
  classical
  simp only [indexedValid,not_forall] at hv
  obtain ⟨f,h⟩ := hv
  push Not at h
  obtain ⟨hs,he,i,hi⟩ := h
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm f
  have neq : m ≠ ones n := fun e => hi (congrArg (fun a : Fin n →₀ ℕ => a i) e)
  refine ⟨m,mem_erase.mpr ⟨neq,mem_profiles.mpr hs⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  change ∑ i, ((f i:ZMod p)-1)*v i=0
  simpa only [sub_mul,one_mul,sum_sub_distrib,sub_eq_zero] using he

noncomputable def invalidSets (n p : ℕ) [NeZero p] : Finset (Finset (ZMod p)) := by
  classical
  exact (univ.powersetCard n).filter (fun A => ¬ IsValidMod A)

theorem invalid_set_bound {n p : ℕ} [Fact p.Prime] (hn : 0<n) (hp : n<p) :
    p*((invalidSets n p).card*n.factorial) ≤ ((2*n-1).choose n-1)*p^n := by
  classical
  have sub : labelled n (invalidSets n p) ⊆ (alternatives n).biUnion (plane (p:=p)) := by
    intro v hv
    obtain ⟨A,hA,hv⟩ := mem_biUnion.mp hv
    obtain ⟨hi,he⟩ := (mem_filter.mp hv).2
    have bad : ¬indexedValid v := by
      intro h
      let e : Fin n ↪ ZMod p := ⟨v,hi⟩
      have ok := (indexed_iff e).mpr h
      rw [map_eq_image] at ok
      change IsValidMod (supportSet v) at ok
      rw [he] at ok
      exact (mem_filter.mp hA).2 ok
    exact mem_biUnion.mpr (exists_bad_profile bad)
  have h := Nat.mul_le_mul_left p ((card_le_card sub).trans card_biUnion_le)
  rw [labelled_count (invalidSets n p) (fun A hA => (mem_powersetCard.mp (mem_filter.mp hA).1).2),mul_sum,
    sum_congr rfl (fun m hm => plane_count hn hp hm)] at h
  simpa [alternatives_count] using h

end Arxiv.«2607.08366».RandomValidity

#print axioms Arxiv.«2607.08366».RandomValidity.ones_apply
#print axioms Arxiv.«2607.08366».RandomValidity.alternatives_count
#print axioms Arxiv.«2607.08366».RandomValidity.plane_count
#print axioms Arxiv.«2607.08366».RandomValidity.exists_bad_profile
#print axioms Arxiv.«2607.08366».RandomValidity.invalid_set_bound
