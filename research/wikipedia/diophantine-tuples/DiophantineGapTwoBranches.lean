import DiophantineOriginalCounting

/-! # The single branch of a Diophantine pair differing by two -/

open Finset
namespace DiophantineTuple.RegularDescent

theorem gap_two_seeds (a : ℕ) : seeds a (a+2) = {0} := by
  classical
  ext e
  simp only [seeds,mem_filter,mem_range,mem_singleton]
  constructor
  · rintro ⟨he,⟨s,hs⟩,⟨t,ht⟩⟩
    by_contra h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    have hk : k ≤ a+1 := by omega
    have hks : k ≤ s := by
      by_contra! h
      have hsq := Nat.mul_self_lt_mul_self h
      nlinarith only [hs,hk,hsq,Nat.mul_le_mul_left k hk]
    have hst : s < t := by
      by_contra! h
      have hsq := Nat.mul_self_le_mul_self h
      nlinarith only [hs,ht,hsq]
    have h2 : s+2 ≤ t := by
      by_contra! hh
      have ht' : t=s+1 := by omega
      rw [ht'] at ht
      have hz : 2*(k+1)=2*s+1 := by nlinarith only [ht,hs]
      omega
    have hsq := Nat.mul_self_le_mul_self h2
    nlinarith only [ht,hs,hks,hsq]
  · rintro rfl
    simp [Compatible]

theorem gap_two_complete {a : ℕ} (ha : 0<a) (c : ℕ) (hc : a+2<c) :
    IsIntegralDiophantineTuple {a,a+2,c} ↔
      ∃! k : ℕ, (regularExtension a (a+2))^[k] 0=c := by
  have hr : IsSquare (a*(a+2)+1) := ⟨a+1,by ring⟩
  rw [complete_triple ha (by omega : a<a+2) hc hr]
  constructor
  · rintro ⟨⟨e,k⟩,⟨he,hec,hk⟩,hu⟩
    have hs : e ∈ seeds a (a+2) := by
      classical
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),hec⟩
    rw [gap_two_seeds,mem_singleton] at hs
    subst e
    exact ⟨k,hk,fun l hl => congrArg Prod.snd (hu (0,l) ⟨he,hec,hl⟩)⟩
  · rintro ⟨k,hk,_⟩
    have hz : Compatible a (a+2) 0 := by simp [Compatible]
    refine ⟨(0,k),⟨Nat.zero_le _,hz,hk⟩,?_⟩
    rintro ⟨f,l⟩ ⟨hf,_,hl⟩
    obtain ⟨h1,h2⟩ := orbit_unique ha hf (Nat.zero_le _) l k (hl.trans hk.symm)
    exact Prod.ext h1 h2

end DiophantineTuple.RegularDescent
#print axioms DiophantineTuple.RegularDescent.gap_two_seeds
#print axioms DiophantineTuple.RegularDescent.gap_two_complete
