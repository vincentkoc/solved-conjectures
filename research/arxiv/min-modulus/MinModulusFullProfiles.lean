import MinModulusRareTables
import MinModulusAnchorProfiles

/-! All nontrivial weak compositions give the original modular validity event. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08366».CriticalProfiles

open Finset RandomValidity

def mask {n : ℕ} (p : ℕ) (m : Fin n →₀ ℕ) (j : Fin n) : ZMod p := (m j : ZMod p)-1

noncomputable def witnesses (n p : ℕ) : Finset (Fin n → ZMod p) := by
  classical exact ((profiles n n).image (mask p)).erase 0

theorem mask_inj {p n : ℕ} (hn : n < p) : Set.InjOn (mask (n:=n) p) ↑(profiles n n) := by
  intro m hm t ht eq
  ext i
  have h := congrFun eq i
  change (m i : ZMod p)-1 = (t i : ZMod p)-1 at h
  have h' := (ZMod.natCast_eq_natCast_iff ..).mp (sub_left_inj.mp h)
  change m i % p = t i % p at h'
  rwa [Nat.mod_eq_of_lt ((entry_bound hm i).trans_lt hn), Nat.mod_eq_of_lt ((entry_bound ht i).trans_lt hn)] at h'

theorem zero_mem_masks (n p : ℕ) : 0 ∈ (profiles n n).image (mask p) := by
  classical
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 1)
  have val (i) : m i = 1 := by simp [m]
  exact mem_image.mpr ⟨m,mem_profiles.mpr (by simp [val]),funext (fun i => by simp [mask,val])⟩

theorem witnesses_card {n p : ℕ} (hp : n < p) :
    (witnesses n p).card = (n+n-1).choose n - 1 := by
  classical
  rw [witnesses,card_erase_of_mem (zero_mem_masks n p),card_image_of_injOn (mask_inj hp),profile_count]

theorem bad_iff_hit {n p : ℕ} (hp : n < p) (x : Fin n → ZMod p) :
    ¬indexedValid x ↔ ∃ v ∈ witnesses n p, ∑ j, v j*x j = 0 := by
  classical
  constructor
  · intro h
    simp only [indexedValid,not_forall] at h
    obtain ⟨m,hm,he,i,hi⟩ := h
    let t : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm m
    have val (j) : t j = m j := by simp [t]
    have ht : t ∈ profiles n n := mem_profiles.mpr (by simpa [val] using hm)
    have nonz : mask p t ≠ 0 := by
      intro hz
      have e := congrFun hz i
      change (t i : ZMod p)-1=0 at e
      have hpos : 0 < n := Fin.pos i
      have hcast : (t i : ZMod p) = ((1:ℕ):ZMod p) := by simpa using sub_eq_zero.mp e
      have rem := (ZMod.natCast_eq_natCast_iff ..).mp hcast
      change (t i)%p = 1%p at rem
      rw [Nat.mod_eq_of_lt ((entry_bound ht i).trans_lt hp),Nat.mod_eq_of_lt (by omega : 1 < p),val] at rem
      exact hi rem
    refine ⟨mask p t, mem_erase.mpr ⟨nonz,mem_image_of_mem _ ht⟩, ?_⟩
    simpa [mask,val,sub_mul,sum_sub_distrib,he]
  · rintro ⟨v,hv,hit⟩
    obtain ⟨nonz,hv'⟩ := mem_erase.mp hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv'
    apply invalid_of_profile (m:=fun i => t i) (mem_profiles.mp ht) _ hit
    by_contra! all
    exact nonz (funext (fun i => by simp [mask, all]))

theorem witness_admissible {n p : ℕ} {w : Fin n → ZMod p} (hw : w ∈ witnesses n p) (j : Fin n) :
    Admissible p n (w j) := by
  classical
  obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_erase.mp hw).2
  have bound := entry_bound ht j
  exact ⟨(t j : ℤ)-1,by omega,by omega, by simp [mask]⟩

#print axioms Arxiv.«2607.08366».CriticalProfiles.mask_inj
#print axioms Arxiv.«2607.08366».CriticalProfiles.zero_mem_masks
#print axioms Arxiv.«2607.08366».CriticalProfiles.witnesses_card
#print axioms Arxiv.«2607.08366».CriticalProfiles.bad_iff_hit
#print axioms Arxiv.«2607.08366».CriticalProfiles.witness_admissible

end Arxiv.«2607.08366».CriticalProfiles
