import MinModulusValidCriticalWindow

/-! Count actual alternative multiplicities on a set, independently of how its elements are labelled. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08366».CriticalProfiles

open Finset Function RandomValidity

noncomputable def realizations {I : Type} [Fintype I] {p : ℕ}
    (n : ℕ) (x : I → ZMod p) : Finset (I → Fin (n+1)) := by
  classical exact univ.filter fun m =>
    (∑ i, (m i).val) = n ∧ (∑ i, ((m i).val : ZMod p) * x i) = ∑ i, x i ∧ ∃ i, (m i).val ≠ 1

theorem mem_realizations {I : Type} [Fintype I] {n p : ℕ} {x : I → ZMod p} {m : I → Fin (n+1)} :
    m ∈ realizations n x ↔
    (∑ i, (m i).val) = n ∧ (∑ i, ((m i).val:ZMod p)*x i) = ∑ i,x i ∧ ∃ i, (m i).val ≠ 1 := by
  classical simp [realizations]

theorem reindex_count {I J : Type} [Fintype I] [Fintype J] {p : ℕ} (n : ℕ)
    (e : I ≃ J) (x : J → ZMod p) :
    (realizations n (x ∘ e)).card = (realizations n x).card := by
  classical
  let equiv : (J → Fin (n+1)) ≃ (I → Fin (n+1)) := e.symm.arrowCongr (Equiv.refl _)
  have eq : (realizations n x).map equiv.toEmbedding = realizations n (x ∘ e) := by
    ext m
    rw [mem_map_equiv]
    simp only [realizations,mem_filter,mem_univ,true_and]
    change ((∑ j, (m (e.symm j)).val) = n ∧
      (∑ j, ((m (e.symm j)).val : ZMod p)*x j) = ∑ j, x j ∧ (∃ j, (m (e.symm j)).val ≠ 1)) ↔ _
    rw [e.symm.sum_comp (fun i => (m i).val)]
    have weighted := e.sum_comp (fun j => ((m (e.symm j)).val : ZMod p)*x j)
    simp only [Equiv.symm_apply_apply] at weighted
    rw [←weighted,←e.sum_comp x]
    simp [e.symm.surjective.exists]
  rw [←eq,card_map]

theorem actual_count {n p : ℕ} (hp : n < p) (x : Fin n → ZMod p) :
    (collisions x).card = (realizations n x).card := by
  classical
  let dev (m : Fin n → Fin (n+1)) (i : Fin n) : ZMod p := ((m i).val:ZMod p)-1
  have inj : Injective dev := by
    intro m t eq
    funext i
    apply Fin.ext
    have h := sub_left_inj.mp (congrFun eq i : ((m i).val:ZMod p)-1=((t i).val:ZMod p)-1)
    have mod := (ZMod.natCast_eq_natCast_iff ..).mp h
    change (m i).val % p = (t i).val % p at mod
    rwa [Nat.mod_eq_of_lt (by have := (m i).isLt; omega),Nat.mod_eq_of_lt (by have := (t i).isLt; omega)] at mod
  have eq : (realizations n x).image dev = collisions x := by
    ext v
    constructor
    · intro h
      obtain ⟨m,hm,rfl⟩ := mem_image.mp h
      obtain ⟨sum,hit,i,ne⟩ := mem_realizations.mp hm
      let t : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (m i).val)
      have val (i) : t i = (m i).val := rfl
      have profile : t ∈ profiles n n := mem_profiles.mpr (by simpa [val] using sum)
      have nonz : dev m ≠ 0 := by
        intro zero
        let ones' : Fin n → Fin (n+1) := fun _ => ⟨1,by have := Fin.pos i; omega⟩
        have dz : dev ones' = 0 := funext (fun j => by simp [dev,ones'])
        exact ne (congrArg (fun f : Fin n → Fin (n+1) => (f i).val) (inj (zero.trans dz.symm)))
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨nonz,mem_image.mpr ⟨t,profile,rfl⟩⟩,
        by simp [dev,sub_mul,sum_sub_distrib,hit]⟩
    · intro h
      obtain ⟨wv,hit⟩ := mem_filter.mp h
      obtain ⟨nonz,wv'⟩ := mem_erase.mp wv
      obtain ⟨t,ht,rfl⟩ := mem_image.mp wv'
      let m : Fin n → Fin (n+1) := fun i => ⟨t i, Nat.lt_succ_of_le (entry_bound ht i)⟩
      have hit' : (∑ i, (t i:ZMod p)*x i) = ∑ i,x i := by
        simpa [mask,sub_mul,sum_sub_distrib,sub_eq_zero] using hit
      have ne : ∃ i, t i ≠ 1 := by
        by_contra! all
        exact nonz (funext (fun i => by simp [mask,all]))
      exact mem_image.mpr ⟨m, mem_realizations.mpr ⟨mem_profiles.mp ht,hit',ne⟩,rfl⟩
  rw [←eq,card_image_of_injective _ inj]

noncomputable def setProfileCount {p : ℕ} (n : ℕ) (A : Finset (ZMod p)) : ℕ :=
  (realizations n (fun a : A => (a.val : ZMod p))).card

theorem label_profiles {n p : ℕ} [NeZero p] (hp : n<p) {x : Fin n → ZMod p}
    {A : Finset (ZMod p)} (hx : x ∈ labels n A) : (collisions x).card = setProfileCount n A := by
  classical
  obtain ⟨inj,eq⟩ := (mem_filter.mp hx).2
  have mem (i) : x i ∈ A := eq ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
  let f : Fin n → A := fun i => ⟨x i, mem i⟩
  have bij : Bijective f := by
    refine ⟨fun i j h => inj (congrArg Subtype.val h),?_⟩
    rintro ⟨a,ha⟩
    obtain ⟨i,_,hi⟩ := mem_image.mp (eq.symm ▸ ha : a ∈ supportSet x)
    exact ⟨i,Subtype.ext hi⟩
  let e := Equiv.ofBijective f bij
  exact (actual_count hp x).trans (reindex_count n e (fun a : A => a.val))

#print axioms Arxiv.«2607.08366».CriticalProfiles.reindex_count
#print axioms Arxiv.«2607.08366».CriticalProfiles.actual_count
#print axioms Arxiv.«2607.08366».CriticalProfiles.label_profiles

end Arxiv.«2607.08366».CriticalProfiles
