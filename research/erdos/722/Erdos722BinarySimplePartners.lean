import Erdos722SimplePlaneMembership

/-! # Incidence of two pure tensors and a third simple binary character -/
namespace Erdos722.PlaneSpectrum
open Finset FourPoint IndexTwoMotions IndexFourMotions
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def pure (I : Type*) [Fintype I] [DecidableEq I] := (univ : Finset (I → Fibre)).filter fun m => m≠0 ∧ Simple m

omit [Fintype I] in
theorem mono_nonzero {c : Fibre} {S : Finset I} (hc : c≠0) (hs : S.Nonempty) : monoMask c S≠0 := by
  obtain ⟨i,hi⟩ := hs
  intro eq
  exact hc (by simpa [monoMask,hi] using congrFun eq i)

omit [Fintype I] in
theorem mono_unique {c b : Fibre} {S T : Finset I} (hc : c≠0) (hb : b≠0) (hs : S.Nonempty)
    (eq : monoMask c S=monoMask b T) : c=b ∧ S=T := by
  have sets : S=T := by
    ext i
    have e := congrFun eq i
    by_cases s : i∈S <;> by_cases t : i∈T <;> simp [s,t,monoMask] at e ⊢
    · exact hc e
    · exact hb e.symm
  subst T
  obtain ⟨i,h⟩ := hs
  exact ⟨by simpa [monoMask,h] using congrFun eq i,rfl⟩

omit [Fintype I] in
theorem simple_sum_mono {c b : Fibre} {S T : Finset I} (hc : c≠0) (hb : b≠0) (hs : S.Nonempty) (ht : T.Nonempty) :
    Simple (monoMask c S+monoMask b T) ↔ c=b ∨ S=T := by
  constructor
  · rintro ⟨w,nz,h⟩
    by_cases eq : c=b
    · exact Or.inl eq
    have dsum (a b : Fibre) : dot (a+b) w=dot a w+dot b w := by simp [dot,add_mul];abel
    have line := (by decide +kernel : ∀ a b w : Fibre,a≠0 → b≠0 → w≠0 → dot a w=0 → dot b w=0 → a=b) c b w hc hb nz
    have incl {a e : Fibre} {U V : Finset I} (v : V.Nonempty)
        (no : ¬(dot a w=0 ∧ dot e w=0)) (all : ∀ i,dot (monoMask a U i+monoMask e V i) w=0) : U⊆V := by
      intro i hi
      by_contra off
      have one : dot a w=0 := by simpa [monoMask,hi,off] using all i
      obtain ⟨j,hj⟩ := v
      by_cases hu : j∈U
      · exact no ⟨one,by simpa [monoMask,hu,hj,dsum,one] using all j⟩
      · exact no ⟨one,by simpa [monoMask,hu,hj] using all j⟩
    have bad : ¬(dot c w=0 ∧ dot b w=0) := fun ⟨a,e⟩ => eq (line a e)
    exact Or.inr (Subset.antisymm (incl ht bad h)
      (incl hs (fun ⟨e,a⟩ => bad ⟨a,e⟩) (fun i => by rw [add_comm];exact h i)))
  · rintro (rfl|rfl)
    · obtain ⟨w,nz,perp⟩ := (by decide +kernel : ∀ c : Fibre,∃ w : Fibre,w≠0 ∧ dot c w=0) c
      refine ⟨w,nz,fun i => ?_⟩
      by_cases s : i∈S <;> by_cases t : i∈T <;> simp [monoMask,s,t,fibre_double,dot] at perp ⊢ <;> exact perp
    · have e : monoMask c S+monoMask b S=monoMask (c+b) S := by
        funext i
        by_cases h : i∈S <;> simp [monoMask,h]
      rw [e]
      exact mono_simple _ _

def partners (m : I → Fibre) := (pure I).filter fun n => n≠m ∧ Simple (m+n)
def colours := (univ : Finset Fibre).erase 0
def supports (I : Type*) [Fintype I] [DecidableEq I] := (univ : Finset (Finset I)).erase ∅

theorem partner_count {m : I → Fibre} (mem : m∈pure I) : (partners m).card=2^Fintype.card I := by
  obtain ⟨nz,sm⟩ := (mem_filter.mp mem).2
  obtain ⟨c,hc,S,hs,rfl⟩ := simple_mono nz sm
  let U := (supports I).erase S
  let V := colours.erase c
  let A := U.image (monoMask c)
  let B := V.image (fun b => monoMask b S)
  have inU (T : Finset I) : T∈U ↔ T≠S ∧ T.Nonempty := by simp [U,supports,nonempty_iff_ne_empty]
  have inV (b : Fibre) : b∈V ↔ b≠c ∧ b≠0 := by simp [V,colours]
  have part : partners (monoMask c S)=A∪B := by
    ext n
    constructor
    · intro h
      obtain ⟨pn,ne,sum⟩ := mem_filter.mp h
      obtain ⟨n0,ns⟩ := (mem_filter.mp pn).2
      obtain ⟨b,hb,T,ht,rfl⟩ := simple_mono n0 ns
      rcases (simple_sum_mono hc hb hs ht).mp sum with rfl|rfl
      · exact mem_union_left _ (mem_image.mpr ⟨T,(inU _).mpr ⟨fun e => ne (e ▸ rfl),ht⟩,rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨b,(inV _).mpr ⟨fun e => ne (e ▸ rfl),hb⟩,rfl⟩)
    · intro h
      rcases mem_union.mp h with h|h
      · obtain ⟨T,ht,rfl⟩ := mem_image.mp h
        obtain ⟨ne,nt⟩ := (inU T).mp ht
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,mono_nonzero hc nt,mono_simple ..⟩,
          fun e => ne (mono_unique hc hc nt e).2,(simple_sum_mono hc hc hs nt).mpr (Or.inl rfl)⟩
      · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
        obtain ⟨ne,b0⟩ := (inV b).mp hb
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,mono_nonzero b0 hs,mono_simple ..⟩,
          fun e => ne (mono_unique b0 hc hs e).1,(simple_sum_mono hc b0 hs hs).mpr (Or.inr rfl)⟩
  have disj : Disjoint A B := by
    apply disjoint_left.mpr
    rintro n h k
    obtain ⟨T,ht,rfl⟩ := mem_image.mp h
    obtain ⟨b,hb,eq⟩ := mem_image.mp k
    exact ((inV b).mp hb).1 (mono_unique ((inV b).mp hb).2 hc hs eq).1
  have injA : Set.InjOn (monoMask c) U := fun _ h _ _ e => (mono_unique hc hc ((inU _).mp h).2 e).2
  have injB : Set.InjOn (fun b => monoMask b S) V := fun _ h _ k e => (mono_unique ((inV _).mp h).2 ((inV _).mp k).2 hs e).1
  have vs : c∈colours := by simp [colours,hc]
  have us : S∈supports I := by simp [supports,hs.ne_empty]
  have q : (2:ℕ)≤2^Fintype.card I := by
    obtain ⟨i,_⟩ := hs
    have pos : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
    exact Nat.le_trans (by decide : 2≤2^1) (Nat.pow_le_pow_right (by decide) pos)
  rw [part,card_union_of_disjoint disj,card_image_of_injOn injA,card_image_of_injOn injB,
    card_erase_of_mem us,card_erase_of_mem vs]
  have ccard : colours.card=3 := by decide +kernel
  simp only [supports,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_finset,ccard]
  omega

#print axioms simple_sum_mono
#print axioms partner_count
end
end Erdos722.PlaneSpectrum