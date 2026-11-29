import Erdos722CanonicalLocalMaskPairs
import Erdos722EveryPlaneQuotient

/-! # Distinct canonical mask pairs give distinct actual local subgroups -/
namespace Erdos722.PlaneSpectrum
open Finset FourPoint IndexTwoMotions IndexFourMotions

theorem unpack_injective : Function.Injective unpack := fun x y h =>
  (pack_unpack x).symm.trans ((congrArg pack h).trans (pack_unpack y))

theorem unpack_zero : unpack 0=0 := by decide +kernel

theorem matrix_onto (a b : CharCode) : Function.Surjective (matrix a b) ↔ a≠0 ∧ b≠0 ∧ a≠b := by
  let F := matrix a b
  constructor
  · intro onto
    obtain ⟨x,h⟩ := onto (1,0)
    obtain ⟨y,k⟩ := onto (0,1)
    have x1 : form (unpack a) x=1 := congrArg Prod.fst h
    have x2 : form (unpack b) x=0 := congrArg Prod.snd h
    have y2 : form (unpack b) y=1 := congrArg Prod.snd k
    refine ⟨fun z => ?_,fun z => ?_,fun z => ?_⟩
    · simp [z,unpack_zero,form_zero_mask] at x1
    · simp [z,unpack_zero,form_zero_mask] at y2
    · rw [z,x2] at x1;exact zero_ne_one x1
  · rintro ⟨an,bn,diff⟩
    have na : unpack a≠0 := fun h => an (unpack_injective (h.trans unpack_zero.symm))
    obtain ⟨x,hx⟩ := form_active na
    by_contra miss
    change ¬∀ y,∃ v,F v=y at miss
    obtain ⟨z,hz⟩ := Classical.not_forall.mp miss
    have outside : z∉F.range := fun ⟨v,eq⟩ => hz ⟨v,eq⟩
    have fn : F x≠0 := fun h => hx (congrArg Prod.fst h)
    have fx : F x=(1,(F x).2) := Prod.ext ((by decide : ∀ i : ZMod 2,i≠0 → i=1) _ hx) rfl
    have line (v : Word) : F v=0 ∨ F v=F x := (plane_line F.range fn ⟨x,rfl⟩ outside _).mp ⟨v,rfl⟩
    have test (v : Word) : form (unpack b) v=(F x).2*form (unpack a) v := by
      rcases line v with h|h
      · exact (congrArg Prod.snd h).trans (by rw [show form (unpack a) v=0 from congrArg Prod.fst h,mul_zero];rfl)
      · exact (congrArg Prod.snd h).trans (by rw [show form (unpack a) v=1 from congrArg Prod.fst (h.trans fx),mul_one])
    rcases (by decide : ∀ i : ZMod 2,i=0 ∨ i=1) (F x).2 with h|h
    · apply bn (unpack_injective ((form_injective ?_).trans unpack_zero.symm))
      rw [form_zero_mask]
      apply AddMonoidHom.ext
      intro v
      simpa only [h,zero_mul,AddMonoidHom.zero_apply] using test v
    · apply diff (unpack_injective (form_injective ?_))
      apply AddMonoidHom.ext
      intro v
      simpa only [h,one_mul] using (test v).symm

private theorem code_nonzero {a b z : CharCode} (h : a≠0 ∧ b≠0 ∧ a≠b) (m : codeMember a b z) : z≠0 := by
  rcases m with rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · have f : ∀ a b : CharCode,a≠b → third a b≠0 := by decide +kernel
    exact f a b h.2.2

theorem kernel_iff_triple {a b r s : CharCode} (h : Function.Surjective (matrix a b))
    (k : Function.Surjective (matrix r s)) :
    (matrix a b).ker=(matrix r s).ker ↔ ∀ z,codeMember a b z ↔ codeMember r s z := by
  have test {a b z : CharCode} (onto : Function.Surjective (matrix a b)) (nz : z≠0) :
      (∀ x,matrix a b x=0 → form (unpack z) x=0) ↔ codeMember a b z :=
    (mask_annihilator _ _ _ onto (fun eq => nz (unpack_injective (eq.trans unpack_zero.symm)))).trans (member_unpacked ..).symm
  constructor
  · intro eq z
    by_cases nz : z=0
    · subst z
      exact iff_of_false (fun m => code_nonzero ((matrix_onto ..).mp h) m rfl) (fun m => code_nonzero ((matrix_onto ..).mp k) m rfl)
    · rw [←test h nz,←test k nz]
      have same (x : Word) : matrix a b x=0 ↔ matrix r s x=0 := SetLike.ext_iff.mp eq x
      simp only [same]
  · intro eq
    apply SetLike.ext
    intro x
    have first {a b r s : CharCode} (sur : Function.Surjective (matrix a b)) (sur' : Function.Surjective (matrix r s))
        (e : ∀ z,codeMember a b z → codeMember r s z) (hx : matrix r s x=0) : matrix a b x=0 := by
      obtain ⟨an,bn,_⟩ := (matrix_onto ..).mp sur
      exact Prod.ext ((test sur' an).mpr (e a (Or.inl rfl)) x hx) ((test sur' bn).mpr (e b (Or.inr (Or.inl rfl))) x hx)
    exact ⟨first k h (fun z => (eq z).mpr),first h k (fun z => (eq z).mp)⟩

theorem ordered_onto {a b : CharCode} (h : ordered a b) : Function.Surjective (matrix a b) := by
  obtain ⟨ha,ab,_⟩ := h
  exact (matrix_onto ..).mpr ⟨ne_of_gt (show (0:CharCode)<a from ha),ne_of_gt (show (0:CharCode)<b from ha.trans ab),ne_of_lt (show a<b from ab)⟩

theorem mem_localPlanes (p : CharCode×CharCode) : p∈localPlanes ↔ ordered p.1 p.2 := by
  simp only [localPlanes,mem_filter,mem_univ,true_and]

set_option maxRecDepth 20000 in
theorem distinct_local_kernels : Set.InjOn (fun p : CharCode×CharCode => (matrix p.1 p.2).ker) localPlanes := by
  rintro ⟨a,b⟩ ab ⟨r,s⟩ rs eq
  change (a,b)∈localPlanes at ab
  change (r,s)∈localPlanes at rs
  have A := (mem_localPlanes (a,b)).mp ab
  have B := (mem_localPlanes (r,s)).mp rs
  exact canonical_unique A B ((kernel_iff_triple (ordered_onto A) (ordered_onto B)).mp eq)

#print axioms kernel_iff_triple
#print axioms distinct_local_kernels
end Erdos722.PlaneSpectrum
