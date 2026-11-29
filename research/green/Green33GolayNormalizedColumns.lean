import Green33GolayCoordinateSlots

/-! The off-center uniqueness of unordered sums forces all six slots
of a systematic 22-label set to be occupied. -/
namespace Green33GolayAffine
open Finset
open scoped Pointwise

def Rigid (B : Finset V) : Prop :=
  ∀ a∈B, ∀ b∈B, ∀ c∈B, ∀ d∈B, a+b≠0 → a+b=c+d → a=c ∨ a=d

structure Systematic (B : Finset V) : Prop where
  size : B.card=22
  base : units⊆B
  neg : ∀ x∈B,-x∈B
  rigid : Rigid B

private theorem far {B : Finset V} (h : Systematic B) {v w:V} (hv : v∈B) (out : v∉units)
    (hw : w∈B) (nz : v+w≠0) : 3≤weight (v+w) := by
  by_contra! small
  obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp (low_sum _ (by omega : weight (v+w)≤2))
  rcases h.rigid v hv w hw a (h.base ha) b (h.base hb) nz eq.symm with rfl|rfl
  · exact out ha
  · exact out hb

private theorem high {B : Finset V} (h : Systematic B) {v:V} (hv : v∈B) (out : v∉units) :
    4≤weight v := by
  by_contra! small
  obtain ⟨u,hu,nz,lo⟩ := low_neighbor v (by omega) out
  have := far h hv out (h.base hu) nz
  omega

theorem slots_bijective {B : Finset V} (h : Systematic B) :
    Function.Bijective (fun x : ↥(B \ units) => key x.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,?_⟩
  · intro a b eq
    obtain ⟨ha,oa⟩ := mem_sdiff.mp a.property
    obtain ⟨hb,ob⟩ := mem_sdiff.mp b.property
    apply Subtype.ext
    by_contra ne
    rcases coincident_keys a.val b.val (high h ha oa) (high h hb ob) eq ne with ⟨nz,lo⟩|⟨nz,lo⟩
    · have := far h ha oa hb nz
      omega
    · rw [sub_eq_add_neg] at nz lo
      have := far h ha oa (h.neg _ hb) nz
      omega
  · rw [Fintype.card_coe,card_sdiff_of_subset h.base,h.size,units_card]
    decide

theorem normalized_shape {B : Finset V} (h : Systematic B) (one : (1:V)∈B) :
    ∃ e : V ≃+ V, B.image e=vectors representative := by
  have select (i : Fin 5) : ∃ t : Fin 3, column i t∈B ∧ column i t∉units := by
    obtain ⟨v,hv⟩ := (slots_bijective h).2 (i.castSucc,true)
    obtain ⟨mem,out⟩ := mem_sdiff.mp v.property
    have s : slot v.val=i.castSucc := congrArg Prod.fst hv
    have nzp : v.val+1≠0 := by
      intro zero
      have negOne : v.val= -1 := eq_neg_of_add_eq_zero_left zero
      rw [negOne,show slot (-1)=5 by decide] at s
      exact (Fin.ne_of_val_ne (by have := i.isLt; change 5≠i.val; omega)) s
    have nzm : v.val-1≠0 := by
      intro zero
      rw [sub_eq_zero.mp zero,show slot 1=5 by decide] at s
      exact (Fin.ne_of_val_ne (by have := i.isLt; change 5≠i.val; omega)) s
    have minus : 3≤weight (v.val-1) := by
      rw [sub_eq_add_neg] at nzm ⊢
      exact far h mem out (h.neg _ one) nzm
    obtain ⟨t,eq⟩ := pattern_at i v.val (high h mem out) hv (far h mem out one nzp) minus
    exact ⟨t,eq.symm ▸ mem,eq.symm ▸ out⟩
  choose c mem out using select
  have comp : compatible c := by
    intro i j ne
    obtain ⟨p,m⟩ := patterns_separate i j (c i) (c j) ne
    refine ⟨far h (mem i) (out i) (mem j) p,?_⟩
    rw [sub_eq_add_neg] at m ⊢
    exact far h (mem i) (out i) (h.neg _ (mem j)) m
  have inside : vectors c⊆B := by
    intro v hv
    rw [vectors,mem_union] at hv
    rcases hv with ha|ha
    · rcases mem_insert.mp ha with rfl|hb
      · exact one
      · exact (mem_singleton.mp hb) ▸ h.neg _ one
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
      have u : unit i∈B := h.base (mem_biUnion.mpr ⟨i,mem_univ _,mem_insert_self ..⟩)
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl
      · exact u
      · exact h.neg _ u
      · exact mem i
      · exact h.neg _ (mem i)
  have eq := eq_of_subset_of_card_le inside (by rw [h.size,patterns_card])
  exact eq ▸ single_orbit c comp

#print axioms slots_bijective
#print axioms normalized_shape
end Green33GolayAffine
