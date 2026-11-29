import Erdos722MinimumGroupAtEditBudget

/-! # Increasing the edit distance without changing any surviving motion -/
namespace Erdos722.EditSpectrum
open Finset Equiv QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions
  FourSymbolTranslations RigidityDistance
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

private theorem output_inj : Function.Injective (fun x : S => x ^^^ 1) := by
  decide +kernel

def flip (q : Quasigroup) : Quasigroup :=
  ⟨fun x y z => q.val x y z ^^^ 1,fun y z => output_inj.comp (q.prop.1 y z),
    fun x z => output_inj.comp (q.prop.2.1 x z),fun x y => output_inj.comp (q.prop.2.2 x y)⟩

theorem flip_ne (q : Quasigroup) : flip q≠q := by
  intro eq
  have ne : ∀ x : S,x ^^^ 1≠x := by decide +kernel
  exact ne _ (congrArg (fun c : Quasigroup => c.val 0 0 0) eq)

theorem fixed_flip (t : Assignment) (q : Quasigroup) : fixedBy t (flip q) ↔ fixedBy t q := by
  have toggle : ∀ a b u : S, a ^^^ 1=(b ^^^ 1) ^^^ u ↔ a=b ^^^ u := by decide +kernel
  simp only [fibre_fixed_iff,fixed_table_iff,flip,toggle]

def pad (b : AllFillings d) (T : Finset (cubeRule d).blocks) : AllFillings d :=
  fun B => if B∈T then flip (b B) else b B

theorem pad_group (hd : 3≤d) (b : AllFillings d) (T : Finset (cubeRule d).blocks) :
    motionGroup hd (pad b T)=motionGroup hd b := by
  ext t
  simp only [mem_motionGroup,preserves_iff_local]
  apply forall_congr'
  intro B
  by_cases inside : B∈T
  · simpa only [pad,if_pos inside] using fixed_flip (localShift t B) (b B)
  · simp only [pad,if_neg inside]

theorem changed_pad {a b : AllFillings d} {T : Finset (cubeRule d).blocks}
    (off : Disjoint (changed a b) T) : changed a (pad b T)=changed a b∪T := by
  ext B
  by_cases h : B∈T
  · have same : a B=b B := not_not.mp (fun ne => disjoint_left.mp off (mem_changed.mpr ne) h)
    simp [mem_changed,pad,h,same,Ne.symm (flip_ne (b B))]
  · simp [mem_changed,pad,h]

/-- Any attainable motion group on a ball occurs with exactly the desired edit count,
up to the total number of base quadruples. -/
theorem pad_to_distance (hd : 3≤d) (a b : AllFillings d) {k : ℕ}
    (lo : (changed a b).card≤k) (hi : k≤(cubeRule d).blocks.card) :
    ∃ c : AllFillings d,(changed a c).card=k ∧ motionGroup hd c=motionGroup hd b := by
  let U : Finset (cubeRule d).blocks := univ
  have card : U.card=(cubeRule d).blocks.card := by simp [U]
  have room : k-(changed a b).card≤(U \ changed a b).card := by
    rw [card_sdiff_of_subset (subset_univ _),card]
    omega
  obtain ⟨T,sub,ct⟩ := exists_subset_card_eq room
  have off : Disjoint (changed a b) T :=
    disjoint_left.mpr (fun x hx tx => (mem_sdiff.mp (sub tx)).2 hx)
  refine ⟨pad b T,?_,pad_group hd b T⟩
  rw [changed_pad off,card_union_of_disjoint off,ct]
  omega

#print axioms fixed_flip
#print axioms pad_to_distance
end
end Erdos722.EditSpectrum
