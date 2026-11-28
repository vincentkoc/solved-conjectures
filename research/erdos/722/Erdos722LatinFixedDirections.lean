import Erdos722FourSymbolTranslations

/-! # Relabelling Latin graphs transports the complete set of translation symmetries -/
namespace Erdos722.FourSymbolTranslations
open Equiv LatinFillings PathTransport
open scoped Classical
noncomputable section

abbrev Word := S → S

def ShiftFixed (u : Word) (q : Quasigroup) : Prop :=
  ∀ x : Word, graph q x → graph q (fun j => x j ^^^ u j)

theorem fixed_table_iff (u : Word) (q : Quasigroup) : ShiftFixed u q ↔
    ∀ a b c : S, q.val (a ^^^ u 0) (b ^^^ u 1) (c ^^^ u 2)=q.val a b c ^^^ u 3 := by
  constructor
  · intro fixed a b c
    exact fixed ![a,b,c,q.val a b c] rfl
  · intro table x hx
    change q.val (x 0 ^^^ u 0) (x 1 ^^^ u 1) (x 2 ^^^ u 2)=x 3 ^^^ u 3
    rw [table,hx]

theorem fibre_fixed_iff (t : Assignment) (q : Quasigroup) :
    fixedBy t q ↔ ShiftFixed (fun j => symbolDirection (t j)) q := by
  constructor
  · intro h x hx
    let y (j : S) := symbols.symm (x j)
    have hy : accepts q y := by simpa only [accepts,y,Equiv.apply_symm_apply] using hx
    have h' := h y hy
    simpa only [accepts,Pi.add_apply,symbols_add,y,Equiv.apply_symm_apply] using h'
  · intro h y hy
    have h' := h (fun j => symbols (y j)) hy
    simpa only [accepts,Pi.add_apply,symbols_add] using h'

def wordDirections (f : S → Perm S) : Word ≃ Word :=
  Equiv.piCongrRight (fun j => directions (f j))

private theorem word_apply (f : S → Perm S) (u : Word) (j : S) :
    wordDirections f u j = f j (u j) ^^^ f j 0 := rfl

theorem relabel_fixed_iff (f : S → Perm S) (u : Word) (q : Quasigroup) :
    ShiftFixed (wordDirections f u) (relabel q f) ↔ ShiftFixed u q := by
  constructor
  · intro h x hx
    have hh := h (fun j => f j (x j)) ((graph_relabel q f x).mpr hx)
    apply (graph_relabel q f (fun j => x j ^^^ u j)).mp
    simpa only [word_apply,perm_xor] using hh
  · intro h y hy
    let x (j : S) := (f j).symm (y j)
    have back (j : S) : f j (x j)=y j := (f j).apply_symm_apply _
    have hx : graph q x := (graph_relabel q f x).mp (by simpa only [back] using hy)
    have translated := (graph_relabel q f (fun j => x j ^^^ u j)).mpr (h x hx)
    simpa only [word_apply,perm_xor,back] using translated

def relabelEquiv (f : S → Perm S) : Perm Quasigroup where
  toFun q := relabel q f
  invFun q := relabel q (fun j => (f j).symm)
  left_inv q := by apply Subtype.ext; funext a b c; simp [relabel]
  right_inv q := by apply Subtype.ext; funext a b c; simp [relabel]

theorem fixed_count_congr (f : S → Perm S) (u : Word) :
    Nat.card {q // ShiftFixed (wordDirections f u) q}=Nat.card {q // ShiftFixed u q} := by
  symm
  apply Nat.card_congr
  exact (relabelEquiv f).subtypeEquiv (fun q => (relabel_fixed_iff f u q).symm)

theorem same_support_count {u v : Word} (support : ∀ j, u j=0 ↔ v j=0) :
    Nat.card {q // ShiftFixed u q}=Nat.card {q // ShiftFixed v q} := by
  have exist (j : S) : ∃ f : Perm S, directions f (u j)=v j := by
    by_cases h : u j=0
    · exact ⟨Equiv.refl _,by rw [h,(support j).mp h,directions_zero]⟩
    · exact transitive_nonzero h (fun e => h ((support j).mpr e))
  choose f hf using exist
  have eq : wordDirections f u=v := funext hf
  rw [←eq,fixed_count_congr]

#print axioms Word
#print axioms ShiftFixed
#print axioms fixed_table_iff
#print axioms fibre_fixed_iff
#print axioms wordDirections
#print axioms relabel_fixed_iff
#print axioms relabelEquiv
#print axioms fixed_count_congr
#print axioms same_support_count
end
end Erdos722.FourSymbolTranslations
