import Erdos722LocalPlaneCensus

/-! # The smallest two of the three nonzero characters index a plane exactly once -/
namespace Erdos722.PlaneSpectrum
open Finset FourPoint IndexTwoMotions IndexFourMotions

def firstCode (a b : CharCode) := min a (min b (third a b))
def secondCode (a b : CharCode) := max (min a b) (min (max a b) (third a b))
def codeMember (a b z : CharCode) := z=a ∨ z=b ∨ z=third a b
instance (a b z : CharCode) : Decidable (codeMember a b z) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

set_option synthInstance.maxSize 4096 in
private theorem code_ordering : ∀ a b : CharCode,a≠0 → b≠0 → a≠b →
    ordered (firstCode a b) (secondCode a b) ∧
    (codeMember (firstCode a b) (secondCode a b) a ∧ codeMember (firstCode a b) (secondCode a b) b ∧
      codeMember (firstCode a b) (secondCode a b) (third a b)) ∧
    codeMember a b (firstCode a b) ∧ codeMember a b (secondCode a b) ∧ codeMember a b (third (firstCode a b) (secondCode a b)) := by
  set_option maxRecDepth 40000 in
  set_option maxHeartbeats 4000000 in
  decide +kernel

theorem normalize_codes (a b : CharCode) (an : a≠0) (bn : b≠0) (ab : a≠b) :
    ∃ r s,ordered r s ∧ ∀ z,codeMember a b z ↔ codeMember r s z := by
  obtain ⟨ord,⟨a',b',c'⟩,r',s',t'⟩ := code_ordering a b an bn ab
  exact ⟨_,_,ord,fun z => ⟨fun h => by rcases h with rfl|rfl|rfl <;> assumption,
    fun h => by rcases h with rfl|rfl|rfl <;> assumption⟩⟩

theorem code_normalized (a b : CharCode) (an : a≠0) (bn : b≠0) (ab : a≠b) (z : CharCode) :
    codeMember a b z ↔ codeMember (firstCode a b) (secondCode a b) z := by
  obtain ⟨_,⟨a',b',c'⟩,r',s',t'⟩ := code_ordering a b an bn ab
  exact ⟨fun h => by rcases h with rfl|rfl|rfl <;> assumption,
    fun h => by rcases h with rfl|rfl|rfl <;> assumption⟩

theorem canonical_unique {a b r s : CharCode} (h : ordered a b) (k : ordered r s)
    (eq : ∀ z,codeMember a b z ↔ codeMember r s z) : (a,b)=(r,s) := by
  have least {u v t : CharCode} (o : ordered u v) (ht : codeMember u v t) : u≤t := by
    obtain ⟨_,uv,vc⟩ := o
    rcases ht with rfl|rfl|rfl
    · rfl
    · exact uv.le
    · exact (uv.trans vc).le
  have next {u v t : CharCode} (o : ordered u v) (ht : codeMember u v t) (ne : t≠u) : v≤t := by
    rcases ht with e|rfl|rfl
    · exact (ne e).elim
    · rfl
    · exact o.2.2.le
  have first := le_antisymm (least h ((eq r).mpr (Or.inl rfl))) (least k ((eq a).mp (Or.inl rfl)))
  subst r
  have second := le_antisymm (next h ((eq s).mpr (Or.inr (Or.inl rfl))) (ne_of_gt k.2.1))
    (next k ((eq b).mp (Or.inr (Or.inl rfl))) (ne_of_gt h.2.1))
  rw [second]

theorem member_unpacked (a b z : CharCode) : codeMember a b z ↔ unpack z∈duals (unpack a) (unpack b) := by
  have inj : Function.Injective unpack := fun x y eq => (pack_unpack x).symm.trans ((congrArg pack eq).trans (pack_unpack y))
  simp only [codeMember,duals,mem_insert,mem_singleton,←third_word,inj.eq_iff]

#print axioms normalize_codes
#print axioms canonical_unique
end Erdos722.PlaneSpectrum
