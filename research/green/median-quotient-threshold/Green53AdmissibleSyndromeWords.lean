import Green53UniformFiniteSamples

/-! # Completing two entries to a prescribed syndrome sum -/

open scoped Pointwise

open Finset
namespace Green53MedianQuotientThreshold
open scoped Classical
variable {W : Type*} [Fintype W] [AddCommGroup W]

def word_ok {n : ℕ} (a : W) (w : Fin n→W) : Prop :=
  (∑ j,w j)=0 ∧ ∀ j,w j≠a

def closed_extension {m : ℕ} (w : Fin m→W) (z : W) : Fin (m+2)→W :=
  Fin.cons z (Fin.cons (-(z+∑ j,w j)) w)

theorem closed_extension_mem {m : ℕ} (a : W) (w : Fin m→W) (hw : ∀ j,w j≠a)
    (z : W) (hz : z≠a) (other : z≠ -a-∑ j,w j) : word_ok a (closed_extension w z) := by
  constructor
  · simp [closed_extension,Fin.sum_univ_succ]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hz
    refine Fin.cases ?_ (fun k => hw k) j
    change -(z+∑ j,w j)≠a
    intro e
    apply other
    calc
      z = -(-(z+∑ j,w j))-(∑ j,w j) := by abel
      _ = _ := by rw [e]

theorem closed_extension_injective {m : ℕ} {w u : Fin m→W} {z v : W}
    (eqn : closed_extension w z=closed_extension u v) : w=u ∧ z=v :=
  ⟨funext fun i => congrFun eqn i.succ.succ,congrFun eqn 0⟩

theorem closed_word_lower (m : ℕ) (a : W) :
    (Fintype.card W-1)^m*(Fintype.card W-2)≤(univ.filter (word_ok (n:=m+2) a)).card := by
  classical
  let A := (univ : Finset W).erase a
  let B (u : Fin m→A) := A.erase (-a-∑ i,(u i).val)
  have na : A.card=Fintype.card W-1 := by simp [A]
  have nb (u : Fin m→A) : Fintype.card W-2≤(B u).card := by
    by_cases h : -a-∑ i,(u i).val∈A
    · simp [B,card_erase_of_mem h,na,Nat.sub_sub]
    · simp [B,erase_eq_of_notMem h,na]; omega
  let f (v : Σ u : Fin m→A,B u) : univ.filter (word_ok (n:=m+2) a) :=
    ⟨closed_extension (fun i => (v.1 i).val) v.2.val,mem_filter.mpr ⟨mem_univ _,
      closed_extension_mem a _ (fun j => (mem_erase.mp (v.1 j).property).1) _
      (mem_erase.mp (mem_erase.mp v.2.property).2).1 (mem_erase.mp v.2.property).1⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨u,z⟩ ⟨w,v⟩ eqn
    obtain ⟨uw,zv⟩ := closed_extension_injective (congrArg Subtype.val eqn)
    have same : u=w := funext fun i => Subtype.ext (congrFun uw i)
    subst w
    have sz : z=v := Subtype.ext zv
    subst v
    rfl
  have counts : (Fintype.card W-1)^m*(Fintype.card W-2)≤Fintype.card (Σ u : Fin m→A,B u) := by
    rw [Fintype.card_sigma]
    have h := sum_le_sum (s:=(univ : Finset (Fin m→A))) (fun u _ => nb u)
    simpa [Fintype.card_pi,na] using h
  exact counts.trans (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj)

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.word_ok
#print axioms Green53MedianQuotientThreshold.closed_extension
#print axioms Green53MedianQuotientThreshold.closed_extension_mem
#print axioms Green53MedianQuotientThreshold.closed_extension_injective
#print axioms Green53MedianQuotientThreshold.closed_word_lower
