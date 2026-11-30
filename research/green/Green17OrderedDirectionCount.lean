import Green17BooleanGridWeight
import FormalConjectures.GreensOpenProblems.«17»

/-! # Boolean directions and the pinned count of ordered progressions -/

namespace Green17OrderedDirectionCount

open Finset Green17

variable {n : ℕ}

def dir (b : Fin n → Bool) : Fin n → ZMod 3 := fun i => if b i then 1 else 0

def bits (d : Fin n → ZMod 3) : Fin n → Bool := fun i => decide (d i=1)

theorem bits_dir (b : Fin n → Bool) : bits (dir b)=b := by
  funext i
  cases h : b i <;> simp [bits,dir,h]

theorem dir_bits (d : Fin n → ZMod 3) (h : ∀ i, d i=0 ∨ d i=1) : dir (bits d)=d := by
  funext i
  rcases h i with hi|hi <;> simp [bits,dir,hi]

theorem dir_zero_iff (b : Fin n → Bool) : dir b=0 ↔ b=fun _ => false := by
  constructor
  · intro h
    rw [← bits_dir b,h]
    funext i
    simp [bits]
  · rintro rfl
    rfl

def good (A : Finset (Fin n → ZMod 3)) (x : Fin n → ZMod 3) : Finset (Fin n → Bool) :=
  univ.filter fun b => x+dir b ∈ A ∧ x+2 • dir b ∈ A

theorem zero_good {A : Finset (Fin n → ZMod 3)} {x} (hx : x ∈ A) :
    (fun _ => false) ∈ good A x := by
  apply mem_filter.mpr
  rw [(dir_zero_iff _).mpr rfl]
  simp [hx]

/-- Counting every allowed Boolean direction adds precisely the diagonal at each starting point. -/
theorem full_count (A : Finset (Fin n → ZMod 3)) :
    (∑ x ∈ A, (good A x).card) = numRestrictedAPs A + A.card := by
  classical
  let zeros : Fin n → Bool := fun _ => false
  let C := A.sigma fun x => (good A x).erase zeros
  let V := univ.filter fun p : (Fin n → ZMod 3) × (Fin n → ZMod 3) => IsRestrictedAP A p.1 p.2
  have eq : C.card=V.card := by
    apply card_nbij' (fun w : (_x : Fin n → ZMod 3) × (Fin n → Bool) => (w.1,dir w.2))
      (fun p : (Fin n → ZMod 3) × (Fin n → ZMod 3) => Sigma.mk p.1 (bits p.2))
    · rintro ⟨x,b⟩ hw
      obtain ⟨hx,hb⟩ := mem_sigma.mp hw
      obtain ⟨hn,hg⟩ := mem_erase.mp hb
      refine mem_filter.mpr ⟨mem_univ _,mt (dir_zero_iff b).mp hn,?_,hx,(mem_filter.mp hg).2⟩
      intro i
      cases h : b i <;> simp [dir,h]
    · rintro ⟨x,d⟩ hw
      obtain ⟨hn,hb,hx,ha,hc⟩ := (mem_filter.mp hw).2
      refine mem_sigma.mpr ⟨hx,mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
      · intro hz
        exact hn ((dir_bits d hb).symm.trans ((dir_zero_iff _).mpr hz))
      · simpa only [dir_bits d hb] using And.intro ha hc
    · rintro ⟨x,b⟩ _
      simp [bits_dir]
    · rintro ⟨x,d⟩ hw
      simp [dir_bits d (mem_filter.mp hw).2.2.1]
  have vs : numRestrictedAPs A=V.card := by
    unfold numRestrictedAPs
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [vs,←eq,show C.card=∑ x ∈ A, ((good A x).erase zeros).card from card_sigma ..]
  calc
    _ = ∑ x ∈ A, (((good A x).erase zeros).card+1) := by
      apply sum_congr rfl
      intro x hx
      exact (card_erase_add_one (zero_good hx)).symm
    _ = _ := by simp [sum_add_distrib]

end Green17OrderedDirectionCount

#print axioms Green17OrderedDirectionCount.dir
#print axioms Green17OrderedDirectionCount.bits
#print axioms Green17OrderedDirectionCount.bits_dir
#print axioms Green17OrderedDirectionCount.dir_bits
#print axioms Green17OrderedDirectionCount.dir_zero_iff
#print axioms Green17OrderedDirectionCount.good
#print axioms Green17OrderedDirectionCount.zero_good
#print axioms Green17OrderedDirectionCount.full_count
