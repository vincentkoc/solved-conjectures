import Green51SlopeProfiles

/-! # Peak counts, tails and dispersion for an ordinary quotient fibre -/

open Finset Module
open scoped Classical Pointwise
namespace Green51SlopeFibres
local notation "F" => ZMod 2

def tall {V : Type*} [Fintype V] (v : V → ℕ) (h : ℕ) := univ.filter (fun w => 1+h≤v w)
def dispersion {V : Type*} [Fintype V] (v : V → ℕ) := ∑ w,(v w-1)^2

/-- The additional zero in an ordinary sumset contributes exactly one to
the squared excess over the mean baseline of one point in each fibre. -/
theorem lift_statistics {m : ℕ} (bits : 3 ≤ m) (p : Profile m) (value : Cube (2*m-2) → ℕ)
    (connect : ∀ w, 2*value w=mass p.label w + if w=0 then 2 else 0) :
    (∀ w, 1≤value w ∧ value w≤1+2^((m-1)/2)) ∧
    (∃ w,value w=1+2^((m-1)/2)) ∧
    (∀ h, 0<h → (tall value h).card*h^2≤(2^m)^2) ∧
    4*dispersion value=excessEnergy p.label+4 := by
  have zero : value 0=2 := by have e := connect 0; simp [p.origin] at e;omega
  have off (w : Cube (2*m-2)) (nw : w≠0) : 2*value w=mass p.label w := by simpa [nw] using connect w
  have power : (2:ℕ)^((m+1)/2)=2^((m-1)/2)*2 := by
    rw [show (m+1)/2=(m-1)/2+1 by omega,pow_succ]
  have range (w : Cube (2*m-2)) : 1≤value w ∧ value w≤1+2^((m-1)/2) := by
    by_cases z : w=0
    · rw [z,zero]
      have pos : 0<2^((m-1)/2) := by positivity
      omega
    · have b := p.cover w
      have c := p.peak w
      rw [power] at c
      have d := off w z
      omega
  refine ⟨range,?_,?_,?_⟩
  · obtain ⟨w,height⟩ := p.attain (by omega)
    have nw : w≠0 := by
      rintro rfl
      rw [p.origin] at height
      have pos : 0<(2:ℕ)^((m+1)/2) := by positivity
      omega
    exact ⟨w,by have t := off w nw;rw [power] at height;omega⟩
  · intro h pos
    by_cases small : h≤2^m
    · have sub : tall value h ⊆ insert 0 (tail p.label (2*h)) := by
        intro w hw
        by_cases z : w=0
        · exact z ▸ mem_insert_self _ _
        apply mem_insert_of_mem
        have v : 1+h≤value w := (mem_filter.mp hw).2
        have o := off w z
        exact mem_filter.mpr ⟨mem_univ _,by omega⟩
      have card := (card_le_card sub).trans (card_insert_le ..)
      have a := Nat.mul_le_mul_right (h^2) card
      have b := p.budget (2*h) (by omega) (by omega)
      nlinarith only [a,b]
    · have modBound : 2^((m-1)/2)≤2^m := Nat.pow_le_pow_right (by decide) (by omega)
      have empty : tall value h=∅ := eq_empty_iff_forall_notMem.mpr (fun w hw => by
        have e : 1+h≤value w := (mem_filter.mp hw).2
        have r := (range w).2
        omega)
      simp [empty]
  · have point (w : Cube (2*m-2)) : 4*(value w-1)^2 =
        (mass p.label w-2)^2+if w=0 then 4 else 0 := by
      by_cases z : w=0
      · simp [z,zero,p.origin]
      · rw [if_neg z,add_zero]
        have h := off w z
        have lo := (range w).1
        have sub : 2*(value w-1)=mass p.label w-2 := by omega
        rw [←sub]
        ring
    rw [dispersion,mul_sum]
    simp_rw [point]
    simp [excessEnergy,sum_add_distrib]

/-- At the largest fibre size, the last lift supplies exactly k−2^⌊m/2⌋
targets. The extra point at zero has smaller multiplicity for m≥3. -/
theorem count_peaks {m : ℕ} (bits : 3 ≤ m) (p : Profile m) (v : Cube (2*m-2) → ℕ)
    (connect : ∀ w, 2*v w=mass p.label w + if w=0 then 2 else 0) :
    (tall v (2^((m-1)/2))).card=2^m-2^(m/2) := by
  have h : 2≤(2:ℕ)^((m-1)/2) := Nat.pow_le_pow_right (n:=2) (by decide) (show 1≤(m-1)/2 by omega)
  have power : (2:ℕ)^((m+1)/2)=2^((m-1)/2)*2 := by rw [show (m+1)/2=(m-1)/2+1 by omega,pow_succ]
  have eq : tall v (2^((m-1)/2))=tail p.label (2^((m+1)/2)) := by
    ext w
    simp only [tall,tail,mem_filter,mem_univ,true_and,power]
    have val := connect w
    by_cases z : w=0
    · subst w
      simp [p.origin] at val ⊢
      omega
    · rw [if_neg z,add_zero] at val
      omega
  rw [eq,p.peakCount bits]

end Green51SlopeFibres
#print axioms Green51SlopeFibres.lift_statistics
#print axioms Green51SlopeFibres.count_peaks
