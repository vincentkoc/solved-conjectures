import GilbreathFiniteKernel
import FormalConjecturesForMathlib.Computability.AutomaticSequence

/-! Identification with the catalog's automaticity predicate and synchronized dyadic blocks. -/
open AutomaticSequence
namespace Gilbreath.ColumnResidues

private theorem section_mem {S : Set Stream} (closed : ∀ y ∈ S,
    sectionBit 0 y ∈ S ∧ sectionBit 1 y ∈ S) (e r : ℕ) (hr : r < 2^e) (y : Stream) (hy : y ∈ S) :
    (fun n => y (2^e*n+r)) ∈ S := by
  induction e generalizing y r with
  | zero =>
    have : r=0 := by simpa using hr
    simpa [this] using hy
  | succ e ih =>
    have bound : r/2 < 2^e := by rw [pow_succ] at hr; omega
    have bit : sectionBit (r%2) y ∈ S := by
      rcases (by omega : r%2=0 ∨ r%2=1) with h|h
      · simpa [h] using (closed y hy).1
      · simpa [h] using (closed y hy).2
    have eq : (fun n => y (2^(e+1)*n+r))=
        fun n => sectionBit (r%2) y (2^e*n+r/2) := by
      funext n
      unfold sectionBit
      congr 1
      rw [pow_succ]
      have div := Nat.mod_add_div r 2
      nlinarith only [div]
    exact eq ▸ ih _ bound _ bit

private theorem closed_kernel (x : Stream) (i : ℕ) (hi : i < 2) (y : Stream)
    (h : y ∈ kKernel 2 x) : sectionBit i y ∈ kKernel 2 x := by
  obtain ⟨e,r,hr,rfl⟩ := h
  refine ⟨e+1,2^e*i+r,?_,?_⟩
  · have hle : i ≤ 1 := by omega
    have z := Nat.mul_le_mul_left (2^e) hle
    rw [pow_succ]
    omega
  · funext n
    unfold sectionBit
    simp only [pow_succ]
    congr 1
    ring

theorem finiteKernel_iff (x : Stream) : FiniteKernel x ↔ IsAutomatic 2 x := by
  constructor
  · rintro ⟨S,hS,hx,hc⟩
    apply hS.subset
    rintro _ ⟨e,r,hr,rfl⟩
    exact section_mem hc e r hr x hx
  · intro h
    exact ⟨kKernel 2 x,h,self_mem_kKernel 2 x,fun y hy =>
      ⟨closed_kernel x 0 (by decide) y hy,closed_kernel x 1 (by decide) y hy⟩⟩

theorem column_automatic_iff (j : ℕ) :
    IsAutomatic 2 (fun k => ((d k (j+1)/2 : ℕ) : ZMod 2)) ↔
      IsAutomatic 2 (fun i => primeBits (i+j)) := by
  simpa only [← finiteKernel_iff] using interior_finite_iff j

/-- Every aligned block of any dyadic length recurs at an aligned prefix index bounded
independently of the length. -/
theorem bounded_prefixes (x : Stream) (auto : IsAutomatic 2 x) :
    ∃ B : ℕ, ∀ n, ∃ m ≤ B, ∀ e r : ℕ, r < 2^e → x (2^e*n+r)=x (2^e*m+r) := by
  classical
  let S := kKernel 2 x
  have : Finite S := auto.to_subtype
  let := Fintype.ofFinite S
  let profile (n : ℕ) (y : S) := y.val n
  let rep (v : S → ZMod 2) := if h : ∃ n, profile n=v then Nat.find h else 0
  refine ⟨Finset.univ.sup rep,fun n => ?_⟩
  have h : ∃ m, profile m=profile n := ⟨n,rfl⟩
  have eq : profile (rep (profile n))=profile n := by
    dsimp only [rep]
    rw [dif_pos h]
    exact Nat.find_spec h
  refine ⟨rep (profile n),Finset.le_sup (f := rep) (Finset.mem_univ _),?_⟩
  intro e r hr
  exact (congrFun eq ⟨fun n => x (2^e*n+r),e,r,hr,rfl⟩).symm

#print axioms Gilbreath.ColumnResidues.column_automatic_iff
#print axioms Gilbreath.ColumnResidues.bounded_prefixes
end Gilbreath.ColumnResidues
