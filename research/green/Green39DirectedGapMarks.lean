import Green39AnchoredGapCounts

/-! # A cyclic progression covers precisely when no occupied point begins a long empty run -/

open Finset
open scoped Classical Pointwise

namespace Green39DirectedGapMarks

noncomputable def progression {p : ℕ} (d : ZMod p) (m : ℕ) : Finset (ZMod p) :=
  (range m).image fun i : ℕ => d*(i:ZMod p)

noncomputable def window {p : ℕ} (a d : ZMod p) (m : ℕ) : Finset (ZMod p) :=
  (range m).image fun j : ℕ => a+d*((j+1:ℕ):ZMod p)

def mark {p : ℕ} (A : Finset (ZMod p)) (a d : ZMod p) (m : ℕ) : Prop :=
  a∈A ∧ Disjoint A (window a d m)

theorem nested {p : ℕ} {a b d : ZMod p} {m : ℕ} (ne : a≠b)
    (meet : ((window a d m) ∩ (window b d m)).Nonempty) :
    b∈window a d m ∨ a∈window b d m := by
  obtain ⟨x,hx⟩ := meet
  obtain ⟨i,hi,ix⟩ := mem_image.mp (mem_inter.mp hx).1
  obtain ⟨j,hj,jx⟩ := mem_image.mp (mem_inter.mp hx).2
  have eq := ix.trans jx.symm
  have im := mem_range.mp hi
  have jm := mem_range.mp hj
  obtain lt|eql|gt := lt_trichotomy i j
  · right
    apply mem_image.mpr
    refine ⟨j-i-1,mem_range.mpr (by omega),?_⟩
    rw [show j-i-1+1=j-i by omega,Nat.cast_sub lt.le]
    push_cast at eq
    linear_combination -eq
  · subst j
    exact (ne (add_right_cancel eq)).elim
  · left
    apply mem_image.mpr
    refine ⟨i-j-1,mem_range.mpr (by omega),?_⟩
    rw [show i-j-1+1=i-j by omega,Nat.cast_sub gt.le]
    push_cast at eq
    linear_combination eq

theorem fails_iff {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (present : A.Nonempty)
    {d : ZMod p} (nz : d≠0) (m : ℕ) :
    A+progression d m≠univ ↔ ∃ a,mark A a d m := by
  classical
  constructor
  · intro bad
    obtain ⟨x,out⟩ : ∃ x,x∉A+progression d m := by
      by_contra! every
      exact bad (eq_univ_of_forall every)
    let P (i : ℕ) := x-d*(i:ZMod p)∈A
    have ex : ∃ i,P i := by
      obtain ⟨a,ha⟩ := present
      refine ⟨((x-a)/d).val,?_⟩
      dsimp [P]
      rw [ZMod.natCast_zmod_val,mul_div_cancel₀ _ nz,sub_sub_cancel]
      exact ha
    let n := Nat.find ex
    have hn : P n := Nat.find_spec ex
    have mn : m≤n := by
      by_contra! h
      exact out (mem_add.mpr ⟨_,hn,_,mem_image.mpr ⟨n,mem_range.mpr h,rfl⟩,sub_add_cancel ..⟩)
    refine ⟨_,hn,disjoint_left.mpr ?_⟩
    intro y hy inwin
    obtain ⟨j,hj,yj⟩ := mem_image.mp inwin
    have le : j+1≤n := by have := mem_range.mp hj;omega
    have smaller : P (n-(j+1)) := by
      dsimp [P]
      rw [Nat.cast_sub le]
      have eq : x-d*((n:ZMod p)-((j+1:ℕ):ZMod p))=y := by rw [←yj];ring
      rwa [eq]
    have small := Nat.find_min' ex smaller
    change n≤n-(j+1) at small
    omega
  · rintro ⟨a,inside,absent⟩ cover
    have covered : a+d*(m:ZMod p)∈A+progression d m := cover ▸ mem_univ _
    obtain ⟨y,hy,v,hv,eq⟩ := mem_add.mp covered
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    have lt := mem_range.mp hj
    apply disjoint_left.mp absent hy
    apply mem_image.mpr
    refine ⟨m-j-1,mem_range.mpr (by omega),?_⟩
    rw [show m-j-1+1=m-j by omega,Nat.cast_sub lt.le]
    linear_combination -eq

#print axioms nested
#print axioms fails_iff

end Green39DirectedGapMarks
