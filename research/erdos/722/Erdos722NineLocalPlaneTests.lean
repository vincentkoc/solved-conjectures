import Erdos722LocalPlaneCoordinates

/-! # Nine possible local tests for a four-point quotient of a Latin cube -/
namespace Erdos722.PlaneSpectrum
open FourPoint IndexTwoMotions

def mode : Fin 9 → (Fibre × Fibre) ⊕ Fibre :=
  ![.inl ((1,0),(0,1)),.inl ((1,0),(1,1)),.inl ((0,1),(1,0)),.inl ((0,1),(1,1)),
    .inl ((1,1),(1,0)),.inl ((1,1),(0,1)),.inr (1,0),.inr (0,1),.inr (1,1)]

def fitsMode (r s : Fibre) (k : Fin 9) : Prop :=
  match mode k with
  | .inl (u,v) => ∀ w : Fibre,columns u v (dot r w,dot s w)=w → w=0
  | .inr w => (dot r w,dot s w)=(0:Fibre)

instance (r s : Fibre) (k : Fin 9) : Decidable (fitsMode r s k) := by
  unfold fitsMode
  split <;> infer_instance

set_option synthInstance.maxSize 4096 in
theorem modes_iff (a b : CharCode) : LocalCut (matrix a b) ↔ ∃ k : Fin 9,∀ j : Fin 3,fitsMode (unpack a j) (unpack b j) k := by
  rw [cut_codes]
  constructor
  · rintro (⟨u,v,un,vn,ne,ax⟩|⟨w,wn,eq⟩)
    · obtain ⟨k,hk⟩ := (by decide +kernel : ∀ u v : Fibre,u≠0 → v≠0 → u≠v → ∃ k : Fin 9,mode k=Sum.inl (u,v)) u v un vn ne
      exact ⟨k,fun j => by simpa only [fitsMode,hk,coefficient] using ax j⟩
    · obtain ⟨k,hk⟩ := (by decide +kernel : ∀ w : Fibre,w≠0 → ∃ k : Fin 9,mode k=Sum.inr w) w wn
      exact ⟨k,fun j => by simpa only [fitsMode,hk,coefficient] using eq j⟩
  · rintro ⟨k,hk⟩
    cases h : mode k with
    | inl uv =>
      obtain ⟨u,v⟩ := uv
      obtain ⟨un,vn,ne⟩ := (by decide +kernel : ∀ k u v,mode k=Sum.inl (u,v) → u≠0 ∧ v≠0 ∧ u≠v) k u v h
      exact Or.inl ⟨u,v,un,vn,ne,fun j => by simpa only [fitsMode,h,coefficient] using hk j⟩
    | inr w =>
      have wn := (by decide +kernel : ∀ k w,mode k=Sum.inr w → w≠0) k w h
      exact Or.inr ⟨w,wn,fun j => by simpa only [fitsMode,h,coefficient] using hk j⟩

/-- Nine-bit masks, indexed by the two coordinate characters on this axis. -/
def axisBits (n : ℕ) : ℕ := #[511,140,67,304,161,146,34,17,84,24,104,36,266,6,9,261][n]?.getD 0

theorem bits_correct : ∀ r s : Fibre,∀ k : Fin 9,
    (axisBits (digit r+4*digit s)).testBit k.val=true ↔ fitsMode r s k := by decide +kernel

def axisNumber (a b j : ℕ) := (a >>> (2*j))%4+4*((b >>> (2*j))%4)
def allowed (a b : ℕ) : ℕ :=
  axisBits (axisNumber a b 0) &&& axisBits (axisNumber a b 1) &&& axisBits (axisNumber a b 2)

theorem axis_number : ∀ a b : CharCode,∀ j : Fin 3,axisNumber a.val b.val j.val=digit (unpack a j)+4*digit (unpack b j) := by
  have each : ∀ a : CharCode,∀ j : Fin 3,(a.val >>> (2*j.val))%4=digit (unpack a j) := by decide +kernel
  intro a b j
  exact congrArg₂ (fun x y => x+4*y) (each a j) (each b j)

theorem allowed_bit (a b : CharCode) (k : Fin 9) :
    (allowed a.val b.val).testBit k.val=true ↔ ∀ j : Fin 3,fitsMode (unpack a j) (unpack b j) k := by
  have single (j : Fin 3) : (axisBits (axisNumber a.val b.val j.val)).testBit k.val=true ↔ fitsMode (unpack a j) (unpack b j) k := by
    rw [axis_number a b j];exact bits_correct ..
  simp only [allowed,Nat.testBit_and,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨x,y⟩,z⟩ j
    fin_cases j
    · exact (single 0).mp x
    · exact (single 1).mp y
    · exact (single 2).mp z
  · exact fun h => ⟨⟨(single 0).mpr (h 0),(single 1).mpr (h 1)⟩,(single 2).mpr (h 2)⟩

#print axioms modes_iff
#print axioms allowed_bit
end Erdos722.PlaneSpectrum
