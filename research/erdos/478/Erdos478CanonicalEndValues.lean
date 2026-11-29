import Erdos478FactorialEndDeterminants
import Erdos478ReflectedParityValues

/-! # Wilson reflection and the exact canonical end-window image -/
namespace Erdos478.EndWindows
open Finset
open scoped Classical
noncomputable section

def index (p : ℕ) (x : Label) : ℕ :=
  if x.1 then (if x.2=0 then p-1 else p-1-depth x) else depth x

def value (p : ℕ) (x : Label) : ZMod p := (index p x).factorial

def indices (p H : ℕ) : Finset ℕ := Icc 1 H ∪ Icc (p-1-H) (p-1)
def endValues (p H : ℕ) := (indices p H).image fun i => i.factorial%p

variable {p H : ℕ} [Fact p.Prime]

theorem num_eq (x : Label) (hx : depth x<p) :
    (num x : ZMod p)=(den x : ZMod p)*value p x := by
  obtain ⟨b,m⟩ := x
  cases b
  · simp [num,den,value,index,size,depth]
  · cases m with
    | zero =>
      simp [num,sign,den,value,index,size,ZMod.wilsons_lemma]
    | succ m =>
      have w := ParityProducts.reflected_factorials (p:=p) (m+1+1) hx
      simp only [num,den,sign,if_true,Nat.succ_ne_zero,if_false,Int.cast_pow,
        Int.cast_neg,Int.cast_one,size,value,index,depth]
      convert w.symm using 1
      rw [show m+1+1+1=(m+1)+2 by omega,pow_add]
      simp [pow_succ]

theorem det_dvd {x y : Label} (hx : depth x<p) (hy : depth y<p) (e : value p x=value p y) :
    p∣(det x y).natAbs := by
  have z : (det x y : ZMod p)=0 := by
    simp only [det,Int.cast_sub,Int.cast_mul,Int.cast_natCast,num_eq x hx,num_eq y hy,e]
    ring
  exact Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)

omit [Fact p.Prime] in
private theorem index_mem {x : Label} (hx : x∈marks H) : index p x∈indices p H := by
  obtain ⟨b,m⟩ := x
  have hm : m+1≤H := mem_marks.mp hx
  cases b
  · exact mem_union_left _ (mem_Icc.mpr ⟨Nat.succ_pos _,hm⟩)
  · apply mem_union_right
    simp only [index,if_true,depth,mem_Icc]
    split <;> constructor <;> omega

theorem represented (hH : 0<H) (hp : H+1<p) {i : ℕ} (hi : i∈indices p H) :
    ∃ x∈marks H, value p x=(i.factorial : ZMod p) := by
  rcases mem_union.mp hi with left|right
  · obtain ⟨lo,hi⟩ := mem_Icc.mp left
    refine ⟨(false,i-1),mem_marks.mpr (by dsimp [depth];omega),?_⟩
    simp only [value,index,Bool.false_eq_true,if_false,depth]
    rw [show i-1+1=i by omega]
  · obtain ⟨lo,up⟩ := mem_Icc.mp right
    let j := p-1-i
    have rel : i=p-1-j := by dsimp [j];omega
    have bound : j≤H := by dsimp [j];omega
    by_cases j0 : j=0
    · refine ⟨(true,0),mem_marks.mpr hH,?_⟩
      rw [rel,j0];simp [value,index]
    by_cases j1 : j=1
    · refine ⟨(false,0),mem_marks.mpr hH,?_⟩
      rw [rel,j1]
      have w := ParityProducts.reflected_factorials (p:=p) 1 (by omega)
      simpa [value,index,depth] using w.symm
    · refine ⟨(true,j-1),mem_marks.mpr (by dsimp [depth];omega),?_⟩
      have nz : j-1≠0 := by omega
      simp only [value,index,if_true,nz,if_false,depth]
      rw [show j-1+1=j by omega,←rel]

theorem endValues_eq (hH : 0<H) (hp : H+1<p) :
    endValues p H=((marks H).image (value p)).image ZMod.val := by
  ext n
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx,e⟩ := represented hH hp hi
    exact mem_image.mpr ⟨value p x,mem_image.mpr ⟨x,hx,rfl⟩,by rw [e,ZMod.val_natCast]⟩
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨index p x,index_mem hx,(ZMod.val_natCast _ _).symm⟩

theorem endValues_card (hH : 0<H) (hp : H+1<p) :
    (endValues p H).card=((marks H).image (value p)).card := by
  rw [endValues_eq hH hp,card_image_of_injective _ (ZMod.val_injective p)]

theorem exact_of_large (hH : 0<H) (hp : H+1<p) (large : H.factorial^2+1<p) :
    (endValues p H).card=2*H := by
  rw [endValues_card hH hp,←marks_card H]
  refine card_image_of_injOn fun x hx y hy e => ?_
  by_contra ne
  have div := det_dvd ((mem_marks.mp hx).trans_lt (show H<p by omega))
    ((mem_marks.mp hy).trans_lt (show H<p by omega)) e
  have low := Nat.le_of_dvd (Int.natAbs_pos.mpr (det_ne ne)) div
  exact (not_le_of_gt large) (low.trans (det_bound x y H hx hy))

#print axioms num_eq
#print axioms det_dvd
#print axioms represented
#print axioms endValues_eq
#print axioms endValues_card
#print axioms exact_of_large
end
end Erdos478.EndWindows
