import Erdos478CorePhaseRepresentatives

/-! # Representing the three actual intervals by the phase-dependent labels -/
namespace Erdos478.CentralWindows
open Finset
open scoped Classical
noncomputable section

def indices (p H : ℕ) := EndWindows.indices p H ∪ Icc (middle p-H) (middle p+H)
def images (p H : ℕ) := (indices p H).image fun i => i.factorial%p

def tipMark (b : Bool) : ℕ → Mark
  | 0 => .inl (if b then 1 else 0)
  | 1 => .inl (if b then 3 else 2)
  | k+2 => .inr (if b then .back else .front,k)

def wingMark (b : Bool) : ℕ → Mark
  | 0 => .inl 4
  | 1 => .inl (if b then 6 else 5)
  | k+2 => .inr (if b then .left else .right,k)

theorem tip_index (p : ℕ) (b : Bool) (j : ℕ) :
    index p (tipMark b j)=EndWindows.index p (b,j) := by
  cases b <;> rcases j with _|⟨_|j⟩ <;> rfl

theorem wing_index (p : ℕ) (b : Bool) (j : ℕ) :
    index p (wingMark b j)=(if b then middle p-j else middle p+j) := by
  cases b <;> rcases j with _|⟨_|j⟩ <;> simp [wingMark,index,coreIndex,largeIndex]

theorem select_mark {p H : ℕ} [Fact p.Prime] (odd : p%2=1) (hp : 3<p)
    {x : Mark} (fit : depth x≤H) : ∃ y∈marks p H,value p y=value p x := by
  rcases x with i|⟨b,k⟩
  · obtain ⟨j,h,e⟩ := core_represented odd hp i
    exact ⟨.inl j,inl_mem_disjSum.mpr h,e⟩
  · exact ⟨.inr (b,k),inr_mem_disjSum.mpr ((large_mem ..).mpr fit),rfl⟩

theorem index_inside {p H : ℕ} (hh : 2≤H) (odd : p%2=1) (fit : H≤middle p)
    {x : Mark} (hx : x∈marks p H) : index p x∈indices p H := by
  have h := depth_le hh hx
  have dp := double_middle odd
  rcases x with i|⟨b,k⟩
  · fin_cases i <;> simp [indices,EndWindows.indices,index,coreIndex] <;> omega
  · cases b <;> simp only [depth,Sum.elim_inr,baseDepth] at h <;>
      simp [indices,EndWindows.indices,index,largeIndex] <;> omega

theorem cover {p H : ℕ} [Fact p.Prime] (odd : p%2=1) (hh : 2≤H) (fit : H≤middle p)
    {i : ℕ} (hi : i∈indices p H) : ∃ y∈marks p H,value p y=(i.factorial:ZMod p) := by
  have dp := double_middle odd
  have hp : 3<p := by omega
  rcases mem_union.mp hi with endpt|cen
  · obtain ⟨⟨b,j⟩,mem,e⟩ := EndWindows.represented (by omega : 0<H) (by omega : H+1<p) endpt
    have size := EndWindows.mem_marks.mp mem
    change j+1≤H at size
    have cut : depth (tipMark b j)≤H := by
      cases b <;> rcases j with _|⟨_|j⟩ <;> simp [depth,tipMark,baseDepth] <;> omega
    obtain ⟨y,hy,eq⟩ := select_mark (p:=p) odd hp cut
    exact ⟨y,hy,eq.trans ((congrArg (fun u : ℕ => (u.factorial:ZMod p)) (tip_index p b j)).trans e)⟩
  · obtain ⟨lo,up⟩ := mem_Icc.mp cen
    have rep (b : Bool) (j : ℕ) (le : j≤H) (eq : (if b then middle p-j else middle p+j)=i) :
        ∃ y∈marks p H,value p y=(i.factorial:ZMod p) := by
      have cut : depth (wingMark b j)≤H := by
        cases b <;> rcases j with _|⟨_|j⟩ <;> simp [depth,wingMark,baseDepth] <;> omega
      obtain ⟨y,hy,e⟩ := select_mark (p:=p) odd hp cut
      exact ⟨y,hy,e.trans (congrArg (fun u : ℕ => (u.factorial:ZMod p)) ((wing_index p b j).trans eq))⟩
    by_cases le : i≤middle p
    · exact rep true (middle p-i) (by omega) (by simp;omega)
    · exact rep false (i-middle p) (by omega) (by simp;omega)

theorem image_card {p H : ℕ} [Fact p.Prime] (odd : p%2=1) (hh : 2≤H) (fit : H≤middle p) :
    (images p H).card=((marks p H).image (value p)).card := by
  have eq : images p H=((marks p H).image (value p)).image ZMod.val := by
    ext n
    constructor
    · intro h
      obtain ⟨i,mem,rfl⟩ := mem_image.mp h
      obtain ⟨y,hy,e⟩ := cover odd hh fit mem
      exact mem_image.mpr ⟨_,mem_image.mpr ⟨y,hy,rfl⟩,by rw [e,ZMod.val_natCast]⟩
    · intro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨index p y,index_inside hh odd fit hy,(ZMod.val_natCast ..).symm⟩
  rw [eq,card_image_of_injective _ (ZMod.val_injective p)]

#print axioms cover
#print axioms image_card
end
end Erdos478.CentralWindows
