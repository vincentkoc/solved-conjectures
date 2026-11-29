import Erdos478ReducedMidpointMagnitudes

/-! # Canonical representatives for the forced midpoint and endpoint repetitions -/
namespace Erdos478.CentralWindows
open Finset
open scoped Classical
noncomputable section

def coreKeep (p : ℕ) : Finset (Fin 7) :=
  if phase p= -1 then {0,1,2,3}
  else if phase p=1 then {0,1,2,3,5,6} else univ

def ideal (p H : ℕ) := if phase p= -1 then 4*H-2 else if phase p=1 then 4*H else 4*H+1

def baseDepth : Branch → ℕ
  | .front | .back => 3
  | .right | .left => 2

def depth : Mark → ℕ := Sum.elim (fun _ => 2) (fun bk => bk.2+baseDepth bk.1)

def largeMarks (H : ℕ) : Finset (Branch×ℕ) :=
  univ.biUnion fun b => (range (H+1-baseDepth b)).image (Prod.mk b)

def marks (p H : ℕ) := (coreKeep p).disjSum (largeMarks H)

theorem large_mem (b : Branch) (k H : ℕ) : (b,k)∈largeMarks H ↔ k+baseDepth b≤H := by
  simp only [largeMarks,mem_biUnion,mem_univ,true_and,mem_image,mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,h,rfl,rfl⟩;omega
  · intro h;exact ⟨b,k,by omega,rfl,rfl⟩

theorem large_count (H : ℕ) (hh : 2≤H) : (largeMarks H).card=4*H-6 := by
  unfold largeMarks
  rw [card_biUnion]
  · simp only [card_image_of_injective _ (Prod.mk_right_injective _),card_range]
    have all : (univ : Finset Branch)={.front,.back,.right,.left} := by ext b;cases b <;> simp
    rw [all]
    simp [baseDepth]
    omega
  · intro b _ c _ ne
    apply disjoint_left.mpr
    rintro _ u v
    obtain ⟨i,_,rfl⟩ := mem_image.mp u
    obtain ⟨j,_,eq⟩ := mem_image.mp v
    exact ne (congrArg Prod.fst eq).symm

theorem marks_count (p H : ℕ) (hh : 2≤H) : (marks p H).card=ideal p H := by
  simp only [marks,card_disjSum,large_count H hh,coreKeep,ideal]
  split_ifs
  · rw [show ({0,1,2,3}:Finset (Fin 7)).card=4 by decide];omega
  · rw [show ({0,1,2,3,5,6}:Finset (Fin 7)).card=6 by decide];omega
  · simp;omega

theorem depth_pos (x : Mark) : 0<depth x := by
  rcases x with i|⟨b,k⟩
  · exact (by decide : 0<2)
  · cases b <;> simp [depth,baseDepth]

theorem depth_le {p H : ℕ} (hh : 2≤H) {x : Mark} (h : x∈marks p H) : depth x≤H := by
  rcases x with i|⟨b,k⟩
  · exact hh
  · exact (large_mem ..).mp (inr_mem_disjSum.mp h)

#print axioms marks_count
#print axioms large_mem
end
end Erdos478.CentralWindows
