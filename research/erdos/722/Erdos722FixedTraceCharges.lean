import Erdos722BlockImagePointCharges

/-! Combine the image pairs within each fixed trace, counting source and target
incidences separately. The labels in a row can repeat the same free subset. -/
namespace Erdos722.SubsystemPacking
open Finset Equiv
noncomputable section
variable {X L : Type*} [Fintype X] [DecidableEq X] [Fintype L]
variable {P Q : L → Type*} [∀ l,Fintype (P l)] [∀ l,Fintype (Q l)]

abbrev PairLabel (P Q : L → Type*) := (l : L) × (P l × Q l)

def pointCount {A : Type*} [Fintype A] (F : A → Finset X) (x : X) : ℕ :=
  (univ.filter (fun i => x∈F i)).card

def rowCharge (w : ℕ) (d : L → ℕ) (l : L) : ℝ := ((w.choose (d l):ℝ))⁻¹

def pairImage (F : ∀ l,P l → Finset X) (G : ∀ l,Q l → Finset X) (d : L → ℕ)
    (hF : ∀ l a,(F l a).card=d l) (hG : ∀ l b,(G l b).card=d l) (i : PairLabel P Q) :
    ImageEvent X := ⟨F i.1 i.2.1,G i.1 i.2.2,(hF ..).trans (hG ..).symm⟩

omit [Fintype X] in
private theorem side {A B : Type*} [Fintype A] [Fintype B] (F : A → Finset X) (x : X) (c : ℝ) :
    (∑ a : A,∑ _b : B,if x∈F a then c else 0)=pointCount F x * Fintype.card B * c := by
  classical
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_ite,mul_zero]
  rw [←sum_filter]
  simp [pointCount,nsmul_eq_mul,mul_assoc]

private theorem source_sum (F : ∀ l,P l → Finset X) (G : ∀ l,Q l → Finset X) (d : L → ℕ)
    (hF : ∀ l a,(F l a).card=d l) (hG : ∀ l b,(G l b).card=d l) (x : X) :
    pointCharge (pairImage F G d hF hG) (fun i => F i.1 i.2.1) x =
      ∑ l,pointCount (F l) x * Fintype.card (Q l) * rowCharge (Fintype.card X) d l := by
  classical
  unfold pointCharge
  rw [sum_filter,Fintype.sum_sigma]
  apply sum_congr rfl
  intro l _
  rw [Fintype.sum_prod_type]
  simpa only [ImageEvent.charge,pairImage,hF,rowCharge] using
    side (B:=Q l) (F l) x (rowCharge (Fintype.card X) d l)

private theorem target_sum (F : ∀ l,P l → Finset X) (G : ∀ l,Q l → Finset X) (d : L → ℕ)
    (hF : ∀ l a,(F l a).card=d l) (hG : ∀ l b,(G l b).card=d l) (x : X) :
    pointCharge (pairImage F G d hF hG) (fun i => G i.1 i.2.2) x =
      ∑ l,Fintype.card (P l) * pointCount (G l) x * rowCharge (Fintype.card X) d l := by
  classical
  unfold pointCharge
  rw [sum_filter,Fintype.sum_sigma]
  apply sum_congr rfl
  intro l _
  rw [Fintype.sum_prod_type_right]
  rw [mul_comm (Fintype.card (P l):ℝ) (pointCount (G l) x:ℝ)]
  simpa only [ImageEvent.charge,pairImage,hF,rowCharge] using
    side (B:=P l) (G l) x (rowCharge (Fintype.card X) d l)

/-- Avoid each source-to-target image within its own row, with the row-specific
block sizes and single-point incidences entering the local lemma budget. -/
theorem exists_avoiding_rows (F : ∀ l,P l → Finset X) (G : ∀ l,Q l → Finset X)
    (d : L → ℕ) (hF : ∀ l a,(F l a).card=d l) (hG : ∀ l b,(G l b).card=d l)
    (k : ℕ) (C : ℝ) (size : ∀ l,d l≤k)
    (small : ∀ l,2*rowCharge (Fintype.card X) d l<1)
    (src : ∀ x,(∑ l,pointCount (F l) x * Fintype.card (Q l) * rowCharge (Fintype.card X) d l)≤C)
    (dst : ∀ x,(∑ l,Fintype.card (P l) * pointCount (G l) x * rowCharge (Fintype.card X) d l)≤C)
    (nn : 0≤C) (budget : 8*k*C≤1) :
    ∃ g : Perm X, ∀ l a b,(F l a).map g.toEmbedding≠G l b := by
  classical
  let E := pairImage F G d hF hG
  obtain ⟨g,avoid⟩ := exists_avoiding_of_point_charges E k C (fun i => (hF ..).trans_le (size i.1))
    (fun i => by simpa only [E,pairImage,ImageEvent.charge,hF,rowCharge] using small i.1)
    (fun x => (source_sum F G d hF hG x).trans_le (src x))
    (fun x => (target_sum F G d hF hG x).trans_le (dst x)) nn budget
  exact ⟨g,fun l a b => avoid ⟨l,a,b⟩⟩

#print axioms exists_avoiding_rows
end
end Erdos722.SubsystemPacking
