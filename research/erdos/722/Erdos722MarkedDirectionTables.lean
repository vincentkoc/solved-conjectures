import Erdos722MarkedSupportCharges
import Erdos722FixedTraceCharges

/-! Within a row of marked pairs, every event has the same orbit size. -/
namespace Erdos722.CriticalOrbitPacking
open Finset Equiv SubsystemPacking
open scoped Classical
noncomputable section
variable {X L : Type*} [Fintype X] [DecidableEq X] [Fintype L]

def through (A : Finset (Mark X)) (x : X) := A.filter (fun p => x∈support p)

def rowWeight (v k t : ℕ) : ℝ := ((orbitSize v k k t : ℝ))⁻¹

omit [Fintype X] in
private theorem side {P Q : Type*} [Fintype P] [Fintype Q] (F : P → Finset X) (x : X) (w : ℝ) :
    (∑ a : P,∑ _b : Q,if x∈F a then w else 0)=pointCount F x * Fintype.card Q * w := by
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_ite,mul_zero]
  rw [←sum_filter]
  simp [pointCount,nsmul_eq_mul,mul_assoc]

omit [Fintype X] in
private theorem count_side (A : Finset (Mark X)) (x : X) :
    pointCount (fun a : A => support a.val) x=(through A x).card := by
  unfold pointCount
  rw [←card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext p
  simp [through,and_comm]

/-- A family of rows with prescribed block and intersection sizes. -/
theorem avoid_marked_tables (A B : L → Finset (Mark X)) (k : ℕ) (t : L → ℕ) (C : ℝ)
    (left : ∀ l,∀ a∈A l,profile a=(k,k,t l)) (right : ∀ l,∀ b∈B l,profile b=(k,k,t l))
    (small : ∀ l,2*rowWeight (Fintype.card X) k (t l)<1)
    (src : ∀ x,(∑ l,(through (A l) x).card*(B l).card*rowWeight (Fintype.card X) k (t l))≤C)
    (dst : ∀ x,(∑ l,(A l).card*(through (B l) x).card*rowWeight (Fintype.card X) k (t l))≤C)
    (nn : 0≤C) (budget : 8*(2*k:ℕ)*C≤1) :
    ∃ g : Perm X,∀ l,∀ a∈A l,∀ b∈B l,mapped g a≠b := by
  classical
  let J := PairLabel (fun l => A l) (fun l => B l)
  let P := fun i : J => i.2.1.val
  let Q := fun i : J => i.2.2.val
  let W := fun l => rowWeight (Fintype.card X) k (t l)
  have lp (i : J) : profile (P i)=(k,k,t i.1) := left i.1 i.2.1.val i.2.1.property
  have rq (i : J) : profile (Q i)=(k,k,t i.1) := right i.1 i.2.2.val i.2.2.property
  have sz (p : Mark X) {u : ℕ} (h : profile p=(k,k,u)) : (support p).card≤2*k := by
    have e : p.1.card=k ∧ p.2.card=k ∧ (p.2∩p.1).card=u := by simpa [profile] using h
    exact (card_union_le ..).trans (by rw [e.1,e.2.1,two_mul])
  have weight (i : J) : cost (P i)=W i.1 := by
    have e : (P i).1.card=k ∧ (P i).2.card=k ∧ ((P i).2∩(P i).1).card=t i.1 := by
      simpa [profile] using lp i
    simp only [cost,W,rowWeight,e.1,e.2.1,e.2.2]
  have ls (x : X) : pointLoad (fun i => cost (P i)) (fun i => support (P i)) x≤C := by
    apply le_trans _ (src x)
    unfold pointLoad
    rw [sum_filter,Fintype.sum_sigma]
    apply sum_le_sum
    intro l _
    rw [Fintype.sum_prod_type,←count_side]
    simp_rw [weight]
    exact le_of_eq (by simpa only [Fintype.card_coe] using (side (Q:=B l) (fun a : A l => support a.val) x (W l)))
  have rs (x : X) : pointLoad (fun i => cost (P i)) (fun i => support (Q i)) x≤C := by
    apply le_trans _ (dst x)
    unfold pointLoad
    rw [sum_filter,Fintype.sum_sigma]
    apply sum_le_sum
    intro l _
    rw [Fintype.sum_prod_type_right,←count_side,mul_comm ((A l).card:ℝ) (pointCount _ _:ℝ)]
    simp_rw [weight]
    exact le_of_eq (by simpa only [Fintype.card_coe] using (side (Q:=A l) (fun b : B l => support b.val) x (W l)))
  obtain ⟨g,good⟩ := avoid_of_point_loads P Q (fun i => (lp i).trans (rq i).symm) (2*k) C
    (fun i => sz _ (lp i)) (fun i => sz _ (rq i)) (fun i => by rw [weight];exact small i.1)
    ls rs nn (by exact_mod_cast budget)
  exact ⟨g,fun l a ha b hb => good ⟨l,⟨a,ha⟩,⟨b,hb⟩⟩⟩

#print axioms through
#print axioms rowWeight
#print axioms avoid_marked_tables
end
end Erdos722.CriticalOrbitPacking
