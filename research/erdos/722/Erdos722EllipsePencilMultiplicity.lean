import Erdos722AlignedClassicalQuartets

/-! Each classical chart is a Steiner system. For every prescribed affine
frame the number of charts containing its four labels is completely
determined by collinearity and the parallelogram condition. -/
namespace Erdos722.EllipsePencil
open Finset InversivePacking OvoidSections
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable section

def Eligible (u v : K) : Prop := u≠0 ∧ v≠0 ∧ u+v≠1 ∧ (u≠1 ∨ v≠1)

theorem exact_quartet_count (F : Frame K) (θ : K →+* K) (sq : ∀ x,θ (θ x)=x^2)
    {u v : K} (n0 : (u,v)≠(0,0)) (n1 : (u,v)≠(1,0)) (n2 : (u,v)≠(0,1)) :
    (univ.filter (Covers F u v)).card=if Eligible u v then Fintype.card K/2 else 0 := by
  classical
  let P := fun w : K×K ↦ form (F.changed w) u v=(F.changed w).1*u+(F.changed w).2*v
  have tests : (univ.filter (Covers F u v))=univ.filter (fun i : Chart K ↦ P (weights i)) := by
    ext i
    simp only [mem_filter,mem_univ,true_and]
    exact covers_iff F θ sq u v i
  rw [tests,parameter_count θ sq P,framed_forms_count]
  split_ifs with elig
  · obtain ⟨a,b,c,d⟩ := elig
    have both := frame_arc_count a b c d
    omega
  · have bad : u=0 ∨ v=0 ∨ u+v=1 ∨ (u=1 ∧ v=1) := by
      by_contra! ok
      have : u≠1 ∨ v≠1 := by tauto
      exact elig ⟨ok.1,ok.2.1,ok.2.2.1,this⟩
    rw [normalized_rejections θ sq n0 n1 n2 bad,card_empty]

omit [CharP K 2] in
theorem except_two {u : K} (hu : u≠0) :
    (univ.filter (Eligible u)).card=Fintype.card K-2 := by
  classical
  let z := if u=1 then 1 else 1-u
  have nz : z≠0 := by
    dsimp [z];split_ifs with e
    · exact one_ne_zero
    · exact sub_ne_zero.mpr (Ne.symm e)
  have eq : univ.filter (Eligible u)=(univ.erase 0).erase z := by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_erase,and_true]
    by_cases e : u=1
    · subst u
      simp [z,Eligible,and_comm]
    · have switch : u+v≠1 ↔ v≠1-u := by constructor <;> contrapose! <;> intro h <;> linear_combination h
      simp [z,e,Eligible,hu,switch,and_comm]
  rw [eq,card_erase_of_mem (mem_erase.mpr ⟨nz,mem_univ _⟩),card_erase_of_mem (mem_univ _),card_univ]
  omega

omit [CharP K 2] in
theorem attainable_fourth_points :
    (univ.filter (fun p : K×K ↦ Eligible p.1 p.2)).card=(Fintype.card K-1)*(Fintype.card K-2) := by
  classical
  let S := univ.filter (fun p : K×K ↦ Eligible p.1 p.2)
  have count := card_eq_sum_card_fiberwise (s:=S) (t:=univ.erase (0:K)) (f:=Prod.fst)
    (fun p hp ↦ mem_erase.mpr ⟨(mem_filter.mp hp).2.1,mem_univ _⟩)
  have fibers (u : K) (hu : u∈univ.erase (0:K)) : (S.filter (fun p ↦ p.1=u)).card=Fintype.card K-2 := by
    let f : K ↪ K×K := ⟨Prod.mk u,fun _ _ e ↦ (Prod.mk.inj e).2⟩
    have eq : (univ.filter (Eligible u)).map f=S.filter (fun p ↦ p.1=u) := by
      ext ⟨a,b⟩
      simp only [S,mem_map,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨v,h,eq⟩
        change (u,v)=(a,b) at eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨h,rfl⟩
      · rintro ⟨h,rfl⟩
        exact ⟨b,h,rfl⟩
    rw [←eq,card_map,except_two (mem_erase.mp hu).1]
  rw [count,Finset.sum_congr rfl fibers]
  simp [card_erase_of_mem (mem_univ _)]

theorem distinct_charts (m : ℕ) (hm : 0 < m) (ord : Fintype.card K=2^(2*m+1))
    {i j : Chart K} {B : Finset (Label K)} (bf : none∉B)
    (hi : B∈design (graph i)) (hj : B∈design (graph j)) : i=j := by
  have h := same_index_of_ordinary m hm ord (i:=Sum.inl i) (j:=Sum.inl j) bf
    (show circle (graph i) B by simpa [design] using hi) (show circle (graph j) B by simpa [design] using hj)
  exact Sum.inl.inj h

local instance : Fintype (GaloisField 2 3) := Fintype.ofFinite _

theorem eight_point_field (F : Frame (GaloisField 2 3)) {u v : GaloisField 2 3}
    (huv : Eligible u v) :
    (univ.filter (Covers F u v)).card=4 ∧
    (univ.filter (fun p : GaloisField 2 3 × GaloisField 2 3 ↦ Eligible p.1 p.2)).card=42 := by
  have q : Fintype.card (GaloisField 2 3)=8 := by rw [←Nat.card_eq_fintype_card];exact GaloisField.card 2 3 (by decide)
  have a := huv.1
  have b := huv.2.1
  have ord : Fintype.card (GaloisField 2 3)=2^(2*1+1) := q
  have res := exact_quartet_count F _ (tits_field_power 1 ord)
    (show (u,v)≠(0,0) from fun e ↦ a (Prod.mk.inj e).1)
    (show (u,v)≠(1,0) from fun e ↦ b (Prod.mk.inj e).2)
    (show (u,v)≠(0,1) from fun e ↦ a (Prod.mk.inj e).1)
  constructor
  · simpa only [if_pos huv,q] using res
  · simpa only [q] using (attainable_fourth_points (K:=GaloisField 2 3))

#print axioms Eligible
#print axioms exact_quartet_count
#print axioms except_two
#print axioms attainable_fourth_points
#print axioms distinct_charts
#print axioms eight_point_field
end
end Erdos722.EllipsePencil
