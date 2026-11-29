import Green33SupportFloorEquality

/-! Equality forces uniform weights on the prescribed support and one full
reflection row of the corresponding unweighted sum table. -/
namespace Green33SupportProfile
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [AddCommGroup G] [DecidableEq G] in
theorem constant_weights (S : Finset G) (w : G→ℝ) (onS : ∀ x∉S,w x=0) (sp : 0<S.card)
    (tight : (∑ x,w x)^2=(S.card:ℝ)*∑ x,w x^2) :
    ∃ b:ℝ,∀ x∈S,w x=b := by
  let m:ℝ:=S.card
  let W:=∑ x,w x
  have mp : 0 < m := Nat.cast_pos.mpr sp
  have tot : ∑ x∈S,w x=W := sum_subset (subset_univ _) (fun x _ no=>onS x no)
  have q : ∑ x∈S,w x^2=∑ x,w x^2 := sum_subset (subset_univ _) (fun x _ no=>by simp [onS x no])
  have zero : ∑ x∈S,(m*w x-W)^2=0 := by
    have term (x:G) : (m*w x-W)^2=m^2*w x^2-(2*m*W)*w x+W^2 := by ring
    simp only [term,sum_add_distrib,sum_sub_distrib,←mul_sum,tot,q,sum_const,nsmul_eq_mul]
    change m^2*(∑ x,w x^2)-2*m*W*W+m*W^2=0
    change W^2=m*(∑ x,w x^2) at tight
    nlinarith only [congrArg (fun r:ℝ=>m*r) tight]
  refine ⟨W/m,fun x hx=>(eq_div_iff mp.ne').mpr ?_⟩
  have h:=(sum_eq_zero_iff_of_nonneg (fun x _=>sq_nonneg (m*w x-W))).mp zero x hx
  have f : m*w x-W=0 := sq_eq_zero_iff.mp h
  linarith

theorem equality_structure (S : Finset G) (w : G→ℝ) (t : ℝ) (onS : ∀ x∉S,w x=0)
    (sp : 0<S.card) (floor : ∀ z,t≤row w z)
    (tight : (S.card:ℝ)*((Fintype.card G:ℝ)-1)*t=((S.card:ℝ)-1)*(∑ x,w x)^2) :
    ∃ b:ℝ, (∀ x∈S,w x=b) ∧ ∃ c:G,(∀ z,z≠c → row w z=t) ∧ row w c=∑ x,w x^2 := by
  have p : (0:ℝ)<S.card := Nat.cast_pos.mpr sp
  have a:=supported_square S w onS
  have d:=distinct_mass w t floor
  have db:=mul_le_mul_of_nonneg_left d p.le
  have eq : (∑ x,w x)^2=(S.card:ℝ)*∑ x,w x^2 := by linarith only [a,db,tight]
  have deq : ((Fintype.card G:ℝ)-1)*t+(∑ x,w x^2)=(∑ x,w x)^2 := by
    apply mul_left_cancel₀ p.ne'
    linarith only [eq,tight]
  obtain ⟨b,wb⟩:=constant_weights S w onS sp eq
  obtain ⟨c,away⟩:=single_surplus w t floor deq
  refine ⟨b,wb,c,away,?_⟩
  have other : ∑ z∈(univ:Finset G).erase c,row w z=∑ _z∈(univ:Finset G).erase c,t :=
    sum_congr rfl (fun z hz=>away z (mem_erase.mp hz).1)
  have count : (((univ:Finset G).erase c).card:ℝ)=(Fintype.card G:ℝ)-1 := by
    rw [card_erase_of_mem (mem_univ c),card_univ,Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  rw [sum_const,nsmul_eq_mul,count] at other
  have total:=sum_erase_add (univ:Finset G) (row w) (mem_univ c)
  rw [other,row_mass] at total
  linarith

#print axioms constant_weights
#print axioms equality_structure
end Green33SupportProfile
