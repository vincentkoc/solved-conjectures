import Green33CoreSignedError

/-! Test the diagonal-corrected representation error against bounded
integer traces and lift zero-mean weights from a finite quotient. -/
namespace Green33TwelveGap
open Finset Green33ReflectionRigidity Green33Multiplicity Green33CoreSpectrum
open scoped Pointwise
variable {G K:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup K] [Fintype K]

omit [DecidableEq G] in
theorem quotient_weight_zero (π:G→+K) (onto:Function.Surjective π) (w:K→ℤ)
    (zero:∑ t:K,w t=0) : ∑ s:G,w (π s)=0 := by
  classical
  have shift (z:K):(∑ s:G,w (π s+z))=∑ s:G,w (π s) := by
    obtain ⟨a,rfl⟩:=onto z
    simpa only [←map_add] using
      Fintype.sum_equiv (Equiv.addRight a) (fun s:G=>w (π (s+a))) (fun s:G=>w (π s)) (fun _=>rfl)
  have row (s:G):(∑ z:K,w (π s+z))=0 := by
    rw [←zero]
    exact Fintype.sum_equiv (Equiv.addLeft (π s)) _ _ (fun _=>rfl)
  have both:(∑ z:K,∑ s:G,w (π s+z))=0 := by rw [sum_comm];simp only [row,sum_const_zero]
  simp only [shift,sum_const,card_univ,nsmul_eq_mul] at both
  exact (mul_eq_zero.mp both).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

omit [Fintype G] in
theorem reflected_sum_eq (A:Finset G) (c:G) (stable:reflectedPart A c=A) (f:G→ℤ):
    ∑ a∈A,f (c-a)=∑ a∈A,f a := by
  have mem (a:G) (h:a∈A):c-a∈A := (mem_filter.mp (show a∈reflectedPart A c by rwa [stable])).2
  exact sum_bij' (fun a _=>c-a) (fun a _=>c-a) mem mem (fun _ _=>by simp)
    (fun _ _=>by simp) (fun _ _=>rfl)

omit [AddCommGroup G] in
private theorem weight {α:Type*} (A:Finset α) (f:α→G) (w:G→ℤ) :
    (∑ s:G,((A.filter fun a=>f a=s).card:ℤ)*w s)=∑ a∈A,w (f a) := by
  simp only [card_eq_sum_ones,Nat.cast_sum,sum_mul,sum_filter]
  rw [sum_comm];simp

/-- A zero-mean integral weight of magnitude at most M sees at most M
times the total variation of the signed error. -/
theorem trace_bound (A:Finset G) (c:G) (w:G→ℤ) (M:ℝ) (zero:∑ s:G,w s=0)
    (cap:∀ s,|(w s:ℝ)|≤M) :
    |(((∑ t∈A ×ˢ A,w (t.1+t.2))+(∑ a∈A,w (a+a))-(A.card:ℤ)*w c:ℤ):ℝ)|≤
      M*∑ s:G,|signedError A c s| := by
  classical
  let E (s:G):ℤ:=(reps A s:ℤ)+diagonalReps A s-2-(if s=c then (A.card:ℤ) else 0)
  have test:(∑ s:G,E s*w s)=(∑ t∈A ×ˢ A,w (t.1+t.2))+(∑ a∈A,w (a+a))-(A.card:ℤ)*w c := by
    simp only [E,sub_mul,add_mul,sum_add_distrib,sum_sub_distrib,reps,diagonalReps,weight,←mul_sum,zero,mul_zero,sub_zero]
    simp
  have castE (s:G):(E s:ℝ)=signedError A c s := by by_cases eq:s=c <;> simp [E,signedError,eq]
  rw [←test,Int.cast_sum,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro s _
  rw [Int.cast_mul,abs_mul,castE,mul_comm M]
  exact mul_le_mul_of_nonneg_left (cap s) (abs_nonneg _)

omit [Fintype G] in
theorem trace_square (A:Finset G) (c:G) (stable:reflectedPart A c=A) (u v:G→ℤ)
    (prod:∀ a b,u a*u b=v (a+b)+v (a+(c-b))) :
    (∑ a∈A,u a)^2=2*∑ t∈A ×ˢ A,v (t.1+t.2) := by
  have re (a:G):∑ b∈A,v (a+(c-b))=∑ b∈A,v (a+b) :=
    reflected_sum_eq A c stable (fun b=>v (a+b))
  calc
    _ = ∑ a∈A,∑ b∈A,u a*u b := by simp [sq,mul_sum,sum_mul,mul_comm]
    _ = _ := by simp only [prod,sum_add_distrib,re,sum_product];ring

#print axioms quotient_weight_zero
#print axioms reflected_sum_eq
#print axioms trace_bound
#print axioms trace_square
end Green33TwelveGap
