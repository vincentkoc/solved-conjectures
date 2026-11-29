import Green33CoreSignedError
/-! The radius-two abelian Moore equality gives an exact quadratic
character recurrence. This is the group-ring identity of Leung and Zhou. -/
namespace Green33MooreOrbit
open Finset Green33Multiplicity Green33ReflectionRigidity Green33OddResidual
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The ordinary and diagonal contributions exhaust the Moore count. -/
theorem moore_counts (T : Finset G) (zero : 0∈T) (symm : ∀ a∈T, -a∈T)
    (full : T+T=univ) (n : ℕ) (size : T.card=2*n+1)
    (ord : Fintype.card G=2*n^2+2*n+1) (g : G) :
    reps T g + diagonalReps T g = 2 + if g=0 then 2*n else 0 := by
  classical
  have stable : reflectedPart T 0=T := by
    ext a; simp only [reflectedPart,mem_filter,zero_sub]
    exact and_iff_left_of_imp (symm a)
  have base (x : G) : (2 + if x=0 then 2*n else 0) ≤ reps T x+diagonalReps T x := by
    by_cases hx : x=0
    · subst x
      have diag : 0 < diagonalReps T 0 := card_pos.mpr ⟨0,mem_filter.mpr ⟨zero,zero_add _⟩⟩
      rw [←card_reflectedPart,stable,size,if_pos rfl]; omega
    · simpa only [if_neg hx,add_zero] using (cover_counts_le T full x).2
  have nd : (∑ x:G, diagonalReps T x)=T.card := by
    simpa [diagonalReps] using sum_card_fiberwise_eq_card_filter T (univ:Finset G) (fun a=>a+a)
  have eq : (∑ x:G, (2 + if x=0 then 2*n else 0))=∑ x:G,(reps T x+diagonalReps T x) := by
    simp only [sum_add_distrib,sum_counts,nd,sum_const,card_univ,nsmul_eq_mul,
      sum_ite_eq',mem_univ,if_true,size,ord,Nat.cast_id]; ring
  exact ((sum_eq_sum_iff_of_le (fun x _ => base x)).mp eq g (mem_univ _)).symm

omit [AddCommGroup G] in
private theorem fiber_weight {ι : Type*} (B : Finset ι) (f : ι→G) (w : G→ℂ) :
    (∑ x:G,((B.filter fun a=>f a=x).card:ℂ)*w x)=∑ a∈B,w (f a) := by
  simp only [card_eq_sum_ones,Nat.cast_sum,sum_mul,sum_filter]
  rw [sum_comm]; simp

theorem moore_character (T : Finset G) (zero : 0∈T) (symm : ∀ a∈T, -a∈T)
    (full : T+T=univ) (n : ℕ) (size : T.card=2*n+1)
    (ord : Fintype.card G=2*n^2+2*n+1) (χ : AddChar G ℂ) (nz : χ≠0) :
    (∑ a∈T,χ a)^2 + (∑ a∈T, (χ+χ) a) = 2*n := by
  classical
  have r : (∑ x:G,(reps T x:ℂ)*χ x)=(∑ a∈T,χ a)^2 := by
    unfold reps; rw [fiber_weight]
    simp only [sum_product,χ.map_add_eq_mul,pow_two,sum_mul,mul_sum]
    exact sum_comm
  have d : (∑ x:G,(diagonalReps T x:ℂ)*χ x)=∑ a∈T,(χ+χ) a := by
    unfold diagonalReps; rw [fiber_weight]; simp [χ.map_add_eq_mul,AddChar.add_apply]
  have per (x:G) : (reps T x:ℂ)+(diagonalReps T x:ℂ) = 2 + if x=0 then 2*(n:ℂ) else 0 := by
    have v:=moore_counts T zero symm full n size ord x
    split_ifs at v ⊢ <;> exact_mod_cast v
  rw [←r,←d,←sum_add_distrib]
  simp_rw [←add_mul,per,add_mul]
  rw [sum_add_distrib,←mul_sum,AddChar.sum_eq_zero_iff_ne_zero.mpr nz]
  simp [ite_mul]

#print axioms moore_character
end Green33MooreOrbit
