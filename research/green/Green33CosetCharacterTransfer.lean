import Mathlib

/-! Restricting an indicator to a translate of a subgroup preserves
a uniform bound for its nontrivial character sums. -/
namespace Green33Primitive
open Finset
open scoped Classical
variable {G H:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup H] [Fintype H] [DecidableEq H]

def cosetLayer (f:H→+G) (c:G) (D:Finset G):Finset H:=univ.filter (fun x=>c+f x∈D)

omit [Fintype G] [DecidableEq G] [DecidableEq H] in
private theorem test (f:H→+G) (χ:AddChar H ℂ) (ξ:AddChar G ℂ) :
    (∑ x:H,χ x*ξ (-(f x)))=if ξ.compAddMonoidHom f=χ then (Fintype.card H:ℂ) else 0 := by
  have e:=AddChar.sum_eq_ite (χ-ξ.compAddMonoidHom f)
  simpa only [AddChar.sub_apply,AddChar.compAddMonoidHom_apply,map_neg,sub_eq_zero,eq_comm] using e

private theorem num_extensions (f:H→+G) (inj:Function.Injective f) (χ:AddChar H ℂ) :
    ((univ:Finset (AddChar G ℂ)).filter (fun ξ=>ξ.compAddMonoidHom f=χ)).card*Fintype.card H=Fintype.card G := by
  let F:=(univ:Finset (AddChar G ℂ)).filter (fun ξ=>ξ.compAddMonoidHom f=χ)
  have eq (x:H):-(f x)=0 ↔ x=0:=by rw [neg_eq_zero];exact (map_eq_zero_iff f inj)
  have e: (F.card:ℂ)*Fintype.card H=Fintype.card G:=calc
    _=∑ ξ:AddChar G ℂ,(if ξ.compAddMonoidHom f=χ then (Fintype.card H:ℂ) else 0):=by
      simp [F,sum_ite,nsmul_eq_mul]
    _=∑ ξ:AddChar G ℂ,∑ x:H,χ x*ξ (-(f x)):=by simp only [test]
    _=∑ x:H,χ x*(if x=0 then (Fintype.card G:ℂ) else 0):=by
      rw [sum_comm];simp_rw [←mul_sum,AddChar.sum_apply_eq_ite,eq]
    _=_:=by simp [mul_ite]
  exact_mod_cast e

omit [DecidableEq H] in
private theorem layer_identity (f:H→+G) (c:G) (D:Finset G) (χ:AddChar H ℂ) :
    (Fintype.card G:ℂ)*(∑ x∈cosetLayer f c D,χ x)=
      (Fintype.card H:ℂ)*∑ ξ∈(univ:Finset (AddChar G ℂ)).filter (fun ξ=>ξ.compAddMonoidHom f=χ),
        ξ (-c)*(∑ a∈D,ξ a) := by
  let V (ξ:AddChar G ℂ) (x:H):ℂ:=χ x*∑ a∈D,ξ (a-(c+f x))
  have proj (x:H):∑ ξ:AddChar G ℂ,V ξ x=if c+f x∈D then (Fintype.card G:ℂ)*χ x else 0:=by
    dsimp only [V];rw [←mul_sum,sum_comm]
    simp_rw [AddChar.sum_apply_eq_ite,sub_eq_zero]
    by_cases hit:c+f x∈D <;> simp [hit,mul_comm]
  have dual (ξ:AddChar G ℂ):∑ x:H,V ξ x=
      (if ξ.compAddMonoidHom f=χ then (Fintype.card H:ℂ) else 0)*(ξ (-c)*(∑ a∈D,ξ a)):=by
    rw [←test f χ ξ,sum_mul]
    apply sum_congr rfl;intro x _
    have sep (a:G):ξ (a-(c+f x))=ξ (-(f x))*(ξ (-c)*ξ a):=by
      rw [show a-(c+f x)= -(f x)+(-c+a) from by abel,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
    simp only [V,sep,←mul_sum];ring
  calc
    _=∑ x:H,∑ ξ:AddChar G ℂ,V ξ x:=by simp_rw [proj];rw [mul_sum,cosetLayer,sum_filter]
    _=∑ ξ:AddChar G ℂ,∑ x:H,V ξ x:=sum_comm
    _=_:=by simp_rw [dual];rw [mul_sum,sum_filter];apply sum_congr rfl;intro ξ _;split_ifs <;> simp

theorem coset_character_bound (D:Finset G) (B:ℝ) (f:H→+G) (inj:Function.Injective f) (c:G)
    (bound:∀ ξ:AddChar G ℂ,ξ≠0 → ‖∑ a∈D,ξ a‖≤B) (χ:AddChar H ℂ) (non:χ≠0) :
    ‖∑ x∈cosetLayer f c D,χ x‖≤B := by
  let F:=(univ:Finset (AddChar G ℂ)).filter (fun ξ=>ξ.compAddMonoidHom f=χ)
  have each (ξ:AddChar G ℂ) (h:ξ∈F):‖ξ (-c)*(∑ a∈D,ξ a)‖≤B:=by
    have nz:ξ≠0:=by
      rintro rfl;apply non
      exact (mem_filter.mp h).2.symm
    simpa [norm_mul] using bound ξ nz
  have sums:= (norm_sum_le F (fun ξ=>ξ (-c)*(∑ a∈D,ξ a))).trans (sum_le_sum each)
  rw [sum_const,nsmul_eq_mul] at sums
  have counts:F.card*Fintype.card H=Fintype.card G:=num_extensions f inj χ
  have real_counts:(F.card:ℝ)*Fintype.card H=Fintype.card G:=by exact_mod_cast counts
  have e:=congrArg norm (layer_identity f c D χ)
  simp only [norm_mul,Complex.norm_natCast] at e
  change (Fintype.card G:ℝ)*_=(Fintype.card H:ℝ)*‖∑ ξ∈F,ξ (-c)*∑ a∈D,ξ a‖ at e
  apply le_of_mul_le_mul_left (a:=(Fintype.card G:ℝ)) _ (by positivity)
  rw [e,←real_counts]
  nlinarith only [mul_le_mul_of_nonneg_left sums (show 0≤(Fintype.card H:ℝ) by positivity)]

/-- The trivial mode gives the corresponding estimate for the size
of a single coset layer. -/
theorem coset_size_sharp (D:Finset G) (B:ℝ) (f:H→+G) (inj:Function.Injective f) (c:G)
    (bound:∀ ξ:AddChar G ℂ,ξ≠0 → ‖∑ a∈D,ξ a‖≤B) :
    |(Fintype.card G:ℝ)*(cosetLayer f c D).card-(Fintype.card H:ℝ)*D.card|≤((Fintype.card G:ℝ)-Fintype.card H)*B := by
  let F:=(univ:Finset (AddChar G ℂ)).filter (fun ξ=>ξ.compAddMonoidHom f=0)
  let L:=F.erase 0
  let w (ξ:AddChar G ℂ):ℂ:=ξ (-c)*∑ a∈D,ξ a
  have zero:(0:AddChar G ℂ)∈F:=by simp [F];rfl
  have atzero:w 0=(D.card:ℂ):=by simp [w]
  have split:=sum_erase_add F w zero
  rw [atzero] at split
  have raw:=layer_identity f c D (0:AddChar H ℂ)
  change (Fintype.card G:ℂ)*(∑ x∈cosetLayer f c D,(0:AddChar H ℂ) x)=(Fintype.card H:ℂ)*∑ ξ∈F,w ξ at raw
  rw [←split] at raw
  simp only [AddChar.zero_apply,sum_const,nsmul_eq_mul,mul_one] at raw
  have e:(Fintype.card G:ℂ)*(cosetLayer f c D).card-(Fintype.card H:ℂ)*D.card=(Fintype.card H:ℂ)*∑ ξ∈L,w ξ:=by
    rw [raw];dsimp only [L];ring
  have each (ξ:AddChar G ℂ) (h:ξ∈L):‖w ξ‖≤B:=by simpa [w,norm_mul] using bound ξ (mem_erase.mp h).1
  have small:=(norm_sum_le L w).trans (sum_le_sum each)
  rw [sum_const,nsmul_eq_mul] at small
  have lc:(L.card:ℝ)+1=F.card:=by exact_mod_cast card_erase_add_one zero
  have card:F.card*Fintype.card H=Fintype.card G:=num_extensions f inj 0
  have real_card:(F.card:ℝ)*Fintype.card H=Fintype.card G:=by exact_mod_cast card
  have hr:‖(Fintype.card G:ℂ)*(cosetLayer f c D).card-(Fintype.card H:ℂ)*D.card‖=
      |(Fintype.card G:ℝ)*(cosetLayer f c D).card-(Fintype.card H:ℝ)*D.card|:=by
    rw [←Real.norm_eq_abs,←Complex.norm_real];push_cast;rfl
  rw [←hr,e,norm_mul,Complex.norm_natCast,←real_card]
  have calcL:(Fintype.card H:ℝ)*L.card=((F.card:ℝ)*Fintype.card H-Fintype.card H):=by rw [←lc];ring
  rw [←calcL,mul_assoc]
  exact mul_le_mul_of_nonneg_left small (by positivity)

theorem coset_size_bound (D:Finset G) (B:ℝ) (f:H→+G) (inj:Function.Injective f) (c:G)
    (pos:0≤B) (bound:∀ ξ:AddChar G ℂ,ξ≠0 → ‖∑ a∈D,ξ a‖≤B) :
    |(Fintype.card G:ℝ)*(cosetLayer f c D).card-(Fintype.card H:ℝ)*D.card|≤(Fintype.card G:ℝ)*B := by
  exact (coset_size_sharp D B f inj c bound).trans (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) pos)

#print axioms coset_size_sharp
#print axioms coset_size_bound
#print axioms coset_character_bound
end Green33Primitive
