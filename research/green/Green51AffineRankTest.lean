import Green51FirstSeparation
import Green51PairedTypes
import Green51LocalFlats

/-! # Three-spaces in binary doubles from zero sums and affine rank -/

open Finset Green50Downsets Green50Sharp Green51TenDimensions Green51PairedTypes
open scoped Classical Pointwise
namespace Green51AffineRankTest
local notation "F" => ZMod 2
variable {G:Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

/-- The augmented columns lie above the affine span of the labels. -/
theorem augmented_bound (A:Finset G) (P:Cube A.card →ₗ[F] F×G)
    (eval:∀z,P z=∑i∈supp z,((1:F),(A.equivFin.symm i).val)) (a:G) (ha:a∈A) :
    Module.finrank F P.range ≤ 1+Module.finrank F (directions A) := by
  let L:=directions A
  let fst:=LinearMap.fst F F L
  let snd:=LinearMap.snd F F L
  let J : F×L →ₗ[F] F×G := fst.prod (L.subtype.comp snd+fst.smulRight a)
  have sub : P.range≤J.range := by
    rintro _ ⟨z,rfl⟩
    rw [eval]
    apply Submodule.sum_mem
    intro i _
    let x: G := (A.equivFin.symm i).val
    have inL : x+a∈L := Submodule.subset_span (add_mem_add (A.equivFin.symm i).property ha)
    refine ⟨((1:F),⟨x+a,inL⟩),?_⟩
    change ((1:F),x+a+((1:F) • a))=(1,x)
    rw [one_smul,add_assoc,ZModModule.add_self,add_zero]
  have bound := (Submodule.finrank_mono sub).trans J.finrank_range_le
  simpa only [Module.finrank_prod,Module.finrank_self,L] using bound

/-- A sixteen-point zero sum of affine rank at most eleven certifies a
three-flat in the double in every finite ambient dimension. -/
theorem of_sixteen (A:Finset G) (size:A.card=16) (sum:(∑a∈A,a)=0)
    (rankBound:Module.finrank F (directions A)≤11) : ∃p,FlatAt A p := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
  by_cases linear : FlatAt A 0
  · exact ⟨0,linear⟩
  have free : ∀ T⊆A, T.card=4 ∨ T.card=6 → (∑ a∈T,a)≠0 :=
    fun T sub sz zero => linear ((flat_zero A).mpr
      ((Green51SparseDimensions.linear_three_iff A (by omega)).mpr ⟨T,sub,sz,zero⟩))
  obtain ⟨P,eval,parity,kernel,_⟩ := Green51SparseDimensions.even_pair_columns A free
  have distance (x:P.ker) (non:x≠0) : 8≤(supp x.val).card := by
    have even := parity x.val x.property
    by_contra! low
    exact non (Subtype.ext (kernel x.val (by omega) x.property))
  have rank : 4≤Module.finrank F P.ker := by
    have eq := P.finrank_range_add_finrank_ker
    have up := augmented_bound A P eval a ha
    rw [show Module.finrank F (Cube A.card)=16 by simp [Cube,size]] at eq
    omega
  have ones : (fun _ => 1)∈P.ker := by
    change P (fun _=>1)=0
    have full : supp (fun _:Fin A.card => (1:F))=univ := by ext i; simp [supp]
    rw [eval,full]
    apply Prod.ext
    · simp only [Prod.fst_sum,Prod.fst_zero,sum_const,card_univ,Fintype.card_fin,size]; decide
    · simp only [Prod.snd_sum,Prod.snd_zero]
      exact (A.equivFin.symm.sum_comp Subtype.val).trans ((sum_attach A id).trans sum)
  obtain ⟨p,count,planes⟩ :=
    Green51Hadamard.partition_of_ones size P.ker rank ones distance
  obtain ⟨W,dim,inside⟩ := Green51FirstSeparation.partition_flat A P eval distance p count planes
  exact ⟨_,W,dim,fun _ ⟨w,hw,eq⟩ => eq ▸ inside w hw⟩

/-- Four- and six-point zero sums, together with the low-rank sixteen-point
zero sums, give a necessary and sufficient test in every finite binary space. -/
theorem affine_iff (A:Finset G) (large:5≤A.card) :
    (∃p,FlatAt A p) ↔
      (∃T⊆A,(T.card=4 ∨ T.card=6) ∧ (∑x∈T,x)=0) ∨
      (∃T⊆A,T.card=16 ∧ (∑x∈T,x)=0 ∧ Module.finrank F (directions T)≤11) := by
  constructor
  · rintro ⟨p,W,dim,inside⟩
    by_cases linear:FlatAt A 0
    · exact Or.inl ((Green51SparseDimensions.linear_three_iff A large).mp ((flat_zero A).mp linear))
    right
    obtain ⟨B,L,a,sub,rep,loc,_,_,_,budget⟩ := Green51LocalFlats.local_labels A W p inside
    have free:¬FlatAt B 0 := by
      rintro ⟨J,d,h⟩
      exact linear ⟨J,d,fun _ hx=>add_subset_add sub sub (h hx)⟩
    obtain ⟨T,inB,sixteen,zero,_⟩ := Green51PairedTypes.sixteen_relation_for free p W dim rep
    refine ⟨T,inB.trans sub,sixteen,zero,(Submodule.finrank_mono ?_).trans (by rw [dim] at budget;exact budget)⟩
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    change x+y∈L
    simpa only [add_add_add_comm x a y a,ZModModule.add_self,add_zero] using
      L.add_mem (loc x (inB hx)) (loc y (inB hy))
  · rintro (rel|⟨T,sub,sz,zero,small⟩)
    · exact ⟨0,(flat_zero A).mpr ((Green51SparseDimensions.linear_three_iff A large).mpr rel)⟩
    obtain ⟨p,W,d,inside⟩ := of_sixteen T sz zero small
    exact ⟨p,W,d,fun _ hx=>add_subset_add sub sub (inside hx)⟩

/-- At every density the three-dimensional guarantee in Green 51 is equivalent
to the zero-sum and affine rank tests on the admissible sets. -/
theorem guaranteed_iff {n : ℕ} {α : ℝ} (one : α ≤ 1) :
    3 ≤ Green51.guaranteedMaxCosetDim n α ↔
      ∀ A : Finset (Cube n), α ≤ (A.dens : ℝ) → 5 ≤ A.card ∧
        ((∃ T ⊆ A, (T.card = 4 ∨ T.card = 6) ∧ (∑ x ∈ T, x) = 0) ∨
        (∃ T ⊆ A, T.card = 16 ∧ (∑ x ∈ T, x) = 0 ∧
          Module.finrank F (directions T) ≤ 11)) := by
  rw [Green51LocalFlats.guaranteed_iff (by decide : 0 < 3) one]
  constructor
  · intro h A ha
    obtain ⟨B, sub, _, W, _, p, _, _, _, dim, hb⟩ := h A ha
    have inside : p +ᵥ (W : Set (Cube n)) ⊆ ↑(A + A) :=
      fun _ hx => add_subset_add sub sub (hb hx)
    have large := Green51AffineMatchings.five_labels A W p inside dim.ge
    exact ⟨large, (affine_iff A large).mp ⟨p, W, dim, inside⟩⟩
  · intro test A ha
    obtain ⟨large, pass⟩ := test A ha
    obtain ⟨p, W, dim, inside⟩ := (affine_iff A large).mpr pass
    obtain ⟨B, L, a, sub, hb, loc, _, _, budget, rank⟩ :=
      Green51LocalFlats.local_labels A W p inside
    exact ⟨B, sub, L, W, a, p, dim ▸ budget, dim ▸ rank, loc, dim, hb⟩

end Green51AffineRankTest
#print axioms Green51AffineRankTest.augmented_bound
#print axioms Green51AffineRankTest.of_sixteen
#print axioms Green51AffineRankTest.affine_iff
#print axioms Green51AffineRankTest.guaranteed_iff
