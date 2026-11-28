import Green33CrossSlideMean

/-! All unordered label pairs enter the finite lower bound at odd quotient order. -/
open Finset Green33LayerSlides
open scoped Pointwise BigOperators
namespace Green33SlideFloor
variable {G:Type*} [Fintype G] [Nonempty G]

private theorem amgm_product (x:G→ℝ) (nn:∀ i,0≤x i) (u:ℝ) (bound:(∑ i,x i)≤Fintype.card G*u) :
    (∏ i,x i)≤u^(Fintype.card G) := by
  let k:ℝ:=Fintype.card G
  have pos:0<k:=by dsimp [k];positivity
  have am:=Real.geom_mean_le_arith_mean (univ:Finset G) (fun _=>(1:ℝ)) x (by intros;norm_num)
    (by simpa [k] using pos) (fun i _=>nn i)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at am
  have mu:(∑ i,x i)/k≤u:=(div_le_iff₀ pos).mpr ((mul_comm u k) ▸ bound)
  have p:0≤∏ i,x i:=prod_nonneg fun i _=>nn i
  have h:=pow_le_pow_left₀ (Real.rpow_nonneg p _) (am.trans mu) (Fintype.card G)
  rw [←Real.rpow_natCast,←Real.rpow_mul p,inv_mul_cancel₀ pos.ne',Real.rpow_one] at h
  exact h

variable {H:Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {m:ℕ+}

private theorem odd_miss_bound (odd:Odd m.val) (π:H→+ZMod m) (T:Finset H) (full:T+T=univ)
    (c:ZMod m) (t:H) (row:π t=c+c) :
    rowMiss π T t≤(1-1/((positiveHalf m).card+1:ℝ))^((positiveHalf m).card+1) := by
  classical
  let J:=Unit ⊕ positiveHalf m
  let D:J→Finset π.ker:=Sum.elim (fun _=>rowSupport π T t c c)
    (fun z:positiveHalf m=>rowSupport π T t (c+z.val) (c-z.val))
  have bound:(univ:Finset π.ker)⊆univ.biUnion D:=by
    intro x _
    have hx:t+(x:H)∈T+T:=by rw [full];exact mem_univ _
    obtain ⟨a,ha,b,hb,ab⟩:=mem_add.mp hx
    let P (i j:ZMod m):=t+(x:H)∈layer π T i+layer π T j
    have sw (i j:ZMod m):P i j↔P j i:=by dsimp only [P];rw [add_comm]
    have labels:π a+π b=c+c:=by
      have h:=congrArg π ab
      simpa only [map_add,AddMonoidHom.mem_ker.mp x.property,add_zero,row] using h
    rcases (row_cases odd c P sw).mp ⟨π a,π b,labels,mem_add.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩,b,mem_filter.mpr ⟨hb,rfl⟩,ab⟩⟩ with h|⟨z,h⟩
    · exact mem_biUnion.mpr ⟨Sum.inl (),mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    · exact mem_biUnion.mpr ⟨Sum.inr z,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  let κ:ℝ:=Fintype.card π.ker
  have kp:0<κ:=by dsimp [κ];positivity
  let L:ℝ:=Fintype.card J
  have lp:0<L:=by dsimp [L];positivity
  have K:(Fintype.card π.ker)≤∑ i,(D i).card:=by
    rw [←card_univ];exact (card_le_card bound).trans card_biUnion_le
  let x (i:J):ℝ:=1-(D i).card/κ
  have nn (i:J):0≤x i:=by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ kp).mpr
    simpa [κ] using (Nat.cast_le (α:=ℝ)).mpr (card_le_univ (D i))
  have budget:(∑ i,x i)≤L*(1-1/L):=by
    have r:κ≤∑ i,((D i).card:ℝ):=by dsimp [κ];exact_mod_cast K
    have b:(1:ℝ)≤(∑ i,((D i).card:ℝ))/κ:=(le_div_iff₀ kp).mpr (by simpa using r)
    simp only [x,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,←sum_div]
    change L-_≤_
    rw [mul_sub,mul_one,mul_one_div_cancel lp.ne']
    linarith
  have law:=amgm_product x nn (1-1/L) budget
  have miss:rowMiss π T t=∏ j,x j:=by
    rw [rowMiss_product odd π T c t row,Fintype.prod_sum_type]
    simp only [x,D,Sum.elim_inl,Sum.elim_inr,Fintype.prod_unique,rowSupport_card π T t c c row]
    congr 1
    apply prod_congr rfl
    intro z _
    rw [rowSupport_card π T t _ _ (row.trans (by abel))]
  rw [miss]
  simpa only [J,L,Fintype.card_sum,Fintype.card_unit,Fintype.card_coe,Nat.cast_add,Nat.cast_one,
    add_comm 1] using law

/-- With 2r+1 quotient classes, every full basis has mean covered fraction
at least 1−(1−1/(r+1))^(r+1), without a critical-size hypothesis. -/
theorem odd_mean_floor (odd:Odd m.val) (π:H→+ZMod m) (onto:Function.Surjective π)
    (T:Finset H) (full:T+T=univ) :
    1-(1-1/((positiveHalf m).card+1:ℝ))^((positiveHalf m).card+1) ≤ meanCoverage π T := by
  let s:=Function.surjInv onto
  have right:=Function.rightInverse_surjInv onto
  rw [meanCoverage_rows odd π T s right]
  apply sub_le_sub_left
  apply (div_le_iff₀ (by exact_mod_cast m.pos : 0<(m:ℝ))).mpr
  have b:=sum_le_sum (s:=(univ:Finset (ZMod m))) fun c _=>odd_miss_bound odd π T full c (s (c+c)) (right _)
  simpa only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_comm] using b
#print axioms odd_mean_floor
end Green33SlideFloor
