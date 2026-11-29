import Green33BipartiteLimit

/-! The two typical nonzero difference profiles each occupy half the group. -/
namespace Green33BipartiteEnergy
open Filter Finset Green33Multiplicity Green33TailEnergy
open scoped Pointwise Topology
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] in
private theorem internal_le (I J : Finset G) (dis : Disjoint I J) (t : G) :
    diffReps I t + diffReps J t ≤ diffReps (I∪J) t := by
  let p (a : G×G) := a.1-a.2=t
  have h := (disjoint_product.mpr (Or.inl dis) : Disjoint (I ×ˢ I) (J ×ˢ J))
  have sub : (I ×ˢ I)∪(J ×ˢ J)⊆(I∪J) ×ˢ (I∪J) :=
    union_subset (product_subset_product subset_union_left subset_union_left)
      (product_subset_product subset_union_right subset_union_right)
  change ((I ×ˢ I).filter p).card+((J ×ˢ J).filter p).card≤_
  rw [←card_union_of_disjoint (h.mono (filter_subset ..) (filter_subset ..)),←filter_union]
  exact card_le_card (filter_subset_filter p sub)

/-- Both internal differences occur once and exhaust the two ordered pairs. -/
def shared (I J : Finset G) := ((univ.erase (0:G)).filter fun t =>
  diffReps (I∪J) t=2 ∧ diffReps I t=1 ∧ diffReps J t=1).card

/-- Both ordered pairs cross the partition. -/
def crossing (I J : Finset G) := ((univ.erase (0:G)).filter fun t =>
  diffReps (I∪J) t=2 ∧ diffReps I t=0 ∧ diffReps J t=0).card

theorem partition_count (I J : Finset G) (dis : Disjoint I J) :
    shared I J+crossing I J+exceptional I J+1=Fintype.card G := by
  let S := univ.erase (0:G)
  let a := diffReps (I∪J)
  let x := diffReps I
  let y := diffReps J
  have point (t : G) :
      (if a t=2 ∧ x t=1 ∧ y t=1 then 1 else 0)+
      (if a t=2 ∧ x t=0 ∧ y t=0 then 1 else 0)+
      (if a t≠2 ∨ x t≠y t then 1 else 0)=(1:ℕ) := by
    have bound : x t+y t≤a t := internal_le I J dis t
    split_ifs <;> omega
  have h := sum_congr (s₁:=S) rfl (fun t _ => point t)
  simp only [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  change _+1=_
  exact (congrArg (·+1) h).trans ((card_erase_add_one (mem_univ (0:G))).trans card_univ)

theorem shared_bounds (I J : Finset G) (dis : Disjoint I J) :
    let mass := (I.card:ℝ)^2-I.card
    (shared I J:ℝ)≤mass ∧ mass≤shared I J+3*(variance (I∪J)+discrepancy I J) := by
  let S := univ.erase (0:G)
  let a := diffReps (I∪J)
  let x := diffReps I
  let y := diffReps J
  let mark (t:G) : ℝ := if a t=2 ∧ x t=1 ∧ y t=1 then 1 else 0
  have count : (∑ t∈S,mark t)=(shared I J:ℝ) := by dsimp only [mark]; rw [←sum_filter]; simp [shared,S,a,x,y]
  have first (t : G) : mark t ≤ x t := by
    dsimp only [mark];split_ifs with h
    · rw [h.2.1];norm_num
    · positivity
  have second (t : G) : (x t:ℝ)≤mark t+3*(((a t:ℝ)-2)^2+((x t:ℝ)-(y t:ℝ))^2) := by
    have b : x t+y t≤a t := internal_le I J dis t
    have br : (x t:ℝ)≤a t := by exact_mod_cast (show x t≤a t by omega)
    have mn : 0≤mark t := by dsimp [mark];split_ifs <;> norm_num
    by_cases high : 3≤a t
    · have hi : (3:ℝ)≤a t := by exact_mod_cast high
      nlinarith only [mn,br,hi,sq_nonneg ((a t:ℝ)-3),sq_nonneg ((x t:ℝ)-(y t:ℝ))]
    · have aa : a t≤2 := by omega
      have xx : x t≤2 := by omega
      have yy : y t≤2 := by omega
      dsimp only [mark]
      generalize a t=A at *;generalize x t=X at *;generalize y t=Y at *
      interval_cases A <;> interval_cases X <;> interval_cases Y <;> norm_num at *
  have one := sum_le_sum (s:=S) (fun t _ => first t)
  have two := sum_le_sum (s:=S) (fun t _ => second t)
  rw [count] at one
  simp only [sum_add_distrib,←mul_sum,count] at two
  change (shared I J:ℝ)≤∑ t∈univ.erase (0:G),(diffReps I t:ℝ) at one
  change (∑ t∈univ.erase (0:G),(diffReps I t:ℝ))≤shared I J+3*(variance (I∪J)+discrepancy I J) at two
  rw [off_mass] at one two
  exact ⟨one,two⟩

/-- Each typical profile has density one half along every sequence with the critical profile. -/
theorem half_densities {N : ℕ→ℕ+} (I J : ∀ i,Finset (ZMod (N i))) (dis : ∀ i,Disjoint (I i) (J i))
    (grow : Tendsto (fun i => (N i:ℕ)) atTop atTop) (profile : CriticalProfile I J) :
    Tendsto (fun i => (shared (I i) (J i):ℝ)/(N i:ℝ)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun i => (crossing (I i) (J i):ℝ)/(N i:ℝ)) atTop (𝓝 (1/2)) := by
  let q (i:ℕ) := (N i:ℝ)
  have qp i : 0<q i := by dsimp [q]; exact_mod_cast (N i).pos
  have gt : Tendsto q atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have sq i : (Real.sqrt (q i))^2=q i := Real.sq_sqrt (qp i).le
  have low := profile.left_size.div_atTop (Real.tendsto_sqrt_atTop.comp gt)
  change Tendsto (fun i => ((I i).card:ℝ)/Real.sqrt (q i)/Real.sqrt (q i)) atTop _ at low
  simp only [div_div,←pow_two,sq] at low
  have square := profile.left_size.pow 2
  change Tendsto (fun i => (((I i).card:ℝ)/Real.sqrt (q i))^2) atTop _ at square
  simp only [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),sq] at square
  have mass := square.sub low
  norm_num at mass
  have below := mass.sub (profile.moments.const_mul 3)
  norm_num at below
  have hd : Tendsto (fun i => (shared (I i) (J i):ℝ)/(N i:ℝ)) atTop (𝓝 (1/2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le below mass
    · intro i
      have b := (shared_bounds (I i) (J i) (dis i)).2
      simpa only [sub_div,mul_div_assoc] using
        div_le_div_of_nonneg_right (show ((I i).card:ℝ)^2-(I i).card-3*(_+_)≤shared (I i) (J i) by linarith only [b]) (qp i).le
    · intro i
      simpa only [sub_div] using div_le_div_of_nonneg_right ((shared_bounds (I i) (J i) (dis i)).1) (qp i).le
  have unit := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop gt
  have rest := (((tendsto_const_nhds (x:=(1:ℝ))).sub hd).sub profile.exceptions).sub unit
  norm_num at rest
  refine ⟨hd,rest.congr fun i => ?_⟩
  have h := partition_count (I i) (J i) (dis i)
  rw [ZMod.card] at h
  have hr : (shared (I i) (J i):ℝ)+crossing (I i) (J i)+exceptional (I i) (J i)+1=q i := by dsimp only [q]; exact_mod_cast h
  rw [←one_div]
  change 1-_/q i-_/q i-1/q i=_/q i
  field_simp [(qp i).ne']
  linarith only [hr]

#print axioms partition_count
#print axioms shared_bounds
#print axioms half_densities
end Green33BipartiteEnergy
