import Green33LongShiftCyclicBudget

/-! A finite deficit inequality for the ordinary cyclic covering predicate. -/
namespace Green33LongShift
open Finset Green33AsymmetricGap Green33ReflectionRigidity Green33Multiplicity
open Green33SidonProfile Green33BipartiteEnergy Green33TranslateOverlap Green33TailEnergy
open scoped Pointwise

/-- Pair mass V is bounded by u². This turns a product with the largest
difference into a sum of two charges to the same unordered-pair budget. -/
theorem product_cost {D V u : ℝ} (vn : 0≤V) (un : 0≤u) (cap : V≤u^2) :
    2*D*V ≤ u*(D^2+V) := by
  rcases un.eq_or_lt with hu|hu
  · have z : V=0 := by nlinarith
    rw [←hu,z];simp
  apply le_of_mul_le_mul_left (a:=u) _ hu
  nlinarith only [sq_nonneg (u*D-V),mul_nonneg vn (sub_nonneg.mpr cap)]

/-- Every reflection center satisfies a finite loss estimate. The auxiliary
number h counts high off-center fibers of the reflected core. -/
theorem finite_loss {q : ℕ+} (A : Finset (ZMod q)) (full : A+A=univ)
    (c : ZMod q) {L : ℕ} (one : 1≤L) (short : L<q.val) :
    let k := (A.card:ℝ)
    let u := (unpaired A c:ℝ)
    let M := (maxDifference A:ℝ)
    let g := gap A
    ∃ h : ℝ, 0≤h ∧ ((L:ℝ)-2)*h≤g+u+2 ∧
      2*k*u ≤ g+2+(6+2*L)*u^2+2*(L:ℝ)^2*M*u+u*(g+2+2*h+2*M) := by
  let G := ZMod q
  let C := reflectedPart A c
  let U := A\C
  let S := high C c L
  let T := univ.filter fun t:G => L<addOrderOf t
  let m := T.sup (diffReps C)
  have large : T.Nonempty := ⟨1,mem_filter.mpr ⟨mem_univ _,by simpa [G,ZMod.addOrderOf_one] using short⟩⟩
  obtain ⟨t,mem,eq⟩ := exists_mem_eq_sup T large (diffReps C)
  change m=diffReps C t at eq
  have long : L<addOrderOf t := (mem_filter.mp mem).2
  have nz : t≠0 := by rintro rfl;simp at long;omega
  have cs : C⊆A := filter_subset ..
  have m_le : m≤maxDifference A := by
    rw [eq]
    apply LE.le.trans (b:=diffReps A t) (card_le_card (filter_subset_filter _ (product_subset_product cs cs)))
    exact le_sup (mem_erase.mpr ⟨nz,mem_univ _⟩)
  have cap (v:G) (good:L<addOrderOf v) : diffReps C v≤m := le_sup (mem_filter.mpr ⟨mem_univ _,good⟩)
  let Q := ∑ s:G,(reps U s:ℝ)*reps C s
  let V := ∑ s∈S,(reps U s:ℝ)
  let u := (unpaired A c:ℝ)
  let k := (A.card:ℝ)
  let g := gap A
  let M := (maxDifference A:ℝ)
  let h := (S.card:ℝ)
  have vn : 0≤V := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have un : 0≤u := Nat.cast_nonneg _
  have vc : V≤u^2 := by
    have total : (∑ s:G,reps U s)=U.card^2 := by
      simpa [reps,pow_two] using sum_card_fiberwise_eq_card_filter (U ×ˢ U) (univ:Finset G) (fun p:G×G=>p.1+p.2)
    change (∑ s∈S,(reps U s:ℝ))≤(U.card:ℝ)^2
    exact_mod_cast (sum_le_univ_sum_of_nonneg (s:=S) (f:=reps U) (fun s => Nat.zero_le _)).trans total.le
  have a : 2*k*u≤g+5*u^2+2+2*Q := weighted_order A full c
  have b : Q≤(L:ℝ)*u^2+(L:ℝ)^2*M*u+(m:ℝ)*V := by
    have z := split_mass A c L m cap
    change (∑ s:G,reps U s*reps C s)≤L*U.card^2+L^2*maxDifference A*U.card+m*(∑ s∈S,reps U s) at z
    change (∑ s:G,(reps U s:ℝ)*reps C s)≤(L:ℝ)*(U.card:ℝ)^2+(L:ℝ)^2*maxDifference A*U.card+(m:ℝ)*(∑ s∈S,(reps U s:ℝ))
    exact_mod_cast z
  have d := joint_budget A full c t L long
  change (diffReps C t:ℝ)*(diffReps C t-2)+V ≤ g+u+2+2*h at d
  rw [←eq] at d
  have paid := product_cost (D:=(m:ℝ)) vn un vc
  have mreal : (m:ℝ)≤M := by dsimp only [M];exact_mod_cast m_le
  refine ⟨h,Nat.cast_nonneg _,high_cost A full c L,?_⟩
  change 2*k*u ≤ g+2+(6+2*L)*u^2+2*(L:ℝ)^2*M*u+u*(g+2+2*h+2*M)
  nlinarith only [a,b,paid,mul_le_mul_of_nonneg_left d un,mul_le_mul_of_nonneg_left mreal un]

#print axioms product_cost
#print axioms finite_loss
end Green33LongShift
