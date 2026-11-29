import Green33CoverCountingFinite
import Green33DefectContainers
import Green33DefectPrefixCounting
import Green33DefectScales

/-!
# Counting all sets with a bounded sum defect
-/

/-! A single extension at a dyadic prefix size. -/
open Finset Green33CoverCounting Green33TranslateOverlap
open scoped Pointwise
namespace Green33AbsoluteCounting
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem prefix_growth (F : Finset (Finset G)) (k B u s b : ℕ)
    (sizes : ∀ A∈F,A.card=k) (bud : ∀ A∈F,deviationBudget A≤B*(k:ℝ))
    (exc : ∀ A∈F,sumExcess A≤B*k) (Nle : Fintype.card G≤k^2)
    (up : 100000≤u) (bp : 0<B) (large : B*u^15≤s) (sk : s≤k) (sb : s≤b) (top : k≤B*u^16)
    (room : 4*B*k≤(B*u^15)^2)
    (overhead : (k^2)^(u^8)*(u^16)^((67*B)*u^12)≤2^(B*u^15)) :
    (prefixes F (s+b)).card*s^(4*b) ≤ (prefixes F s).card*(8*(67*B)*k^5)^b := by
  let D := 67*B
  let t := u^8
  let d := D*u^12
  let M := D*k^5/s^4
  let N := Fintype.card G
  have up' : 0<u := by omega
  have sp : 0<s := (Nat.mul_pos bp (Nat.pow_pos up')).trans_le large
  have kp : 0<k := sp.trans_le sk
  have sp4 : 0<s^4 := Nat.pow_pos sp
  have dpos : 0<D := by dsimp [D];omega
  have tp : 0<t := Nat.pow_pos up'
  have mp : 0<M := Nat.div_pos (calc
    s^4 ≤ k^4 := Nat.pow_le_pow_left sk _
    _ ≤ k^5 := Nat.pow_le_pow_right kp (by decide)
    _ ≤ D*k^5 := Nat.le_mul_of_pos_left _ dpos) sp4
  have cert (A : Finset G) (mem : A∈F) (S : Finset G) (inc : S⊆A) (ss : S.card=s) :
      ∃ p : Fin t→G,(unseen (S+S) p).card≤M ∧ (((A\S)\unseen (S+S) p).card)≤d := by
    have cut : 4*sumExcess A≤s^2 := calc
      _ ≤ 4*(B*k) := Nat.mul_le_mul_left _ (exc A mem)
      _ = _ := (Nat.mul_assoc ..).symm
      _ ≤ _ := room.trans (Nat.pow_le_pow_left large _)
    obtain ⟨p,small,few⟩ := prefix_container (sizes A mem) ss inc sp Nle B t tp (bud A mem) (exc A mem) cut
      (scale_sample up bp large sk top)
    refine ⟨p,(Nat.le_div_iff_mul_le sp4).mpr small,?_⟩
    have scale : D*t*k^4 ≤ d*s^4 := calc
      _ ≤ D*t*(B*u^16)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left top 4)
      _ = d*(B*u^15)^4 := by dsimp [t,d];ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left large 4)
    exact Nat.le_of_mul_le_mul_right (few.trans scale) sp4
  have bm : B*k≤M := (Nat.le_div_iff_mul_le sp4).mpr (calc
    (B*k)*s^4 ≤ (B*k)*k^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sk _)
    _ = B*k^5 := by ring
    _ ≤ D*k^5 := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))
  have price : N/M≤u^16 := Nat.div_le_of_le_mul (calc
    N ≤ k*k := by simpa [sq] using Nle
    _ ≤ k*(B*u^16) := Nat.mul_le_mul_left k top
    _ = (B*k)*u^16 := by ring
    _ ≤ M*u^16 := Nat.mul_le_mul_right _ bm)
  have count := prefix_block F s b t M d (u^16) mp (Nat.pow_pos up') price (fun S p => unseen (S+S) p) cert
  have extra : N^t*(u^16)^d≤2^b :=
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nle t)).trans overhead).trans
      (Nat.pow_le_pow_right (by decide) (large.trans sb))
  have Mbd : M*s^4 ≤ D*k^5 := Nat.div_mul_le_self ..
  calc
    _ ≤ (prefixes F s).card*(N^t*(4*M)^b*(u^16)^d)*s^(4*b) := Nat.mul_le_mul_right _ count
    _ = (prefixes F s).card*(N^t*(u^16)^d)*(4*(M*s^4))^b := by simp only [mul_pow,pow_mul];ring
    _ ≤ (prefixes F s).card*2^b*(4*(D*k^5))^b :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ extra) (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ Mbd) _)
    _ = _ := by rw [mul_assoc,←mul_pow];congr 2;dsimp [D];ring

#print axioms prefix_growth
end Green33AbsoluteCounting

/-! Factorial cancellation in the count of all orderings. -/
open Finset Filter Green33CoverCounting Green33TranslateOverlap
namespace Green33AbsoluteCounting
universe v

private theorem short_prefix {G : Type*} [Fintype G] [DecidableEq G]
    (F : Finset (Finset G)) {k r u B : ℕ} (up : 0<u) (rk : r≤k) (top : k≤B*u^16)
    (short : r≤2*(B*u^15)+1) (Nle : Fintype.card G≤k^2) (early : (u^16)^(2*B*u^15+1)≤2^k) :
    (prefixes F r).card*r.factorial^4 ≤ 2^k*(81*(8*(67*B)*k^5))^r := by
  have fac := (Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left rk r)
  have base : B*k^5≤81*(8*(67*B)*k^5) := by
    calc
      _ ≤ 43416*(B*k^5) := Nat.le_mul_of_pos_left _ (by decide)
      _ = _ := by ring
  calc
    _ ≤ (k^2)^r*(k^r)^4 := Nat.mul_le_mul ((prefixes_trivial F r).trans (Nat.pow_le_pow_left Nle r)) (Nat.pow_le_pow_left fac 4)
    _ = k^r*(k^5)^r := by simp only [←pow_mul,←pow_add];congr 1;ring
    _ ≤ (B*u^16)^r*(k^5)^r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left top r)
    _ = (u^16)^r*(B*k^5)^r := by simp only [mul_pow];ring
    _ ≤ _ := Nat.mul_le_mul ((Nat.pow_le_pow_right (Nat.pow_pos up) (by simpa [Nat.mul_assoc] using short)).trans early) (Nat.pow_le_pow_left base r)

/-- The relative-scale threshold is independent of the defect coefficient B. -/
theorem absolute_family_large : ∃ U : ℕ, ∀ k B : ℕ, ∀ bp : 0<B, U≤rootScale k B bp →
    ∀ (G : Type v) [AddCommGroup G] [Fintype G] [DecidableEq G] (F : Finset (Finset G)),
      (∀ A∈F,A.card=k) → (∀ A∈F,deviationBudget A≤B*(k:ℝ)) →
      (∀ A∈F,sumExcess A≤B*k) → Fintype.card G≤k^2 →
      (F.card:ℝ) ≤ (1296*(67*(B:ℝ))*(Real.exp 1)^5)^k := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp scale_budgets
  refine ⟨U,?_⟩
  intro k B bp hi G _ _ _ F sizes dev excess order
  let u := rootScale k B bp
  let D := 67*B
  have ⟨up,params⟩ := hU u hi
  have top := scale_upper k B bp
  obtain ⟨room,early,overhead⟩ := params k B bp top (scale_lower k B bp (by omega : 2≤u)).1
  let P (r : ℕ) := (prefixes F r).card
  have step (r : ℕ) (rk : r≤k) (large : 2*(B*u^15)+1<r) :
      P r*(r/2)^(4*(r-r/2)) ≤ P (r/2)*(8*D*k^5)^(r-r/2) := by
    have p := prefix_growth F k B u (r/2) (r-r/2) sizes dev excess order up bp
      (by omega) (by omega) (by omega) top room overhead
    have eq : r/2+(r-r/2)=r := by omega
    calc
      _ = P (r/2+(r-r/2))*(r/2)^(4*(r-r/2)) := congrArg (fun z => P z*(r/2)^(4*(r-r/2))) eq.symm
      _ ≤ _ := p
  have all := weighted_prefix_recursion P k (8*D*k^5) (B*u^15) (2^k)
    (fun _ rk small => short_prefix F (by omega) rk top small order early) step
  have count : F.card*k.factorial^5 ≤ 2^k*((648*D)*k^5)^k := calc
    _ = (F.card*k.factorial)*k.factorial^4 := by ring
    _ ≤ P k*k.factorial^4 := Nat.mul_le_mul_right _ (orderings_le F k sizes)
    _ ≤ _ := by convert all using 1; ring
  have final := count_from_orderings F.card k (648*D) count
  push_cast at final
  dsimp [D] at final
  exact final.trans_eq (by push_cast;congr 1;ring)

#print axioms absolute_family_large
end Green33AbsoluteCounting

/-! Absolute counting with a linear budget of missing sums and excess pairs. -/
open Finset Filter Green33CoverCounting Green33TranslateOverlap
open scoped Pointwise
namespace Green33AbsoluteCounting
universe v
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] in
/-- Labels may repeat within an unordered pair. -/
private theorem pair_capacity (A : Finset G) : (A+A).card≤(A.card+1).choose 2 := by
  let f : Sym2 G→G := Sym2.lift ⟨(·+·),add_comm⟩
  have cover : A+A⊆A.sym2.image f := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    exact mem_image.mpr ⟨Sym2.mk a b,mk_mem_sym2_iff.mpr ⟨ha,hb⟩,rfl⟩
  simpa only [card_sym2] using (card_le_card cover).trans card_image_le

theorem deviation_identity (A : Finset G) :
    deviationBudget A = 2*(sumExcess A:ℝ)+A.card+2*(A+A)ᶜ.card := by
  have split : ((A+A).card:ℝ)+(A+A)ᶜ.card = Fintype.card G := by exact_mod_cast card_add_card_compl (A+A)
  rw [deviationBudget,sumExcess,Nat.cast_sub (pair_capacity A),Nat.cast_choose_two,Nat.cast_add_one]
  linarith

/-- A seed with at most Ck missing sums has quadratic ambient order once k≥2C+1. -/
theorem linear_holes_order_cap (A : Finset G) (C k : ℕ) (sz : A.card=k)
    (h : (A+A)ᶜ.card≤C*k) (large : 2*C+1≤k) : Fintype.card G≤k^2 := by
  have n := card_add_card_compl (A+A)
  have cap := pair_capacity A
  rw [sz] at cap
  have bd : (Fintype.card G:ℝ) ≤ (((k+1).choose 2:ℕ):ℝ)+(C:ℝ)*k := by
    exact_mod_cast (show Fintype.card G≤(k+1).choose 2+C*k by omega)
  rw [Nat.cast_choose_two,Nat.cast_add_one] at bd
  have room : 2*(C:ℝ)+1≤k := by exact_mod_cast large
  exact_mod_cast (show (Fintype.card G:ℝ)≤(k:ℝ)^2 by nlinarith [mul_le_mul_of_nonneg_right room (Nat.cast_nonneg k (α:=ℝ))])

/-- All k-subsets satisfying both linear error budgets, counted as actual sets
in the ambient group, without taking equivalence under translations. -/
def linearDefectSeeds (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (k C : ℕ) :
    Finset (Finset G) := (univ.powersetCard k).filter fun A => (A+A)ᶜ.card≤C*k ∧ sumExcess A≤C*k

private theorem seed_size {C k : ℕ} {A : Finset G} (h : A∈linearDefectSeeds G k C) : A.card=k :=
  (mem_powersetCard.mp (mem_filter.mp h).1).2

private theorem seed_budget {C k : ℕ} {A : Finset G} (h : A∈linearDefectSeeds G k C) :
    deviationBudget A ≤ (4*(C:ℝ)+1)*k := by
  have hp : ((A+A)ᶜ.card:ℝ)≤(C:ℝ)*k := by exact_mod_cast (mem_filter.mp h).2.1
  have ep : (sumExcess A:ℝ)≤(C:ℝ)*k := by exact_mod_cast (mem_filter.mp h).2.2
  rw [deviation_identity,seed_size h]
  linarith

/-- For all sizes and budgets beyond one threshold in the size-to-error ratio,
one explicit exponential base counts every qualifying set. -/
theorem large_ratio_count : ∃ U : ℕ, ∀ k C : ℕ, ∀ hp : 0<4*C+1,
    U≤rootScale k (4*C+1) hp → 2*C+1≤k →
    ∀ (G : Type v) [AddCommGroup G] [Fintype G] [DecidableEq G],
    ((linearDefectSeeds G k C).card:ℝ)≤(1296*(67*(4*(C:ℝ)+1))*(Real.exp 1)^5)^k := by
  obtain ⟨U,count⟩ := absolute_family_large.{v}
  refine ⟨U,?_⟩
  intro k C hp big room G _ _ _
  let F := linearDefectSeeds G k C
  by_cases non : F.Nonempty
  · obtain ⟨A,ha⟩ := non
    have order := linear_holes_order_cap A C k (seed_size ha) (mem_filter.mp ha).2.1 room
    have cb : C≤4*C+1 := by omega
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
      count k (4*C+1) hp big G F (fun _ h => seed_size h)
        (fun _ h => by push_cast;exact seed_budget h)
        (fun _ h => (mem_filter.mp h).2.2.trans (Nat.mul_le_mul_right _ cb)) order
  · change (F.card:ℝ)≤_
    rw [not_nonempty_iff_eq_empty.mp non,card_empty,Nat.cast_zero]
    positivity

/-- In a fixed linear error window the scale threshold is automatic for
sufficiently large k, uniformly over all finite abelian groups. -/
theorem linear_defect_count (C : ℕ) : ∀ᶠ k : ℕ in atTop,
    ∀ (G : Type v) [AddCommGroup G] [Fintype G] [DecidableEq G],
    ((linearDefectSeeds G k C).card:ℝ)≤(1296*(67*(4*(C:ℝ)+1))*(Real.exp 1)^5)^k := by
  obtain ⟨U,count⟩ := large_ratio_count.{v}
  have hp : 0<4*C+1 := by omega
  filter_upwards [(scale_eventually _ hp).eventually (eventually_ge_atTop U),
    eventually_ge_atTop (2*C+1)] with k big room
  exact count k C hp big room

#print axioms linear_holes_order_cap
#print axioms deviation_identity
#print axioms large_ratio_count
#print axioms linear_defect_count
end Green33AbsoluteCounting

/-! A single counting constant for all finite groups, cardinalities and error budgets. -/
open Finset Green33CoverCounting Green33TranslateOverlap
open scoped Pointwise
namespace Green33AbsoluteCounting
universe v

private theorem choose_linear (N k q : ℕ) (order : N≤q*k) :
    (N.choose k:ℝ)≤((q:ℝ)*Real.exp 1)^k := by
  have fp : (0:ℝ)<k.factorial := by exact_mod_cast k.factorial_pos
  have h := Real.pow_div_factorial_le_exp (k:ℝ) (Nat.cast_nonneg _) k
  rw [←show Real.exp 1^k=Real.exp k by rw [←Real.exp_nat_mul,mul_one]] at h
  calc
    _ ≤ (N:ℝ)^k/k.factorial := Nat.choose_le_pow_div k N
    _ ≤ ((q:ℝ)*k)^k/k.factorial := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast order) k) fp.le
    _ = (q:ℝ)^k*((k:ℝ)^k/k.factorial) := by rw [mul_pow];ring
    _ ≤ (q:ℝ)^k*(Real.exp 1)^k := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := (mul_pow ..).symm

private theorem trivial_count (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k C : ℕ) : ((linearDefectSeeds G k C).card:ℝ)≤(((k+C:ℕ):ℝ)*Real.exp 1)^k := by
  let F := linearDefectSeeds G k C
  by_cases hn : F.Nonempty
  · obtain ⟨A,ha⟩ := hn
    have m := mem_filter.mp ha
    have size := (mem_powersetCard.mp m.1).2
    have hole := m.2.1
    have full := card_compl_add_card (A+A)
    have cap : (A+A).card≤k*k := by simpa only [size] using (Finset.card_add_le (s:=A) (t:=A))
    have order : Fintype.card G≤(k+C)*k := by rw [add_mul];omega
    have ct : F.card≤(Fintype.card G).choose k := by
      have sub : F ⊆ (univ : Finset G).powersetCard k := fun _ m => (mem_filter.mp m).1
      simpa only [card_powersetCard,card_univ] using card_le_card sub
    exact (show (F.card:ℝ)≤(Fintype.card G).choose k by exact_mod_cast ct).trans (choose_linear _ k _ order)
  · change (F.card:ℝ)≤_
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    positivity

/-- An absolute constant bounds the number of qualifying subsets by
(K(C+1))^k simultaneously at every cardinality k and every error budget Ck. -/
theorem uniform_defect_count : ∃ K : ℝ, 0<K ∧ ∀ k C : ℕ,
    ∀ (G : Type v) [AddCommGroup G] [Fintype G] [DecidableEq G],
    ((linearDefectSeeds G k C).card:ℝ)≤(K*((C:ℝ)+1))^k := by
  obtain ⟨U,high⟩ := large_ratio_count.{v}
  let M := max (1296*67*(Real.exp 1)^5) ((((U^16+2:ℕ):ℝ))*Real.exp 1)
  have Mpos : 0<M := (by positivity : 0<1296*67*(Real.exp 1)^5).trans_le (le_max_left ..)
  refine ⟨4*M,by positivity,?_⟩
  intro k C G _ _ _
  let B := 4*C+1
  have bp : 0<B := by dsimp [B];omega
  let u := rootScale k B bp
  have cb : C≤B := by dsimp [B];omega
  have finish : M*(B:ℝ)≤(4*M)*((C:ℝ)+1) := by
    dsimp [B];push_cast;nlinarith
  by_cases conditions : U≤u ∧ 2*C+1≤k
  · apply (high k C bp conditions.1 conditions.2 G).trans
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ = (1296*67*(Real.exp 1)^5)*(B:ℝ) := by dsimp [B];push_cast;ring
      _ ≤ M*B := mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _)
      _ ≤ _ := finish
  · have short : k≤B*(U^16+1) := by
      by_cases h : U≤u
      · have bad : ¬2*C+1≤k := fun hk => conditions ⟨h,hk⟩
        exact (show k≤B by dsimp [B];omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      · exact (scale_upper k B bp).trans (Nat.mul_le_mul_left B ((Nat.pow_le_pow_left (by omega : u≤U) 16).trans (Nat.le_succ _)))
    have total : k+C≤B*(U^16+2) := by
      calc
        _ ≤ B*(U^16+1)+B := Nat.add_le_add short cb
        _ = _ := by ring
    apply (trivial_count G k C).trans
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ ((B*(U^16+2):ℕ):ℝ)*Real.exp 1 := mul_le_mul_of_nonneg_right (by exact_mod_cast total) (Real.exp_pos _).le
      _ = ((((U^16+2:ℕ):ℝ))*Real.exp 1)*(B:ℝ) := by push_cast;ring
      _ ≤ M*B := mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)
      _ ≤ _ := finish

/-- A finite count using only the actual hole allowance and the ambient order.
The unordered surplus bound is truncated at zero and includes diagonal pairs. -/
theorem uniform_hole_count : ∃ K : ℝ, 0<K ∧ ∀ k h : ℕ,
    ∀ (G : Type v) [AddCommGroup G] [Fintype G] [DecidableEq G], 0<k →
    let D := max h (surplus (Fintype.card G) k h)
    ((eligible G k h).card:ℝ)≤(K*((D:ℝ)/k+2))^k := by
  obtain ⟨K,kp,count⟩ := uniform_defect_count.{v}
  refine ⟨K,kp,?_⟩
  intro k h G _ _ _ pos D
  let C := D/k+1
  have dc : D≤C*k := ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (D/k))).le
  have sub : eligible G k h ⊆ linearDefectSeeds G k C := by
    intro A ha
    have m := mem_filter.mp ha
    have sz := (mem_powersetCard.mp m.1).2
    refine mem_filter.mpr ⟨m.1,m.2.trans ((le_max_left ..).trans dc),?_⟩
    have e : sumExcess A≤surplus (Fintype.card G) k h := by
      have cov := card_compl_add_card (A+A)
      have holes := m.2
      rw [sumExcess,sz,surplus]
      omega
    exact e.trans ((le_max_right ..).trans dc)
  have cast : ((D/k:ℕ):ℝ)≤(D:ℝ)/k := (le_div_iff₀ (by exact_mod_cast pos)).mpr (by exact_mod_cast Nat.div_mul_le_self D k)
  have inc := (show ((eligible G k h).card:ℝ)≤(linearDefectSeeds G k C).card by exact_mod_cast card_le_card sub).trans (count k C G)
  apply inc.trans
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_mul_of_nonneg_left _ kp.le
  dsimp [C];push_cast;linarith

#print axioms uniform_defect_count
#print axioms uniform_hole_count
end Green33AbsoluteCounting
