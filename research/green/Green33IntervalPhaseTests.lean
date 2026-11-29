import Mathlib

/-! The first two Fourier coefficients of a finite phase law. -/
open Finset
namespace Green33IntervalBlocks

private theorem centered_square {α R : Type*} [CommRing R] (A : Finset α) (f : α→R) (m : R)
    (sum : ∑ x∈A,f x=(A.card:R)*m) :
    ∑ x∈A,(f x-m)^2=(∑ x∈A,(f x)^2)-(A.card:R)*m^2 := by
  calc
    _ = ∑ x∈A,((f x)^2-2*m*f x+m^2) := sum_congr rfl fun _ _ => by ring
    _ = _ := by simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,sum];ring

noncomputable def moment {α : Type*} (A : Finset α) (z : α→ℂ) (j : ℕ) : ℂ :=
  (∑ x∈A,z x^j)/(A.card:ℂ)

/-- The double-frequency inequality follows by bounding the complex centered
second moment by the mean squared distance from the first moment. -/
theorem double_frequency {α : Type*} (A : Finset α) (z : α→ℂ) (non : A.Nonempty)
    (unit : ∀ x∈A,‖z x‖=1) : 2*‖moment A z 1‖^2≤1+‖moment A z 2‖ := by
  let m := moment A z 1
  let w := moment A z 2
  have np : (0:ℝ)<A.card := by exact_mod_cast card_pos.mpr non
  have nz : (A.card:ℂ)≠0 := by exact_mod_cast (card_pos.mpr non).ne'
  have ml : ∑ x∈A,z x=(A.card:ℂ)*m := by dsimp [m,moment];simp only [pow_one];field_simp
  have wl : ∑ x∈A,(z x)^2=(A.card:ℂ)*w := by dsimp [w,moment];field_simp
  have re : ∑ x∈A,(z x).re=(A.card:ℝ)*m.re := by simpa [Complex.mul_re] using congrArg Complex.re ml
  have im : ∑ x∈A,(z x).im=(A.card:ℝ)*m.im := by simpa [Complex.mul_im] using congrArg Complex.im ml
  have norm_decomp (v : ℂ) : ‖v‖^2=v.re^2+v.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
  have total : ∑ x∈A,((z x).re^2+(z x).im^2)=(A.card:ℝ) := by
    calc
      _ = ∑ _x∈A,(1:ℝ) := sum_congr rfl fun x hx => by rw [←norm_decomp,unit x hx];norm_num
      _ = _ := by simp
  have spread : ∑ x∈A,‖z x-m‖^2=(A.card:ℝ)*(1-‖m‖^2) := by
    simp only [norm_decomp,Complex.sub_re,Complex.sub_im,sum_add_distrib] at total ⊢
    rw [centered_square _ _ _ re,centered_square _ _ _ im]
    linarith
  have compare := norm_sum_le A (fun x => (z x-m)^2)
  simp only [norm_pow,spread,centered_square _ _ _ ml,wl,←mul_sub, norm_mul,Complex.norm_natCast] at compare
  have diff : ‖w-m^2‖ ≤ 1-‖m‖^2 := le_of_mul_le_mul_left compare np
  have tri : ‖m‖^2 ≤ ‖w‖+‖w-m^2‖ := by
    calc
      _ = ‖m^2‖ := (norm_pow m 2).symm
      _ = ‖w-(w-m^2)‖ := congrArg norm (by ring)
      _ ≤ _ := norm_sub_le w (w-m^2)
  change 2*‖m‖^2≤1+‖w‖
  linarith

/-- The same threshold separates the endpoints of every compatible pair. -/
theorem frequency_cut {a b c d : ℝ} (bp : 0≤b)
    (left : 2*a^2≤1+c) (right : 2*b^2≤1+d)
    (first : 9/16<a*b) (second : c*d<1/64) : (3/4<a ↔ b≤3/4) := by
  constructor
  · intro ha
    by_contra! hb
    have hc : 1/8<c := by nlinarith [pow_lt_pow_left₀ ha (by norm_num) (by decide : 2≠0)]
    have hd : 1/8<d := by nlinarith [pow_lt_pow_left₀ hb (by norm_num) (by decide : 2≠0)]
    nlinarith [mul_lt_mul_of_pos_right hc (lt_trans (by norm_num) hd),hd]
  · intro hb
    by_contra! ha
    nlinarith [mul_le_mul ha hb bp (by norm_num : (0:ℝ)≤3/4)]

end Green33IntervalBlocks

/-! Fourier discrepancy from the number of covered targets and input pairs. -/
open Finset
namespace Green33IntervalBlocks
variable {α G : Type*} [Fintype G] [DecidableEq G]

private def count (P : Finset α) (f : α→G) (y : G) := (P.filter fun x => f x=y).card

private theorem weight {R : Type*} [Semiring R] (P : Finset α) (f : α→G) (u : G→R) :
    ∑ y,(count P f y:R)*u y = ∑ x∈P,u (f x) := by
  classical
  simp only [count,card_eq_sum_ones,Nat.cast_sum,sum_mul,sum_filter]
  rw [sum_comm]
  simp

/-- Testing the push-forward counting measure against any bounded phase
costs one unit per excess input and one per uncovered target. -/
theorem raw_discrepancy (P : Finset α) (f : α→G) (I : Finset G) (u : G→ℂ)
    (unit : ∀ x,‖u x‖≤1) :
    ‖(∑ x∈P,u (f x))-(∑ y∈I,u y)‖ ≤ (P.card:ℝ)+I.card-2*(P.image f∩I).card := by
  classical
  let q (y : G) : ℝ := count P f y
  let v (y : G) : ℝ := if y∈I then 1 else 0
  let e (y : G) : ℝ := if y∈P.image f∩I then 1 else 0
  have point (y : G) : |q y-v y|=q y+v y-2*e y := by
    by_cases i : y∈I
    · by_cases p : y∈P.image f
      · obtain ⟨x,hx,eq⟩ := mem_image.mp p
        have pos : 0<count P f y := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,eq⟩⟩
        have bound : (1:ℝ)≤q y := by
          change (1:ℝ)≤(count P f y:ℝ)
          exact_mod_cast (show 1≤count P f y from pos)
        simp only [v,e,mem_inter,p,i,and_self,if_true]
        rw [abs_of_nonneg (sub_nonneg.mpr bound)]
        ring
      · have none : count P f y=0 := by
          apply card_eq_zero.mpr
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          exact p (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
        simp only [q,v,e,mem_inter,p,i,false_and,if_false,if_true,none,Nat.cast_zero]
        norm_num
    · have : 0≤q y := Nat.cast_nonneg _
      simp [v,e,i,abs_of_nonneg this]
  have sums : ∑ y,q y=(P.card:ℝ) := by simpa [q] using weight P f (fun _ => (1:ℝ))
  have targets : ∑ y,v y=(I.card:ℝ) := by simp [v]
  have one_sum (J : Finset G) : ∑ y,(if y∈J then (1:ℝ) else 0)=(J.card:ℝ) := by simp
  have inter : ∑ y,e y=((P.image f∩I).card:ℝ) := one_sum _
  have write : (∑ x∈P,u (f x))-(∑ y∈I,u y)=∑ y,((q y-v y:ℝ):ℂ)*u y := by
    simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib]
    simp only [q,Complex.ofReal_natCast,weight]
    congr 1
    simp only [v,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,ite_mul,one_mul,zero_mul]
    rw [←sum_filter]
    simp
  rw [write]
  calc
    _ ≤ ∑ y,‖((q y-v y:ℝ):ℂ)*u y‖ := norm_sum_le _ _
    _ ≤ ∑ y,|q y-v y| := sum_le_sum fun y _ => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (unit _)
    _ = _ := by simp only [point,sum_sub_distrib,sum_add_distrib,←mul_sum,sums,targets,inter]

/-- Fourier means differ by less than 1/74 if input count exceeds the
target size by at most one part in 300 and at most one part in 300 is missed. -/
theorem test_close (P : Finset α) (f : α→G) (I : Finset G) (u : G→ℂ)
    (unit : ∀ x,‖u x‖≤1) (ine : I.Nonempty)
    (size : 300*P.card≤301*I.card) (cover : 299*I.card≤300*(P.image f∩I).card) :
    ‖(∑ x∈P,u (f x))/(P.card:ℂ)-(∑ y∈I,u y)/(I.card:ℂ)‖ < 1/74 := by
  let n : ℝ := P.card
  let L : ℝ := I.card
  let c : ℝ := (P.image f∩I).card
  have lp : 0<L := by dsimp [L]; exact_mod_cast card_pos.mpr ine
  have sz : 300*n≤301*L := by dsimp [n,L]; exact_mod_cast size
  have full : 299*L≤300*c := by dsimp [c,L]; exact_mod_cast cover
  have cp : c≤n := by dsimp [c,n]; exact_mod_cast (card_le_card (inter_subset_left : P.image f∩I⊆P.image f)).trans card_image_le
  have np : 0<n := by linarith
  let S : ℂ := ∑ x∈P,u (f x)
  let T : ℂ := ∑ y∈I,u y
  let m := S/(n:ℂ)
  have raw : ‖S-T‖≤n+L-2*c := raw_discrepancy P f I u unit
  have sm : ‖S‖≤n := (norm_sum_le _ _).trans (by simpa [n] using sum_le_sum (s:=P) (fun x _ => unit (f x)))
  have mn : ‖m‖≤1 := by simpa [m,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos np,div_le_one np] using sm
  have four : ‖(L:ℂ)*(m-T/(L:ℂ))‖ ≤ |L-n|+‖S-T‖ := by
    have eq : (L:ℂ)*(m-T/(L:ℂ))=((L-n:ℝ):ℂ)*m+(S-T) := by
      have lz : (L:ℂ)≠0 := by exact_mod_cast lp.ne'
      have nz : (n:ℂ)≠0 := by exact_mod_cast np.ne'
      dsimp only [m];push_cast;field_simp [lz,nz]
      ring
    rw [eq]
    apply (norm_add_le ..).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) mn) le_rfl
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos lp] at four
  have gap : |L-n|≤L/300 := abs_le.mpr ⟨by linarith,by linarith⟩
  change ‖m-T/(L:ℂ)‖<_
  apply lt_of_mul_lt_mul_left (a:=L) _ lp.le
  linarith

end Green33IntervalBlocks

#print axioms Green33IntervalBlocks.moment
#print axioms Green33IntervalBlocks.double_frequency
#print axioms Green33IntervalBlocks.frequency_cut
#print axioms Green33IntervalBlocks.raw_discrepancy
#print axioms Green33IntervalBlocks.test_close
