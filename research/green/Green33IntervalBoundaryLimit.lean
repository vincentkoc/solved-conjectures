import Green33IntervalBoundaryPalette
import Green33StrictReduction
import FormalConjectures.GreensOpenProblems.«33»

/-! A long qualifying rectangle uses almost all labels at critical size. -/
open Finset Filter
open scoped Pointwise Topology
namespace Green33IntervalBoundary
open Green33IntervalBlocks
variable {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]

/-- This predicate allows every cyclic interval length up to the group order. -/
def anyDirect (A B : Finset (ZMod N)) (h s : ℕ) : Prop :=
  Set.InjOn (fun p : ZMod N×ZMod N => p.1+p.2) ((A ×ˢ B : Finset (ZMod N×ZMod N)):Set (ZMod N×ZMod N)) ∧
  ∃ z L, L≤N ∧ (cell z 1 L \ rect A B).card≤h ∧
    (outsidePairs A B (cell z 1 L)).card ≤ s ∧
    (outsidePairs A B (cell z 1 L)).card < ((rect A B∩cell z 1 L).card).choose 2

omit [NeZero N] in
theorem no_diagonal (A : Finset (ZMod N)) (h s : ℕ) : ¬anyDirect A A h s := by
  rintro ⟨inj,z,L,_,_,_,capacity⟩
  have one : A.card≤1 := card_le_one.mpr fun a ha b hb => by
    have e := @inj (a,b) (mem_product.mpr ⟨ha,hb⟩) (b,a) (mem_product.mpr ⟨hb,ha⟩) (add_comm a b)
    exact congrArg Prod.fst e
  have bound := (card_le_card (inter_subset_left : rect A A∩cell z 1 L⊆rect A A)).trans
    (card_image_le.trans (card_product A A).le)
  have oo := Nat.mul_le_mul one one
  rw [Nat.choose_eq_zero_of_lt (by omega)] at capacity
  omega

section Parts
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- All other edges of a partition either use a leftover label or coincide
with the distinguished edge up to exchange of the two summands. -/
theorem two_parts_bound (A : Finset G) (label : G→ι) (R : ι→ι→Prop)
    (distinct : ∀ i j,R i j → i≠j) (i j : ι) (ne : i≠j) :
    let p := (arm A label i).card
    let q := (arm A label j).card
    let u := A.card-(p+q)
    p+q≤A.card ∧ (outputs A label R).card≤p*q+u*A.card := by
  classical
  let X := arm A label i
  let Y := arm A label j
  let D := A \ (X∪Y)
  have subX : X⊆A := filter_subset ..
  have subY : Y⊆A := filter_subset ..
  have disj : Disjoint X Y := disjoint_left.mpr fun _ hx hy => ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have sub : X∪Y⊆A := union_subset subX subY
  have sz := card_le_card sub
  rw [card_union_of_disjoint disj] at sz
  have dc : D.card=A.card-(X.card+Y.card) := by dsimp only [D]; rw [card_sdiff_of_subset sub,card_union_of_disjoint disj]
  have contain : outputs A label R⊆rect X Y ∪ rect D A := by
    intro x hit
    obtain ⟨r,t,edge,hit⟩ := (mem_outputs A label R x).mp hit
    obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp hit
    obtain ⟨aa,ar⟩ := mem_filter.mp (mem_product.mp hab).1
    obtain ⟨ba,bt⟩ := mem_filter.mp (mem_product.mp hab).2
    have diff : label a≠label b := by simpa only [ar,bt] using distinct r t edge
    have swap : b+a=x := (add_comm ..).trans eq
    by_cases ha : a∈X∪Y
    · by_cases hb : b∈X∪Y
      · apply mem_union_left
        rcases mem_union.mp ha with ax|ay <;> rcases mem_union.mp hb with bx|by_
        · exact (diff ((mem_filter.mp ax).2.trans (mem_filter.mp bx).2.symm)).elim
        · exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ax,by_⟩,eq⟩
        · exact mem_image.mpr ⟨(b,a),mem_product.mpr ⟨bx,ay⟩,swap⟩
        · exact (diff ((mem_filter.mp ay).2.trans (mem_filter.mp by_).2.symm)).elim
      · exact mem_union_right _ (mem_image.mpr ⟨(b,a),mem_product.mpr ⟨mem_sdiff.mpr ⟨ba,hb⟩,aa⟩,swap⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_sdiff.mpr ⟨aa,ha⟩,ba⟩,eq⟩)
  refine ⟨sz,?_⟩
  apply (card_le_card contain).trans
  apply (card_union_le _ _).trans
  change _ ≤ X.card*Y.card+(A.card-(X.card+Y.card))*A.card
  rw [←dc]
  exact Nat.add_le_add (card_image_le.trans (card_product X Y).le) (card_image_le.trans (card_product D A).le)

end Parts

/-- Either the bounded-length palette already controls the union, or one
large pair leaves so few other labels that the entire union obeys the second
finite inequality. -/
theorem all_orders_alternative (A : Finset (ZMod N)) (label : ZMod N→ι) {h s q : ℕ}
    (two : 2≤q) (enough : s < q.choose 2) :
    let R := fun i j => anyDirect (arm A label i) (arm A label j) h s
    let H := (outputs A label R).card
    2*(h+q)*H+A.card^2≤(h+q)*A.card^2 ∨
      4*H≤A.card^2+4*(A.card^2+4*h-2*N) := by
  classical
  intro R H
  by_cases allSmall : ∀ i j,R i j → spillDirect (arm A label i) (arm A label j) h s
  · left
    have sub : outputs A label R⊆outputs A label (fun i j => spillDirect (arm A label i) (arm A label j) h s) := by
      intro x hx
      obtain ⟨i,j,e,hit⟩ := (mem_outputs ..).mp hx
      exact (mem_outputs ..).mpr ⟨i,j,allSmall i j e,hit⟩
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_card sub)) _).trans (bounded_spill_palette A label two enough)
  · right
    push Not at allSmall
    obtain ⟨i,j,edge,far⟩ := allSmall
    have distinct (u v : ι) (e : R u v) : u≠v := fun eq => no_diagonal _ _ _ (eq ▸ e)
    obtain ⟨sz,covered⟩ := two_parts_bound A label R distinct i j (distinct i j edge)
    let X := arm A label i
    let Y := arm A label j
    let p := X.card
    let b := Y.card
    let k := A.card
    let u := k-(p+b)
    change p+b≤k at sz
    change H≤p*b+u*k at covered
    have decomp : p+b+u=k := Nat.add_sub_of_le sz
    obtain ⟨inj,z,L,cap,holes,sp,good⟩ := edge
    have long : N+1 < 2*L := by by_contra! short; exact far ⟨inj,z,L,short,holes,sp,good⟩
    have total := prefix_count X Y z (le_refl L) cap
    have prod : (rect X Y∩cell z 1 L).card≤p*b :=
      (card_le_card inter_subset_left).trans (card_image_le.trans (card_product X Y).le)
    change (cell z 1 L \ rect X Y).card≤h at holes
    have len : L≤p*b+h := by omega
    have amgm := four_mul_le_sq_add p b
    rw [Nat.mul_assoc] at amgm
    have bal : 2*N≤(p+b)^2+4*h := by omega
    have pos : 2*N≤k^2+4*h := by nlinarith [Nat.pow_le_pow_left sz 2]
    have spare : k*u+2*N≤k^2+4*h := by nlinarith [Nat.mul_le_mul_right (p+b) sz]
    have cost : k*u≤k^2+4*h-2*N := by omega
    change 4*H≤k^2+4*(k^2+4*h-2*N)
    nlinarith [Nat.pow_le_pow_left sz 2]

universe v

/-- An explicit finite density estimate for all cyclic interval lengths. -/
theorem all_length_density {N : ℕ} [NeZero N] (A : Finset (ZMod N)) {ι : Type*}
    [DecidableEq ι] (label : ZMod N→ι) {h s q : ℕ} (two : 2≤q) (enough : s<q.choose 2)
    {δ : ℝ} (dp : 0≤δ) (size : (A.card:ℝ)^2≤(2+δ)*N) :
    ((outputs A label (fun i j => anyDirect (arm A label i) (arm A label j) h s)).card:ℝ)/N ≤
      1-1/(h+q:ℝ)+5*δ/4+4*h/N := by
  let H := (outputs A label (fun i j => anyDirect (arm A label i) (arm A label j) h s)).card
  let C : ℝ := h+q
  have n : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  have c2 : 2≤C := by dsimp only [C]; exact_mod_cast (show 2≤h+q by omega)
  have cp : 0<C := by linarith
  have err : 0≤δ*(N:ℝ) := mul_nonneg dp n.le
  change (H:ℝ)/N≤1-1/C+5*δ/4+4*h/N
  rcases all_orders_alternative A label (h:=h) two enough with a|a
  · have cap : 2*C*H+(A.card:ℝ)^2≤C*(A.card:ℝ)^2 := by dsimp only [C,H]; exact_mod_cast a
    have scaled := mul_le_mul_of_nonneg_left size (show 0≤C-1 by linarith)
    have extra : 0≤(h:ℝ)*C := by positivity
    field_simp
    nlinarith [mul_nonneg cp.le err]
  · have sub : ((A.card^2+4*h-2*N:ℕ):ℝ)≤δ*N+4*h := by
      by_cases pos : 2*N≤A.card^2+4*h
      · rw [Nat.cast_sub pos]; push_cast; linarith
      · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]; positivity
    have cap : 4*(H:ℝ)≤(A.card:ℝ)^2+4*((A.card^2+4*h-2*N:ℕ):ℝ) := by
      dsimp only [H]; exact_mod_cast a
    have small : (H:ℝ)/N≤1/2+5*δ/4+4*h/N := by
      field_simp
      nlinarith
    have inv : 1/C≤1/2 := (div_le_div_iff₀ cp (by norm_num)).mpr (by linarith)
    linarith

/-- The pinned Green statement is equivalent to asking for witnesses with the
simultaneous density ceiling for all bounded-hole, bounded-spill rectangles. -/
theorem green_iff_all_length_density : Green33StrictReduction.OrdinaryLimit ↔
    ∀ ε : ℝ,0<ε → ∃ᶠ N : ℕ+ in atTop,∃ A : Finset (ZMod N), A+A=univ ∧
      |(A.card:ℝ)/Real.sqrt N-Real.sqrt 2|<ε ∧
      ∀ (ι : Type v) [DecidableEq ι] (label : ZMod N→ι) (h s q : ℕ),2≤q → s<q.choose 2 →
        ((outputs A label (fun i j => anyDirect (arm A label i) (arm A label j) h s)).card:ℝ)/N≤
          1-1/(h+q:ℝ)+ε+4*h/N := by
  constructor
  · intro g ε ep
    let d := min (ε/5) 1
    have dp : 0<d := lt_min (by positivity) (by norm_num)
    have de : d≤ε/5 := min_le_left ..
    have d1 : d≤1 := min_le_right ..
    apply (g d dp).mono
    rintro N ⟨A,full,sz⟩
    refine ⟨A,full,sz.trans_le (by linarith),?_⟩
    intro ι _ label h s q two enough
    let r := (A.card:ℝ)/Real.sqrt N
    have rp : 0≤r := by dsimp [r]; positivity
    have rhi : r≤Real.sqrt 2+d := by dsimp [r]; linarith [(abs_lt.mp sz).2]
    have sq := Real.sq_sqrt (by norm_num : 0≤(2:ℝ))
    have root : Real.sqrt 2≤3/2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
    have lim : r^2≤2+4*d := by
      nlinarith [pow_le_pow_left₀ rp rhi 2,mul_le_mul_of_nonneg_right root dp.le,
        mul_le_mul_of_nonneg_right d1 dp.le]
    have n : 0 < ((N:ℕ):ℝ) := by exact_mod_cast N.property
    change ((A.card:ℝ)/Real.sqrt N)^2≤_ at lim
    rw [div_pow,Real.sq_sqrt n.le] at lim
    have upper := all_length_density A label (h:=h) two enough (show 0≤4*d by positivity) ((div_le_iff₀ n).mp lim)
    linarith
  · intro g ε ep
    apply (g ε ep).mono
    rintro N ⟨A,full,sz,_⟩
    exact ⟨A,full,sz⟩

#check (Green33.green_33 : Green33StrictReduction.OrdinaryLimit)

#print axioms anyDirect
#print axioms no_diagonal
#print axioms two_parts_bound
#print axioms all_orders_alternative
#print axioms all_length_density
#print axioms green_iff_all_length_density
end Green33IntervalBoundary
