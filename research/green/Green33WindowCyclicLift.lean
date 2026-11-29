import Green33WindowTwoEnds
import Green33ExactTileLift
import Green33IntervalRoundedCells

/-! Lift both ends of a defective cyclic interval into ordinary coordinates. -/
namespace Green33WindowTiles
open Finset Green33IntervalBlocks Green33IntervalBoundary Green33ExactInterval
/-- A wrapping pair creates an entire internal gap. Two sites at distance w
in that gap cannot both be hidden in a single window of width w. -/
theorem no_winding {X Y : Set ℕ} {N L p w : ℕ} (short : 3*L+w≤2*N+1)
    (xs : ∀ x∈X,x<L) (ys : ∀ y∈Y,y<L)
    (inside : ∀ x∈X,∀ y∈Y,(x+y)%N<L)
    (full : ∀ n<L,n<p ∨ p+w≤n → ∃ x∈X,∃ y∈Y,(x+y)%N=n) :
    ∀ x∈X,∀ y∈Y,x+y<N := by
  intro a ha b hb
  by_contra! wind
  have al := xs _ ha
  have bl := ys _ hb
  let t := 2*L-N-1
  have split (u v : ℕ) (ok : (u+v)%N<L) : u+v<L ∨ N≤u+v := by
    by_cases low : u+v<N
    · exact Or.inl (by rwa [Nat.mod_eq_of_lt low] at ok)
    · exact Or.inr (by omega)
  have missing (n : ℕ) (lo : t≤n) (hi : n≤N-L) (u : ℕ) (hu : u∈X) (v : ℕ) (hv : v∈Y) :
      (u+v)%N≠n := by
    intro eq
    have ul := xs _ hu
    have vl := ys _ hv
    by_cases low : u+v<N
    · rw [Nat.mod_eq_of_lt low] at eq
      have ucase := split u b (inside _ hu _ hb)
      have vcase := split a v (inside _ ha _ hv)
      dsimp [t] at lo;omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at eq
      dsimp [t] at lo;omega
  have width : t+w≤N-L := by dsimp [t];omega
  have mid : N-L<L := by omega
  by_cases early : t<p
  · obtain ⟨u,hu,v,hv,eq⟩ := full t (by omega) (Or.inl early)
    exact missing t (le_refl t) (by omega) u hu v hv eq
  · obtain ⟨u,hu,v,hv,eq⟩ := full (t+w) (by omega) (Or.inr (by omega))
    exact missing (t+w) (by omega) width u hu v hv eq

variable {N : ℕ} [NeZero N]

/-- A directly represented subset of a cyclic interval with attained endpoints.
Every missing site lies in the one window starting at p with width w. -/
def Certificate (A B : Finset (ZMod N)) (z : ZMod N) (L p w : ℕ) : Prop :=
  2≤L ∧ L≤N ∧ p+w≤L ∧
  Set.InjOn (fun t : ZMod N×ZMod N => t.1+t.2) ((A ×ˢ B : Finset _):Set _) ∧
  rect A B⊆cell z 1 L ∧ z∈rect A B ∧ z+((L-1:ℕ):ZMod N)∈rect A B ∧
  ∀ n<L,n<p ∨ p+w≤n → z+(n:ZMod N)∈rect A B

omit [NeZero N] in
private theorem window_span (A B : Finset (ZMod N)) (z : ZMod N) {L p w : ℕ}
    (cert : Certificate A B z L p w) : L≤(rect A B).card+w := by
  obtain ⟨_,ln,fit,_,_,_,_,cover⟩ := cert
  have sub : cell z 1 L⊆rect A B∪cell (z+p) 1 w := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have jl := mem_range.mp hj
    by_cases good : j<p ∨ p+w≤j
    · exact mem_union_left _ (by simpa [nsmul_eq_mul] using cover j jl good)
    · apply mem_union_right
      refine mem_image.mpr ⟨j-p,mem_range.mpr (by omega),?_⟩
      have le : p≤j := by omega
      simp [nsmul_eq_mul,Nat.cast_sub le]
  have size := (card_le_card sub).trans (card_union_le _ _)
  rwa [cyclic_cell_card ln,cyclic_cell_card (by omega : w≤N)] at size

/-- A common cardinality threshold rectifies every certificate of window width
at most W, including independently chosen overlapping summands. -/
theorem certificate_short (S A B : Finset (ZMod N)) (asub : A⊆S) (bsub : B⊆S)
    (z : ZMod N) {L p w W : ℕ} (cert : Certificate A B z L p w)
    (width : w≤W) (sparse : 3*(S.card+1)^2+16*W≤8*N+4) : 3*L+w≤2*N+1 := by
  have span := window_span A B z cert
  obtain ⟨_,_,_,inj,_⟩ := cert
  have cap : (A∩B).card≤1 := card_le_one.mpr fun x ax y ay => by
    obtain ⟨xx,xy⟩ := mem_inter.mp ax
    obtain ⟨yx,yy⟩ := mem_inter.mp ay
    exact congrArg Prod.fst (@inj (x,y) (mem_product.mpr ⟨xx,yy⟩) (y,x) (mem_product.mpr ⟨yx,xy⟩) (add_comm ..))
  have un := card_le_card (union_subset asub bsub)
  have count := card_union_add_card_inter A B
  have sz : A.card+B.card≤S.card+1 := by omega
  have bound := (four_mul_le_sq_add A.card B.card).trans (Nat.pow_le_pow_left sz 2)
  have prod : (rect A B).card=A.card*B.card := (card_image_of_injOn inj).trans (card_product A B)
  rw [Nat.mul_assoc] at bound
  omega

/-- The cyclic coordinates form an ordinary window with both maxima attained. -/
theorem lift_window (A B : Finset (ZMod N)) {a b : ZMod N} (ha : a∈A) (hb : b∈B)
    {L p w : ℕ} (cert : Certificate A B (a+b) L p w) (short : 3*L+w≤2*N+1) :
    ∃ U V, U+V+1=L ∧ Window (coordinates A a) (coordinates B b) U V p w := by
  obtain ⟨large,room,fit,inj,subset,_,last,interior⟩ := cert
  let X := coordinates A a
  let Y := coordinates B b
  have eval (x y : ℕ) : ((a+(x:ZMod N))+(b+y)-(a+b)).val=(x+y)%N := by
    have eq : (a+(x:ZMod N))+(b+y)-(a+b)=((x+y:ℕ):ZMod N) := by push_cast;abel
    rw [eq,ZMod.val_natCast]
  have inside (x : ℕ) (hx : x∈X) (y : ℕ) (hy : y∈Y) : (x+y)%N<L := by
    have hit : (a+x)+(b+y)∈rect A B := mem_image.mpr ⟨(a+x,b+y),mem_product.mpr ⟨hx.2,hy.2⟩,rfl⟩
    simpa only [eval] using (cell_digit room _ _).mp (subset hit)
  have lift (n : ℕ) (nl : n<L) (hit : a+b+(n:ZMod N)∈rect A B) : ∃ x∈X,∃ y∈Y,(x+y)%N=n := by
    obtain ⟨⟨u,v⟩,hin,eq⟩ := mem_image.mp hit
    let x := (u-a).val
    let y := (v-b).val
    have ex : a+(x:ZMod N)=u := by simp [x]
    have ey : b+(y:ZMod N)=v := by simp [y]
    refine ⟨x,⟨ZMod.val_lt _,ex ▸ (mem_product.mp hin).1⟩,y,⟨ZMod.val_lt _,ey ▸ (mem_product.mp hin).2⟩,?_⟩
    change u+v=a+b+(n:ZMod N) at eq
    rw [←eval,ex,ey,eq]
    simp [ZMod.val_natCast_of_lt (nl.trans_le room)]
  have full (n : ℕ) (nl : n<L) (good : n<p ∨ p+w≤n) := lift n nl (interior n nl good)
  have x0 : 0∈X := ⟨NeZero.pos N,by simpa using ha⟩
  have y0 : 0∈Y := ⟨NeZero.pos N,by simpa using hb⟩
  have xl (x : ℕ) (hx : x∈X) : x<L := by simpa [Nat.mod_eq_of_lt hx.1] using inside x hx 0 y0
  have yl (y : ℕ) (hy : y∈Y) : y<L := by simpa [Nat.mod_eq_of_lt hy.1] using inside 0 x0 y hy
  have low := Green33WindowTiles.no_winding short xl yl inside full
  have bound (x : ℕ) (hx : x∈X) (y : ℕ) (hy : y∈Y) : x+y<L := by
    simpa only [Nat.mod_eq_of_lt (low x hx y hy)] using inside x hx y hy
  obtain ⟨U,xu,V,yv,eq⟩ := lift (L-1) (by omega) last
  rw [Nat.mod_eq_of_lt (low _ xu _ yv)] at eq
  refine ⟨U,V,by omega,x0,y0,xu,yv,
    fun x hx => by have := bound x hx V yv;omega,
    fun y hy => by have := bound U xu y hy;omega,?_,?_⟩
  · intro n nl good
    obtain ⟨x,hx,y,hy,e⟩ := full n (by omega) good
    exact ⟨x,hx,y,hy,by rwa [Nat.mod_eq_of_lt (low x hx y hy)] at e⟩
  · intro x hx y hy u hu v hv eq
    have sum : ((x:ZMod N)+y)=u+v := by exact_mod_cast (congrArg (fun n : ℕ => (n:ZMod N)) eq)
    have cp := @inj (a+x,b+y) (mem_product.mpr ⟨hx.2,hy.2⟩) (a+u,b+v) (mem_product.mpr ⟨hu.2,hv.2⟩)
      (by change (a+↑x)+(b+↑y)=(a+↑u)+(b+↑v); linear_combination (norm := abel) sum)
    have sy : (y:ZMod N)=v := add_left_cancel (congrArg Prod.snd cp)
    simpa [ZMod.val_natCast_of_lt hy.1,ZMod.val_natCast_of_lt hv.1] using congrArg ZMod.val sy

#print axioms no_winding
#print axioms Certificate
#print axioms certificate_short
#print axioms lift_window
end Green33WindowTiles
