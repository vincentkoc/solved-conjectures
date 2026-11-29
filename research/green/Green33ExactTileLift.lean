import Green33ExactTileDigits
import Green33IntervalBoundaryGaps

/-! Rectification for a cyclic rectangle whose image is an entire interval.
The elementary gap argument permits lengths slightly larger than half the order. -/
namespace Green33ExactInterval
open Set

/-- If a normalized rectangle fills exactly the interval below L modulo N
and 3L≤2N+1, none of its ordinary sums reaches N. Injectivity is unnecessary. -/
theorem no_winding {X Y : Set ℕ} {N L : ℕ} (short : 3*L≤2*N+1)
    (xs : ∀ x∈X,x<L) (ys : ∀ y∈Y,y<L)
    (inside : ∀ x∈X, ∀ y∈Y,(x+y)%N<L)
    (full : ∀ n<L,∃ x∈X,∃ y∈Y,(x+y)%N=n) :
    ∀ x∈X, ∀ y∈Y,x+y<N := by
  intro a ha b hb
  by_contra! wind
  have al := xs _ ha
  have bl := ys _ hb
  let t := 2*L-N-1
  have split (u v : ℕ) (ok : (u+v)%N<L) : u+v<L ∨ N≤u+v := by
    by_cases low : u+v<N
    · exact Or.inl (by rwa [Nat.mod_eq_of_lt low] at ok)
    · exact Or.inr (by omega)
  have target : t<L := by dsimp [t];omega
  obtain ⟨u,hu,v,hv,eq⟩ := full _ target
  have ul := xs _ hu
  have vl := ys _ hv
  by_cases low : u+v<N
  · rw [Nat.mod_eq_of_lt low] at eq
    have ucase := split u b (inside _ hu _ hb)
    have vcase := split a v (inside _ ha _ hv)
    dsimp [t] at eq
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at eq
    dsimp [t] at eq
    omega

open Finset Green33IntervalBlocks Green33IntervalBoundary
variable {N : ℕ} [NeZero N]

/-- Nonnegative cyclic offsets of one part from a chosen label. -/
def coordinates (A : Finset (ZMod N)) (a : ZMod N) : Set ℕ :=
  {n | n<N ∧ a+(n:ZMod N)∈A}

private theorem back (x a : ZMod N) : a+(((x-a).val:ℕ):ZMod N)=x := by simp

/-- After centring at any representation of the initial residue, the two
coordinate sets tile the same integer interval uniquely. -/
theorem coordinate_tiles (A B : Finset (ZMod N)) {a b : ZMod N} (ha : a∈A) (hb : b∈B)
    {L : ℕ} (short : 3*L≤2*N+1) (image_eq : rect A B=cell (a+b) 1 L)
    (inj : Set.InjOn (fun p : ZMod N×ZMod N => p.1+p.2) ((A ×ˢ B : Finset _):Set _)) :
    Tiles (coordinates A a) (coordinates B b) L := by
  let X := coordinates A a
  let Y := coordinates B b
  have room : L≤N := by omega
  have eval (x y : ℕ) :
      ((a+(x:ZMod N))+(b+y)-(a+b)).val=(x+y)%N := by
    have eq : (a+(x:ZMod N))+(b+y)-(a+b)=((x+y:ℕ):ZMod N) := by push_cast;abel
    rw [eq,ZMod.val_natCast]
  have inside (x : ℕ) (hx : x∈X) (y : ℕ) (hy : y∈Y) : (x+y)%N<L := by
    have hit : (a+x)+(b+y)∈rect A B := mem_image.mpr ⟨(a+x,b+y),mem_product.mpr ⟨hx.2,hy.2⟩,rfl⟩
    rw [image_eq] at hit
    simpa only [eval] using (cell_digit room _ _).mp hit
  have full (n : ℕ) (nl : n<L) : ∃ x∈X, ∃ y∈Y,(x+y)%N=n := by
    have hn : a+b+(n:ZMod N)∈cell (a+b) 1 L := (cell_digit room _ _).mpr
      (by simpa [ZMod.val_natCast_of_lt (nl.trans_le room)] using nl)
    rw [←image_eq] at hn
    obtain ⟨⟨u,v⟩,hin,eq⟩ := mem_image.mp hn
    let x := (u-a).val
    let y := (v-b).val
    have ex : a+(x:ZMod N)=u := back u a
    have ey : b+(y:ZMod N)=v := back v b
    refine ⟨x,⟨ZMod.val_lt _,ex ▸ (mem_product.mp hin).1⟩,y,⟨ZMod.val_lt _,ey ▸ (mem_product.mp hin).2⟩,?_⟩
    change u+v=a+b+(n:ZMod N) at eq
    rw [←eval,ex,ey,eq]
    simp [ZMod.val_natCast_of_lt (nl.trans_le room)]
  have zX : 0∈X := ⟨NeZero.pos N,by simpa using ha⟩
  have zY : 0∈Y := ⟨NeZero.pos N,by simpa using hb⟩
  have xl (x : ℕ) (hx : x∈X) : x<L := by simpa [Nat.mod_eq_of_lt hx.1] using inside x hx 0 zY
  have yl (y : ℕ) (hy : y∈Y) : y<L := by simpa [Nat.mod_eq_of_lt hy.1] using inside 0 zX y hy
  have low := no_winding short xl yl inside full
  refine ⟨fun x hx y hy => by simpa [Nat.mod_eq_of_lt (low x hx y hy)] using inside x hx y hy,?_,?_⟩
  · intro n hn
    obtain ⟨x,hx,y,hy,eq⟩ := full n hn
    exact ⟨x,hx,y,hy,by rwa [Nat.mod_eq_of_lt (low x hx y hy)] at eq⟩
  · intro x hx y hy u hu v hv eq
    have sum : ((x:ZMod N)+y)=u+v := by exact_mod_cast (congrArg (fun n : ℕ => (n:ZMod N)) eq)
    have cp := @inj (a+x,b+y) (mem_product.mpr ⟨hx.2,hy.2⟩) (a+u,b+v) (mem_product.mpr ⟨hu.2,hv.2⟩)
      (by change (a+↑x)+(b+↑y)=(a+↑u)+(b+↑v); linear_combination (norm := abel) sum)
    have sy : (y:ZMod N)=v := add_left_cancel (congrArg Prod.snd cp)
    simpa [ZMod.val_natCast_of_lt hy.1,ZMod.val_natCast_of_lt hv.1] using congrArg ZMod.val sy

/-- At N=3m+1 and L=2m+2, the sums of X={0,2m+1} and
Y={0}∪[m+1,2m] represent exactly [0,L) modulo N with unique inputs.
The upper block from each factor winds. -/
theorem sharp_winding (m : ℕ) (pos : 0 < m) :
    let N := 3*m+1
    let L := 2*m+2
    let X : Set ℕ := {x | x=0 ∨ x=2*m+1}
    let Y : Set ℕ := {y | y=0 ∨ m<y ∧ y≤2*m}
    (∀ x∈X,∀ y∈Y,(x+y)%N<L) ∧
    (∀ n<L,∃ x∈X,∃ y∈Y,(x+y)%N=n) ∧
    (∀ x∈X,∀ y∈Y,∀ a∈X,∀ b∈Y,(x+y)%N=(a+b)%N → x=a ∧ y=b) ∧
    (∃ x∈X,∃ y∈Y,N≤x+y) := by
  intro N L X Y
  have code (x : ℕ) (hx : x∈X) (y : ℕ) (hy : y∈Y) :
      (x=0 ∧ y=0 ∧ (x+y)%N=0) ∨
      (x=0 ∧ m<y ∧ y≤2*m ∧ (x+y)%N=y) ∨
      (x=2*m+1 ∧ y=0 ∧ (x+y)%N=2*m+1) ∨
      (x=2*m+1 ∧ m<y ∧ y≤2*m ∧ (x+y)%N=y-m) := by
    rcases hx with rfl|rfl <;> rcases hy with rfl|⟨lo,hi⟩
    · simp
    · exact Or.inr (Or.inl ⟨rfl,lo,hi,by rw [Nat.zero_add,Nat.mod_eq_of_lt (by dsimp [N];omega)]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,by rw [Nat.add_zero,Nat.mod_eq_of_lt (by dsimp [N];omega)]⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨rfl,lo,hi,?_⟩))
      dsimp [N]
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx y hy
    have := code x hx y hy
    dsimp [L];omega
  · intro n nl
    change n<2*m+2 at nl
    by_cases z : n=0
    · exact ⟨0,Or.inl rfl,0,Or.inl rfl,by simp [z]⟩
    by_cases low : n ≤ m
    · have b : n+m∈Y := Or.inr ⟨by omega,by omega⟩
      have val := code (2*m+1) (Or.inr rfl) (n+m) b
      exact ⟨2*m+1,Or.inr rfl,n+m,b,by omega⟩
    by_cases mid : n≤2*m
    · have b : n∈Y := Or.inr ⟨by omega,mid⟩
      have val := code 0 (Or.inl rfl) n b
      exact ⟨0,Or.inl rfl,n,b,by omega⟩
    · have val := code (2*m+1) (Or.inr rfl) 0 (Or.inl rfl)
      exact ⟨2*m+1,Or.inr rfl,0,Or.inl rfl,by omega⟩
  · intro x hx y hy a ha b hb eq
    have c := code x hx y hy
    have d := code a ha b hb
    omega
  · exact ⟨2*m+1,Or.inr rfl,2*m,Or.inr ⟨by omega,by omega⟩,by dsimp [N];omega⟩

#print axioms sharp_winding
#print axioms no_winding
#print axioms coordinates
#print axioms coordinate_tiles
end Green33ExactInterval
