import Green33IntervalBoundaryPalette

/-! Staggered arithmetic progressions with a long, completely occupied interior. -/
open Finset
namespace Green33IntervalBoundary
open Green33IntervalBlocks
namespace Staggered
variable {N d M : ℕ}

def progression (N step count : ℕ) : Finset (ZMod N) :=
  (range count).image (fun i : ℕ => ((step*i:ℕ):ZMod N))

private theorem progression_card {step n : ℕ} (hp : 0 < step) (room : step*n≤N) :
    (progression N step n).card=n := by
  apply (card_image_of_injOn _).trans (card_range n)
  intro i hi j hj eq
  have lo (k : ℕ) (hk : k∈range n) : step*k < N := (Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) hp).trans_le room
  have v := congrArg ZMod.val eq
  change ((↑(step*i):ZMod N).val)=((↑(step*j):ZMod N).val) at v
  rw [ZMod.val_natCast_of_lt (lo _ hi),ZMod.val_natCast_of_lt (lo _ hj)] at v
  exact Nat.eq_of_mul_eq_mul_left hp v

private theorem no_small_gap {step n g : ℕ} (gp : 0 < g) (gs : g < step) (room : step*n≤N) :
    ¬hasGap (progression N step n) g := by
  rintro ⟨x,hx,hg⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,eq⟩ := mem_image.mp hg
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have bound : step*i+g < N := calc
    _ < step*i+step := by omega
    _ = step*(i+1) := by ring
    _ ≤ N := (Nat.mul_le_mul_left _ hi').trans room
  have bound' : step*j < N := (Nat.mul_lt_mul_of_pos_left hj' (gp.trans gs)).trans_le room
  change (↑(step*j):ZMod N)=↑(step*i)+↑g at eq
  rw [←Nat.cast_add] at eq
  have v := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt bound',ZMod.val_natCast_of_lt bound] at v
  have e := congrArg (· % step) v
  simp [Nat.add_mod,Nat.mod_eq_of_lt gs] at e
  omega

def core (N d M : ℕ) : Finset (ZMod N) :=
  cell (↑(d*(d-1)):ZMod N) 1 (d*(M+1-d))

private theorem small_sum (room : 2*(d+1)*(d+M)≤N) (dp : 0 < d) {i j : ℕ} (hi : i < d) (hj : j < M) :
    (d+1)*i+d*j < N := by
  have h1 := Nat.mul_lt_mul_of_pos_left hi (by omega : 0 < d+1)
  have h2 := Nat.mul_lt_mul_of_pos_left hj dp
  nlinarith

/-- Different rows have different residues modulo d; within a row the column
is determined by its sum. No input wraps at the stated ambient order. -/
theorem unique_inputs (room : 2*(d+1)*(d+M)≤N) (dp : 0 < d) :
    Set.InjOn (fun p : ZMod N×ZMod N => p.1+p.2)
      ((progression N (d+1) d ×ˢ progression N d M : Finset (ZMod N×ZMod N)):Set (ZMod N×ZMod N)) := by
  rintro ⟨a,b⟩ hab ⟨c,e⟩ hce eq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_product.mp hab).1
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_product.mp hab).2
  obtain ⟨k,hk,rfl⟩ := mem_image.mp (mem_product.mp hce).1
  obtain ⟨l,hl,rfl⟩ := mem_image.mp (mem_product.mp hce).2
  have c1 := small_sum room dp (mem_range.mp hi) (mem_range.mp hj)
  have c2 := small_sum room dp (mem_range.mp hk) (mem_range.mp hl)
  change (↑((d+1)*i):ZMod N)+↑(d*j)=↑((d+1)*k)+↑(d*l) at eq
  rw [←Nat.cast_add,←Nat.cast_add] at eq
  have v := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt c1,ZMod.val_natCast_of_lt c2] at v
  have rem := congrArg (·%d) v
  simp [Nat.add_mod,Nat.add_mul,Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hk)] at rem
  subst k
  have jl := Nat.eq_of_mul_eq_mul_left dp (Nat.add_left_cancel v)
  subst l
  rfl

/-- Every point of the entire interior cell occurs. -/
theorem fills_core (dp : 0 < d) (dm : d≤M) :
    core N d M ⊆ rect (progression N (d+1) d) (progression N d M) := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  let n := d*(d-1)+t
  let i := n%d
  let j := n/d-i
  have ii : i < d := Nat.mod_lt _ dp
  have w : d-1≤n/d := (Nat.le_div_iff_mul_le dp).mpr (by dsimp [n]; rw [Nat.mul_comm];omega)
  have iw : i≤n/d := by omega
  have h := mem_range.mp ht
  have width : d*(d-1)+d*(M+1-d)=d*M := by rw [←Nat.mul_add]; congr 1;omega
  have upper : n < d*M := by dsimp [n];omega
  have nm : n/d < M := (Nat.div_lt_iff_lt_mul dp).mpr (by simpa [Nat.mul_comm] using upper)
  have jj : j < M := (Nat.sub_le ..).trans_lt nm
  have rep : (d+1)*i+d*j=n := by
    have split : i+d*(n/d)=n := Nat.mod_add_div _ _
    have split' : i+(n/d-i)=n/d := by omega
    calc
      _ = i+d*(i+(n/d-i)) := by dsimp [j]; ring
      _ = n := by rw [split',split]
  apply mem_image.mpr
  refine ⟨(↑((d+1)*i),↑(d*j)),mem_product.mpr ⟨mem_image_of_mem _ (mem_range.mpr ii),mem_image_of_mem _ (mem_range.mpr jj)⟩,?_⟩
  change ((↑((d+1)*i):ZMod N)+↑(d*j))=↑(d*(d-1))+t•1
  simpa [n,nsmul_eq_mul] using congrArg (fun z : ℕ => (z:ZMod N)) rep

/-- The family misses no interior site, has exactly d(d−1) outside inputs,
and neither factor has a positive gap below d. The interior length increases
with M at fixed d. -/
theorem witness (dp : 0 < d) (dm : d≤M) (room : 2*(d+1)*(d+M)≤N) :
    let A := progression N (d+1) d
    let B := progression N d M
    let I := core N d M
    (I \ rect A B).card=0 ∧ (outsidePairs A B I).card=d*(d-1) ∧
    I.card=d*(M+1-d) ∧
    (∀ g,0 < g → g < d → ¬hasGap A g ∧ ¬hasGap B g) := by
  classical
  intro A B I
  have u := unique_inputs room dp
  have fill : I⊆rect A B := fills_core dp dm
  have left : (d+1)*d≤N := by nlinarith
  have right : d*M≤N := by nlinarith
  have width : d*(d-1)+d*(M+1-d)=d*M := by rw [←Nat.mul_add];congr 1;omega
  have sz : I.card=d*(M+1-d) := cyclic_cell_card (by omega) _
  let P := A ×ˢ B
  let f (x : ZMod N×ZMod N) := x.1+x.2
  let inner := P.filter (fun x => f x∈I)
  have im : inner.image f=I := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hp).2
    · intro hx
      obtain ⟨p,hp,eq⟩ := mem_image.mp (fill hx)
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,by change p.1+p.2∈I;rw [eq];exact hx⟩,eq⟩
  have inject : Set.InjOn f inner := u.mono (by intro x hx;exact (mem_filter.mp hx).1)
  have count := card_image_of_injOn inject
  rw [im,sz] at count
  have pc : P.card=d*M := by
    rw [card_product,progression_card (by omega) left,progression_card dp right]
  have part : inner.card+(outsidePairs A B I).card=P.card := card_filter_add_card_filter_not (s:=P) (fun x => f x∈I)
  refine ⟨by simp [sdiff_eq_empty_iff_subset.mpr fill],by omega,sz,?_⟩
  intro g gp small
  exact ⟨no_small_gap gp (by omega) left,no_small_gap gp small right⟩

#print axioms progression
#print axioms core
#print axioms unique_inputs
#print axioms fills_core
#print axioms witness
end Staggered

/-- Shortness matters for the individual gap certificate: these two progressions
tile twelve consecutive sites modulo thirteen, and neither has a unit gap. -/
theorem winding_example :
    let A : Finset (ZMod 13) := {0,5,10}
    let B : Finset (ZMod 13) := {0,2,4,6}
    rect A B = cell 9 1 12 ∧ (rect A B).card=A.card*B.card ∧
      ¬hasGap A 1 ∧ ¬hasGap B 1 := by
  dsimp only
  unfold hasGap
  decide +kernel

#print axioms winding_example
end Green33IntervalBoundary
