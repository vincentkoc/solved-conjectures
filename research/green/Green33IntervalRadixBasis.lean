import Green33IntervalScaleBudget

/-! A radix basis attaining the quarter-square counting bound. -/
open Finset
open scoped Pointwise
namespace Green33IntervalBlocks
namespace Radix
variable {N p : ℕ}

def start (N p j : ℕ) : ZMod N := ↑(p*j)
def block (N p j : ℕ) : Finset (ZMod N) := cell (start N p j) 1 p
def offsets (N p : ℕ) : Finset (ZMod N) := block N p 0
def marks (N p : ℕ) : Finset (ZMod N) := (Icc 1 p).image (start N p)
def seed (N p : ℕ) : Finset (ZMod N) := offsets N p ∪ marks N p

private theorem end_le (room : p*(p+1)≤N) {j : ℕ} (hj : j≤p) :
    p*(j+1)≤N := (Nat.mul_le_mul_left _ (by omega)).trans room

private theorem code_lt (room : p*(p+1)≤N) {j i : ℕ} (hj : j≤p) (hi : i<p) :
    p*j+i<N := lt_of_lt_of_le (by rw [Nat.mul_add_one]; omega) (end_le room hj)

private theorem start_val (hp : 0<p) (room : p*(p+1)≤N) {j : ℕ} (hj : j≤p) :
    (start N p j).val=p*j := ZMod.val_natCast_of_lt (by simpa using code_lt room hj (i:=0) hp)

/-- A target belongs to the jth interval exactly when its quotient digit is j. -/
theorem mem_block (hp : 0<p) (room : p*(p+1)≤N) {j : ℕ} (hj : j≤p) (x : ZMod N) :
    x∈block N p j ↔ x.val/p=j := by
  constructor
  · intro hx
    obtain ⟨i,hi,eq⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    have cast : ((p*j+i:ℕ):ZMod N)=x := by simpa [start,nsmul_eq_mul] using eq
    have val := congrArg ZMod.val cast
    rw [ZMod.val_natCast_of_lt (code_lt room hj hi')] at val
    rw [←val]
    simpa [Nat.mul_comm, Nat.div_eq_of_lt hi',hp] using Nat.mul_add_div hp j i
  · intro same
    refine mem_image.mpr ⟨x.val%p,mem_range.mpr (Nat.mod_lt _ hp),?_⟩
    have decode : p*j+x.val%p=x.val := by rw [←same,Nat.add_comm]; exact Nat.mod_add_div _ _
    let : NeZero N := ⟨(lt_of_lt_of_le (Nat.mul_pos hp (by omega : 0<p+1)) room).ne'⟩
    simpa [start,nsmul_eq_mul] using congrArg (fun z : ℕ => (z:ZMod N)) decode

private theorem digit_mark (hp : 0<p) (room : p*(p+1)≤N) {j : ℕ} (hj : j≤p) :
    (start N p j).val/p=j := by rw [start_val hp room hj,Nat.mul_div_cancel_left _ hp]

private theorem marks_disjoint (hp : 0<p) (room : p*(p+1)≤N) :
    Disjoint (offsets N p) (marks N p) := by
  apply disjoint_left.mpr
  intro x hx ht
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  obtain ⟨pos,small⟩ := mem_Icc.mp hj
  have d := (mem_block hp room (Nat.zero_le _) _).mp hx
  rw [digit_mark hp room small] at d
  omega

theorem card_seed (hp : 0<p) (room : p*(p+1)≤N) : (seed N p).card=2*p := by
  have pn : p≤N := (Nat.le_mul_of_pos_right p (by omega : 0<p+1)).trans room
  have inj : Set.InjOn (start N p) (Icc 1 p : Finset ℕ) := by
    intro i hi j hj eq
    simpa [digit_mark hp room (mem_Icc.mp hi).2,digit_mark hp room (mem_Icc.mp hj).2] using
      congrArg (fun x : ZMod N => x.val/p) eq
  rw [seed,card_union_of_disjoint (marks_disjoint hp room),offsets,block,cyclic_cell_card pn,
    marks,card_image_of_injOn inj,Nat.card_Icc]
  omega

theorem low_arm (hp : 0<p) (room : p*(p+1)≤N) :
    arm (seed N p) (fun x => x.val/p) 0=offsets N p := by
  ext x
  simp only [arm,mem_filter,seed,mem_union]
  exact ⟨fun h => (mem_block hp room (Nat.zero_le _) x).mpr h.2,
    fun h => ⟨Or.inl h,(mem_block hp room (Nat.zero_le _) x).mp h⟩⟩

theorem high_arm (hp : 0<p) (room : p*(p+1)≤N) {j : ℕ} (hj : j∈Icc 1 p) :
    arm (seed N p) (fun x => x.val/p) j={start N p j} := by
  ext x
  rw [arm,mem_filter,mem_singleton]
  constructor
  · rintro ⟨hx,hd⟩
    rcases mem_union.mp hx with low|mark
    · have z := (mem_block hp room (Nat.zero_le _) x).mp low
      have pos := (mem_Icc.mp hj).1
      omega
    obtain ⟨m,hm,rfl⟩ := mem_image.mp mark
    rw [digit_mark hp room (mem_Icc.mp hm).2] at hd
    exact congrArg (start N p) hd
  · rintro rfl
    exact ⟨mem_union_right _ (mem_image_of_mem _ hj),digit_mark hp room (mem_Icc.mp hj).2⟩

/-- The p nonzero blocks have exact low-arm/singleton-arm factorizations. -/
theorem block_rect (hp : 0<p) (room : p*(p+1)≤N) {j : ℕ} (hj : j∈Icc 1 p) :
    rect (arm (seed N p) (fun x => x.val/p) 0) (arm (seed N p) (fun x => x.val/p) j)=block N p j := by
  rw [low_arm hp room,high_arm hp room hj]
  ext x
  constructor
  · intro hx
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain rfl := mem_singleton.mp hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    refine mem_image.mpr ⟨i,hi,?_⟩
    simp [start,add_comm]
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨(i•(1:ZMod N),start N p j),mem_product.mpr ⟨?_,mem_singleton_self _⟩,add_comm ..⟩
    exact mem_image.mpr ⟨i,hi,by simp [start]⟩

end Radix
end Green33IntervalBlocks

/-! Sharpness for a radix basis and for a set at the critical size. -/
open Finset
open scoped Pointwise
namespace Green33IntervalBlocks.Radix
variable {N p : ℕ} [NeZero N]

omit [NeZero N] in
/-- The positive radix blocks qualify on the full finite efficiency test. -/
theorem efficient_blocks (hp : 0<p) (room : p*(p+1)≤N) {j : ℕ} (hj : j∈Icc 1 p) :
    efficient (arm (seed N p) (fun x => x.val/p) 0) (arm (seed N p) (fun x => x.val/p) j) (block N p j) := by
  have pn : p≤N := (Nat.le_mul_of_pos_right p (by omega : 0<p+1)).trans room
  rw [efficient,block_rect hp room hj,inter_self,low_arm hp room,high_arm hp room hj]
  simp only [offsets,block,cyclic_cell_card pn,card_singleton,mul_one]
  omega

/-- The p by p cross-rectangle already contributes p squared distinct residues. -/
theorem mass_lower (hp : 0<p) (room : p*(p+1)≤N) :
    p^2≤(outputs (seed N p) (fun x => x.val/p) (intervalRelation (seed N p) (fun x => x.val/p) 1 p)).card := by
  classical
  let A := seed N p
  let label := fun x : ZMod N => x.val/p
  let S := Icc 1 p
  have pn : p≤N := (Nat.le_mul_of_pos_right p (by omega : 0<p+1)).trans room
  have disj : (S:Set ℕ).PairwiseDisjoint (block N p) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x xi xj
    exact ne (((mem_block hp room (mem_Icc.mp hi).2 x).mp xi).symm.trans ((mem_block hp room (mem_Icc.mp hj).2 x).mp xj))
  have contain : S.biUnion (block N p)⊆outputs A label (intervalRelation A label 1 p) := by
    intro x hx
    obtain ⟨j,hj,xj⟩ := mem_biUnion.mp hx
    apply (mem_outputs ..).mpr
    exact ⟨0,j,⟨start N p j,efficient_blocks hp room hj⟩,by rw [block_rect hp room hj];exact xj⟩
  have bound := card_le_card contain
  rw [card_biUnion disj] at bound
  simpa [S,block,cyclic_cell_card pn,Nat.card_Icc,pow_two,A,label] using bound

/-- Equality in the unrestricted quarter-square estimate at every sufficiently
large modulus supporting these digits. -/
theorem saturation (hp : 2≤p) (room : p*(p+1)≤N) (large : 20000*p≤N) :
    4*(outputs (seed N p) (fun x => x.val/p) (intervalRelation (seed N p) (fun x => x.val/p) 1 p)).card
      =(seed N p).card^2 := by
  have pos : 0<p := by omega
  apply le_antisymm (single_scale_bound _ _ hp (Or.inr large))
  rw [card_seed pos room]
  have lo := Nat.mul_le_mul_left 4 (mass_lower pos room)
  nlinarith

/-- At the exact radix order the same set is an ordinary cyclic sum basis. -/
theorem radix_basis (hp : 0<p) (ord : N=p*(p+1)) : seed N p+seed N p=univ := by
  apply eq_univ_of_forall
  intro x
  let j := x.val/p
  have jle : j≤p := by
    have := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.mul_comm,←ord]; exact x.val_lt)
    omega
  have hit : x∈block N p j := (mem_block hp ord.ge jle x).mpr rfl
  by_cases jz : j=0
  · have hx : x∈seed N p := mem_union_left _ (by simpa [jz,offsets] using hit)
    have hz : (0:ZMod N)∈seed N p := by
      apply mem_union_left
      apply (mem_block hp ord.ge (Nat.zero_le _) _).mpr
      simp
    exact mem_add.mpr ⟨x,hx,0,hz,add_zero _⟩
  · have hj : j∈Icc 1 p := mem_Icc.mpr ⟨Nat.pos_of_ne_zero jz,jle⟩
    rw [←block_rect hp ord.ge hj] at hit
    obtain ⟨⟨a,b⟩,ab,eq⟩ := mem_image.mp hit
    obtain ⟨ha,hb⟩ := mem_product.mp ab
    exact mem_add.mpr ⟨a,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,eq⟩

end Green33IntervalBlocks.Radix

#print axioms Green33IntervalBlocks.Radix.start
#print axioms Green33IntervalBlocks.Radix.block
#print axioms Green33IntervalBlocks.Radix.offsets
#print axioms Green33IntervalBlocks.Radix.marks
#print axioms Green33IntervalBlocks.Radix.seed
#print axioms Green33IntervalBlocks.Radix.mem_block
#print axioms Green33IntervalBlocks.Radix.card_seed
#print axioms Green33IntervalBlocks.Radix.low_arm
#print axioms Green33IntervalBlocks.Radix.high_arm
#print axioms Green33IntervalBlocks.Radix.block_rect
#print axioms Green33IntervalBlocks.Radix.efficient_blocks
#print axioms Green33IntervalBlocks.Radix.mass_lower
#print axioms Green33IntervalBlocks.Radix.saturation
#print axioms Green33IntervalBlocks.Radix.radix_basis
