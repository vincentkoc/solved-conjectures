import Mathlib

/-! Interval dilation preserves the normalized peak of the ordered sum counts. -/
namespace Green35Sidon
open Finset

/-- Ordered pairs at a prescribed sum, including the diagonal. -/
def fiber (A : Finset ℕ) (z : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun p => p.1 + p.2 = z

/-- Replace each point `a` by the half-open integer interval `[k*a,k*(a+1))`. -/
def block (A : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (A ×ˢ range k).image fun p => k*p.1+p.2

private theorem digit_div {k i : ℕ} (hi : i < k) (a : ℕ) :
    (k*a+i)/k = a := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]

private theorem digit_mod {k i : ℕ} (hi : i < k) (a : ℕ) :
    (k*a+i)%k = i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

theorem mem_block {A : Finset ℕ} {k x : ℕ} (hk : 0 < k) :
    x ∈ block A k ↔ x/k ∈ A := by
  constructor
  · rintro hx
    obtain ⟨⟨a,i⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hi⟩ := mem_product.mp h
    simpa only [digit_div (mem_range.mp hi)] using ha
  · intro hx
    exact mem_image.mpr ⟨(x/k,x%k),
      mem_product.mpr ⟨hx,mem_range.mpr (Nat.mod_lt _ hk)⟩,Nat.div_add_mod ..⟩

theorem card_block (A : Finset ℕ) (k : ℕ) : (block A k).card = k*A.card := by
  unfold block
  rw [card_image_of_injOn,card_product,card_range,Nat.mul_comm]
  intro ⟨a,i⟩ ha ⟨b,j⟩ hb eq
  have hi := mem_range.mp (mem_product.mp ha).2
  have hj := mem_range.mp (mem_product.mp hb).2
  change k*a+i = k*b+j at eq
  exact Prod.ext (by simpa only [digit_div hi,digit_div hj] using congrArg (· / k) eq)
    (by simpa only [digit_mod hi,digit_mod hj] using congrArg (· % k) eq)

theorem block_subset {A : Finset ℕ} {n : ℕ} (fit : A ⊆ range n) (k : ℕ) :
    block A k ⊆ range (k*n) := by
  intro x hx
  obtain ⟨⟨a,i⟩,h,rfl⟩ := mem_image.mp hx
  have ⟨ha,hi⟩ := mem_product.mp h
  have an := mem_range.mp (fit ha)
  have ik := mem_range.mp hi
  apply mem_range.mpr
  change k*a+i < k*n
  calc k*a+i < k*(a+1) := by rw [Nat.mul_add,Nat.mul_one];omega
       _ ≤ k*n := Nat.mul_le_mul_left _ an

private theorem slice (A : Finset ℕ) {k i r : ℕ} (hi : i<k) (hr : r<k) (q : ℕ) :
    ((fiber (block A k) (k*q+(i+r))).filter (fun p => p.1%k=i)).card =
      (fiber A q).card := by
  symm
  apply card_bij (fun (p : ℕ × ℕ) _ => (k*p.1+i,k*p.2+r))
  · rintro ⟨a,b⟩ h
    obtain ⟨hab,eq⟩ := mem_filter.mp h
    have ⟨ha,hb⟩ := mem_product.mp hab
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(mem_block (by omega)).mpr ?_,
      (mem_block (by omega)).mpr ?_⟩,?_⟩,digit_mod hi a⟩
    · simpa only [digit_div hi] using ha
    · simpa only [digit_div hr] using hb
    · change k*a+i+(k*b+r)=k*q+(i+r)
      change a+b=q at eq
      rw [←eq,Nat.mul_add];omega
  · rintro ⟨a,b⟩ ha ⟨c,d⟩ hb h
    apply Prod.ext
    · simpa only [digit_div hi] using congrArg (fun p : ℕ × ℕ => p.1/k) h
    · simpa only [digit_div hr] using congrArg (fun p : ℕ × ℕ => p.2/k) h
  · rintro ⟨x,y⟩ h
    obtain ⟨hf,hx⟩ := mem_filter.mp h
    obtain ⟨m,eq⟩ := mem_filter.mp hf
    have ⟨mx,my⟩ := mem_product.mp m
    change x%k=i at hx
    change x+y=k*q+(i+r) at eq
    have ea := Nat.div_add_mod x k
    have eb := Nat.div_add_mod y k
    have yr := Nat.mod_lt y (by omega : 0<k)
    have packed : k*(x/k+y/k)+y%k=k*q+r := by rw [Nat.mul_add];omega
    have sum : x/k+y/k=q := by
      simpa only [digit_div yr,digit_div hr] using congrArg (· / k) packed
    have low : y%k=r := by
      simpa only [digit_mod yr,digit_mod hr] using congrArg (· % k) packed
    refine ⟨(x/k,y/k),mem_filter.mpr ⟨mem_product.mpr ⟨(mem_block (by omega)).mp mx,
      (mem_block (by omega)).mp my⟩,sum⟩,Prod.ext ?_ ?_⟩
    · simpa only [hx] using ea
    · simpa only [low] using eb

/-- Fixing the first low digit leaves one coarse sum fiber per admissible digit. -/
theorem block_fiber (A : Finset ℕ) {k : ℕ} (hk : 0<k) (z : ℕ) :
    (fiber (block A k) z).card =
      ∑ i ∈ range k, if i ≤ z then (fiber A ((z-i)/k)).card else 0 := by
  let F := fiber (block A k) z
  have partition := sum_card_fiberwise_eq_card_filter F (range k) (fun p => p.1%k)
  rw [filter_eq_self.mpr (fun p _ => mem_range.mpr (Nat.mod_lt _ hk))] at partition
  change F.card = _
  rw [←partition]
  apply sum_congr rfl
  intro i hi
  have ik := mem_range.mp hi
  split_ifs with iz
  · have e := Nat.div_add_mod (z-i) k
    have shape : k*((z-i)/k)+(i+(z-i)%k)=z := by omega
    simpa only [shape,F] using slice A ik (Nat.mod_lt (z-i) hk) ((z-i)/k)
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p h
    obtain ⟨hf,e⟩ := mem_filter.mp h
    have t := (mem_filter.mp hf).2
    have := Nat.mod_le p.1 k
    change p.1+p.2=z at t
    omega

theorem block_cap {A : Finset ℕ} {k g : ℕ} (hk : 0<k)
    (bound : ∀ z, (fiber A z).card ≤ g) (z : ℕ) :
    (fiber (block A k) z).card ≤ k*g := by
  rw [block_fiber A hk]
  calc _ ≤ ∑ _i ∈ range k, g := by
         apply sum_le_sum;intro i _;split_ifs <;> simp_all
       _ = k*g := by simp

/-- At the final low digit all coarse pairs contribute exactly `k` representations. -/
theorem block_peak_witness (A : Finset ℕ) {k : ℕ} (hk : 0<k) (q : ℕ) :
    (fiber (block A k) (k*q+(k-1))).card = k*(fiber A q).card := by
  rw [block_fiber A hk]
  calc _ = ∑ _i ∈ range k, (fiber A q).card := by
         apply sum_congr rfl;intro i hi
         have ik := mem_range.mp hi
         rw [if_pos (by omega),show k*q+(k-1)-i=k*q+(k-1-i) by omega,
           digit_div (by omega)]
       _ = _ := by simp

#print axioms fiber
#print axioms block
#print axioms mem_block
#print axioms card_block
#print axioms block_subset
#print axioms block_fiber
#print axioms block_cap
#print axioms block_peak_witness
end Green35Sidon
