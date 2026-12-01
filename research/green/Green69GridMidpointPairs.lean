import Green69GridAffineCapacity

/-! Exact ordered-pair count for coordinatewise integral midpoints in an integer box. -/
namespace Green69GridMidpointPairs
open Finset Green69GridAffineCapacity
abbrev Pair (m : ℕ) := {a : Fin m × Fin m // a.1.val%2=a.2.val%2}
abbrev Code (m r : ℕ) := Fin r → Pair m

def parities (m : ℕ) : Pair m ≃
    (Fin ((m+1)/2) × Fin ((m+1)/2)) ⊕ (Fin (m/2) × Fin (m/2)) where
  toFun a := if h : a.val.1.val%2=0 then
    .inl (⟨a.val.1.val/2,by have := a.val.1.isLt;omega⟩,⟨a.val.2.val/2,by have := a.val.2.isLt;omega⟩)
    else .inr (⟨a.val.1.val/2,by have := a.val.1.isLt;omega⟩,
      ⟨a.val.2.val/2,by have := a.val.2.isLt;have := a.2;omega⟩)
  invFun
    | .inl (a,b) => ⟨(⟨2*a.val,by omega⟩,⟨2*b.val,by omega⟩),by simp⟩
    | .inr (a,b) => ⟨(⟨2*a.val+1,by omega⟩,⟨2*b.val+1,by omega⟩),by simp⟩
  left_inv a := by
    obtain ⟨⟨x,y⟩,h⟩ := a
    change x.val%2=y.val%2 at h
    by_cases even : x.val%2=0
    · simp only [even,dif_pos]
      apply Subtype.ext;apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
    · simp only [even]
      apply Subtype.ext;apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv a := by
    rcases a with ⟨x,y⟩ | ⟨x,y⟩ <;> simp
    constructor <;> apply Fin.ext <;> dsimp <;> omega

theorem pair_count (m : ℕ) : Fintype.card (Pair m)=(m^2+1)/2 := by
  rw [Fintype.card_congr (parities m)]
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have choice : m=2*(m/2) ∨ m=2*(m/2)+1 := by omega
  rcases choice with h|h
  · have t : (m+1)/2=m/2 := by omega
    rw [t]
    have eqn : m^2=4*((m/2)*(m/2)) := by nlinarith only [congrArg (fun v : ℕ => v^2) h]
    omega
  · have t : (m+1)/2=m/2+1 := by omega
    rw [t]
    have eqn : m^2=4*((m/2)*(m/2))+4*(m/2)+1 := by nlinarith only [congrArg (fun v : ℕ => v^2) h]
    have expand : (m/2+1)*(m/2+1)=(m/2)*(m/2)+2*(m/2)+1 := by ring
    omega

def first {m r : ℕ} (c : Code m r) : Grid m r := fun i => (c i).val.1
def last {m r : ℕ} (c : Code m r) : Grid m r := fun i => (c i).val.2
def middle {m r : ℕ} (c : Code m r) : Grid m r := fun i =>
  ⟨((first c i).val+(last c i).val)/2,by have := (first c i).isLt;have := (last c i).isLt;omega⟩

theorem midpoint_lift {m r : ℕ} (c : Code m r) : (2:ℝ) • lift (middle c)=lift (first c)+lift (last c) := by
  funext j
  cases j with
  | none => norm_num [lift]
  | some i =>
    have h := (c i).2
    change (first c i).val%2=(last c i).val%2 at h
    change (2:ℝ)*(((middle c i).val:ℕ):ℝ)=((first c i).val:ℝ)+((last c i).val:ℝ)
    exact_mod_cast (show 2*(middle c i).val=(first c i).val+(last c i).val from by dsimp [middle];omega)

def diagonal {m r : ℕ} (x : Grid m r) : Code m r := fun i => ⟨(x i,x i),rfl⟩

theorem endpoints_injective {m r : ℕ} : Function.Injective (fun c : Code m r => (first c,last c)) := by
  intro c d h
  funext i
  apply Subtype.ext
  exact Prod.ext (congrFun (congrArg Prod.fst h) i) (congrFun (congrArg Prod.snd h) i)

def offDiagonal (m r : ℕ) : Finset (Code m r) := univ \ univ.image diagonal

theorem endpoints_ne {m r : ℕ} {c : Code m r} (hc : c∈offDiagonal m r) : first c ≠ last c := by
  intro eqn
  apply (mem_sdiff.mp hc).2
  apply mem_image.mpr
  refine ⟨first c,mem_univ _,endpoints_injective ?_⟩
  exact Prod.ext rfl eqn

theorem count (m r : ℕ) : (offDiagonal m r).card=((m^2+1)/2)^r-m^r := by
  unfold offDiagonal
  rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective]
  · simp [Code,Grid,pair_count]
  · intro x y eqn
    exact congrArg first eqn

#print axioms Green69GridMidpointPairs.Pair
#print axioms Green69GridMidpointPairs.Code
#print axioms Green69GridMidpointPairs.parities
#print axioms Green69GridMidpointPairs.pair_count
#print axioms Green69GridMidpointPairs.first
#print axioms Green69GridMidpointPairs.last
#print axioms Green69GridMidpointPairs.middle
#print axioms Green69GridMidpointPairs.midpoint_lift
#print axioms Green69GridMidpointPairs.diagonal
#print axioms Green69GridMidpointPairs.endpoints_injective
#print axioms Green69GridMidpointPairs.offDiagonal
#print axioms Green69GridMidpointPairs.endpoints_ne
#print axioms Green69GridMidpointPairs.count
end Green69GridMidpointPairs
