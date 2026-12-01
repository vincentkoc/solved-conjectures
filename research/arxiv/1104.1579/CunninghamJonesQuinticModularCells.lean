import CunninghamJonesQuinticFactorDegrees

/-! Seven finite-field tests cover the odd Jones exponents up to the
effective cutoff. Each certified cell excludes both linear and quadratic
factors of the sextic. -/
namespace CunninghamChain.QuinticRunge

def localCoeffs {K : Type*} [CommRing K] (m : K) : List K :=
  resolventData.map (horner (fun n : ℤ => (n:K)) m)

def Cell {p : ℕ} (r : ZMod p) : Prop :=
  (∀ a : ZMod p,horner id a (localCoeffs r)≠0) ∧
    ∀ u v : ZMod p,quadPair u v (localCoeffs r)≠(0,0)

instance {p : ℕ} [NeZero p] (r : ZMod p) : Decidable (Cell r) := by
  unfold Cell
  infer_instance

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem cells23 : Cell (5 : ZMod 23) ∧ Cell (6 : ZMod 23) ∧ Cell (9 : ZMod 23) ∧ Cell (11 : ZMod 23) ∧ Cell (18 : ZMod 23) ∧ Cell (19 : ZMod 23) ∧ Cell (20 : ZMod 23) ∧ Cell (22 : ZMod 23) := by decide +kernel

theorem cells17 : Cell (2 : ZMod 17) ∧ Cell (5 : ZMod 17) := by decide +kernel

theorem cells13 : Cell (6 : ZMod 13) ∧ Cell (8 : ZMod 13) := by decide +kernel

theorem cells37 : Cell (4 : ZMod 37) ∧ Cell (34 : ZMod 37) := by decide +kernel

theorem cells41 : Cell (6 : ZMod 41) ∧ Cell (13 : ZMod 41) ∧ Cell (34 : ZMod 41) := by decide +kernel

theorem cells59 : Cell (9 : ZMod 59) ∧ Cell (17 : ZMod 59) := by decide +kernel

theorem cells61 : Cell (12 : ZMod 61) := by decide +kernel

def HasCell (m : ℕ) : Prop :=
  m%23∈([5,6,9,11,18,19,20,22] : List ℕ) ∨
  m%17∈([2,5] : List ℕ) ∨
  m%13∈([6,8] : List ℕ) ∨
  m%37∈([4,34] : List ℕ) ∨
  m%41∈([6,13,34] : List ℕ) ∨
  m%59∈([9,17] : List ℕ) ∨
  m%61∈([12] : List ℕ)

instance (m : ℕ) : Decidable (HasCell m) := by unfold HasCell;infer_instance

theorem exponent_cover : ∀ u : Fin 565,HasCell (2*((2^(2*u.val+1)+1)/3)) := by decide +kernel

theorem certified_reduction {m : ℕ} (h : HasCell m) :
    ∃ p : ℕ,p.Prime ∧ Cell (m : ZMod p) := by
  rcases h with h23|h17|h13|h37|h41|h59|h61
  · refine ⟨23,by decide,?_⟩
    have cert := cells23
    rcases cert with ⟨s5,s6,s9,s11,s18,s19,s20,s22⟩
    have eq : (m:ZMod 23)=((m%23:ℕ):ZMod 23) := by simp
    rw [eq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h23
    rcases h23 with h|h|h|h|h|h|h|h <;> rw [h] <;> assumption
  · refine ⟨17,by decide,?_⟩
    have cert := cells17
    rcases cert with ⟨s2,s5⟩
    have eq : (m:ZMod 17)=((m%17:ℕ):ZMod 17) := by simp
    rw [eq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h17
    rcases h17 with h|h <;> rw [h] <;> assumption
  · refine ⟨13,by decide,?_⟩
    have cert := cells13
    rcases cert with ⟨s6,s8⟩
    have eq : (m:ZMod 13)=((m%13:ℕ):ZMod 13) := by simp
    rw [eq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h13
    rcases h13 with h|h <;> rw [h] <;> assumption
  · refine ⟨37,by decide,?_⟩
    have cert := cells37
    rcases cert with ⟨s4,s34⟩
    have eq : (m:ZMod 37)=((m%37:ℕ):ZMod 37) := by simp
    rw [eq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h37
    rcases h37 with h|h <;> rw [h] <;> assumption
  · refine ⟨41,by decide,?_⟩
    have cert := cells41
    rcases cert with ⟨s6,s13,s34⟩
    have eq : (m:ZMod 41)=((m%41:ℕ):ZMod 41) := by simp
    rw [eq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h41
    rcases h41 with h|h|h <;> rw [h] <;> assumption
  · refine ⟨59,by decide,?_⟩
    have cert := cells59
    rcases cert with ⟨s9,s17⟩
    have eq : (m:ZMod 59)=((m%59:ℕ):ZMod 59) := by simp
    rw [eq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h59
    rcases h59 with h|h <;> rw [h] <;> assumption
  · refine ⟨61,by decide,?_⟩
    have cert := cells61
    have eq : (m:ZMod 61)=((m%61:ℕ):ZMod 61) := by simp
    rw [eq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h61
    rw [h61];exact cert

#print axioms exponent_cover
#print axioms certified_reduction
end CunninghamChain.QuinticRunge
