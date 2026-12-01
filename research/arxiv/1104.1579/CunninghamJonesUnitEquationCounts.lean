import CunninghamJonesPaperUnitReduction

/-! Counting exceptional parameters from fixed systems of normalized unit equations. -/
namespace CunninghamChain.JonesUnitEquations
open Finset Polynomial
open scoped Polynomial Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

def fixedSample (j d : ℕ) : Finset (Node j) :=
  if h : 0<j ∧ d<j then sample h.1 d h.2 else ∅

def decode {j : ℕ} (u : Finset (Node j)) (v : Node j→Tower j) : ℤ[X] :=
  if h : ∃ A : ℤ[X], A.natDegree<j ∧ ∀ i∈u,v i=value A i then h.choose else 0

theorem decode_eq {j : ℕ} (hj : 0<j) {u : Finset (Node j)} (hu : u.Nonempty)
    {v : Node j→Tower j} {A : ℤ[X]} (d : A.natDegree<j) (a : ∀ i∈u,v i=value A i) :
    decode u v=A := by
  have h : ∃ B : ℤ[X], B.natDegree<j ∧ ∀ i∈u,v i=value B i := ⟨A,d,a⟩
  rw [decode,dif_pos h]
  exact unique_decoding hj hu h.choose_spec.1 d h.choose_spec.2 a

theorem count_from_equations {j C : ℕ} (hj : 0<j)
    (sols : ∀ d : ℕ, ∀ u : Finset (Node j), Finset (Node j→Tower j))
    (cover : ∀ d<j,∀ u⊆fixedSample j d,u.Nonempty →
      ∀ v,equation (fixedSample j d) u v → v∈sols d u)
    (size : ∀ d<j,∀ u⊆fixedSample j d,(sols d u).card≤C) :
    (exceptions j).Finite ∧ (exceptions j).ncard≤j*2^j*C := by
  let bank := fun d u => (sols d u).image (fun v=>exponentOf (decode u v) j)
  let byDegree := fun d => (fixedSample j d).powerset.biUnion (bank d)
  let all := (range j).biUnion byDegree
  have inc : exceptions j⊆(all : Set ℕ) := by
    rw [exact_decoding hj]
    rintro _ ⟨A,⟨⟨_,_,_,_,hd,u,us,un,v,eq,a⟩,_⟩,rfl⟩
    have fs : fixedSample j A.natDegree=sample hj A.natDegree hd := dif_pos ⟨hj,hd⟩
    rw [←fs] at us eq
    have hit := cover A.natDegree hd u us un v eq
    exact mem_biUnion.mpr ⟨_,mem_range.mpr hd,mem_biUnion.mpr ⟨u,mem_powerset.mpr us,
      mem_image.mpr ⟨v,hit,by rw [decode_eq hj un hd a]⟩⟩⟩
  refine ⟨all.finite_toSet.subset inc,(Set.ncard_le_ncard inc all.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  calc
    all.card ≤ ∑ d∈range j,(byDegree d).card := card_biUnion_le
    _ ≤ ∑ _d∈range j,2^j*C := by
      apply sum_le_sum
      intro d hd
      have lt:=mem_range.mp hd
      have sc : (fixedSample j d).card=d+1 := by
        rw [fixedSample,dif_pos ⟨hj,lt⟩,sample_size]
      calc
        (byDegree d).card ≤ ∑ u∈(fixedSample j d).powerset,(bank d u).card := card_biUnion_le
        _ ≤ ∑ _u∈(fixedSample j d).powerset,C := sum_le_sum fun u hu =>
          card_image_le.trans (size d lt u (mem_powerset.mp hu))
        _ ≤ 2^j*C := by
          simp only [sum_const,nsmul_eq_mul,card_powerset,sc]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) lt)
    _ = j*2^j*C := by simp [Nat.mul_assoc]

#print axioms count_from_equations
end
end CunninghamChain.JonesUnitEquations
