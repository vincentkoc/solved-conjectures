import CunninghamJonesPrimeLayerBudget

/-! The cost cutoff bounds the exceptional pairs in a finite parameter sample. -/
namespace CunninghamChain.JonesFactorCounting
open Finset
open scoped Classical
noncomputable section

def affordableDegrees (L : ℕ→ℕ) (k : ℕ) :=
  (range ((k+1)^2+1)).filter fun q => sufficientOrder L q ∧ orderCost L q≤k

def primeCostFailures (L : ℕ→ℕ) (k T : ℕ) :=
  (affordableDegrees L k).biUnion fun q => (exceptional q T).image (Prod.mk q)

theorem mem_affordableDegrees {L : ℕ→ℕ} {k q : ℕ} :
    q∈affordableDegrees L k ↔ sufficientOrder L q ∧ orderCost L q≤k := by
  constructor
  · intro h;exact (mem_filter.mp h).2
  rintro ⟨ok,le⟩
  have pos : 0<L q := by
    by_contra! z
    have bad := ok.2.2
    simp [Nat.eq_zero_of_le_zero z] at bad
    exact ok.1.ne_zero bad
  have su : q.sqrt+1≤k := (Nat.le_mul_of_pos_right _ pos).trans le
  have cap := (Nat.lt_succ_sqrt' q).le.trans (Nat.pow_le_pow_left (su.trans (Nat.le_succ k)) 2)
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le cap),ok,le⟩

theorem bounded_layer_count {q k : ℕ} (qp : 0 < q) (ql : q≤(k+1)^2)
    (factors : (localFactors q).card≤2+k) (T : ℕ) :
    (exceptional q T).card ≤ 96*(Nat.log 2 T+1)*(k+2)^6*2^k := by
  have deg : q+2≤(k+2)^2 := by
    rw [show (k+2)^2=(k+1)^2+(2*k+3) by ring];omega
  have deg' := (Nat.le_succ (q+1)).trans deg
  have ex := local_mask_count qp T
  let h := k+2
  let M := Nat.log 2 T+1
  have mh : 1≤M := Nat.le_add_left 1 _
  have hp : 0<h := by dsimp [h];omega
  have powp : 1≤2^k := Nat.one_le_pow _ _ (by decide)
  have first : 64*(q+2)^3 ≤ 64*M*h^6*2^k := by
    calc _ ≤ 64*(h^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left deg _)
         _ = 64*1*h^6*1 := by ring
         _ ≤ _ := by gcongr
  have cap : 2^(localFactors q).card≤4*2^k := by
    exact (Nat.pow_le_pow_right (by decide) factors).trans_eq (by rw [pow_add];norm_num)
  have second : M*(8*(q+1))*(q+2)*2^(localFactors q).card ≤ 32*M*h^6*2^k := by
    calc _ ≤ M*(8*h^2)*h^2*(4*2^k) := by gcongr
         _ = 32*M*h^4*2^k := by ring
         _ ≤ _ := by gcongr;omega
  exact ex.trans ((Nat.add_le_add first second).trans_eq (by ring))

theorem one_affordable_count {L : ℕ→ℕ} {q k : ℕ} (ok : q∈affordableDegrees L k) (T : ℕ) :
    (exceptional q T).card ≤ 96*(Nat.log 2 T+1)*(k+2)^6*2^k := by
  obtain ⟨ord,fee⟩ := mem_affordableDegrees.mp ok
  exact bounded_layer_count ord.1.pos (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ok).1))
    ((sufficient_layer_bound ord).trans (Nat.add_le_add_left fee 2)) T

theorem prime_cost_packing (L : ℕ→ℕ) (k T : ℕ) :
    (primeCostFailures L k T).card ≤ 96*(Nat.log 2 T+1)*(k+2)^8*2^k := by
  let S := affordableDegrees L k
  let C := 96*(Nat.log 2 T+1)*(k+2)^6*2^k
  have rows (q) (h : q∈S) : ((exceptional q T).image (Prod.mk q)).card≤C :=
    card_image_le.trans (one_affordable_count h T)
  have b := (card_biUnion_le (s:=S) (t:=fun q => (exceptional q T).image (Prod.mk q))).trans
    (sum_le_sum fun q h => rows q h)
  have ns : S.card≤(k+2)^2 := by
    have b := card_filter_le (range ((k+1)^2+1)) (fun q => sufficientOrder L q ∧ orderCost L q≤k)
    rw [card_range] at b
    change (affordableDegrees L k).card≤_
    apply b.trans
    rw [show (k+2)^2=(k+1)^2+(2*k+3) by ring];omega
  rw [sum_const,nsmul_eq_mul] at b
  exact b.trans ((Nat.mul_le_mul_right C ns).trans_eq (by dsimp [C];ring))

#print axioms prime_cost_packing
end
end CunninghamChain.JonesFactorCounting
