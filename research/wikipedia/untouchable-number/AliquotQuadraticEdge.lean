import AliquotLargePreimages

/-! The quadratic edge of the inverse proper-divisor sum. -/
namespace UntouchableNumber.InverseEdge

private theorem difference_product {a h : ℕ} (hh : h ≤ a) :
    (a-h)*(a+h)+h^2 = a^2 := by
  have eq := Nat.sub_add_cancel hh
  nlinarith [congrArg (fun t : ℕ => t*(a+h)) eq]

theorem quadratic_edge {a n : ℕ} (ha : 2 ≤ a) (hi : (2*a+1)^3 < n^2) :
    aliquot n = 2*a+1 ↔
      ∃ h : ℕ, 0 < h ∧ h < a ∧ (a-h).Prime ∧ (a+h).Prime ∧ n+h^2 = a^2 := by
  constructor
  · intro eq
    obtain ⟨p,q,hp,hq,lt,prod,sum⟩ := large_preimage (by omega : 3 < 2*a+1)
      ⟨a,by ring⟩ eq hi
    have pa : p ≤ a := by omega
    have hl : a-(a-p)=p := by omega
    have hr : a+(a-p)=q := by omega
    refine ⟨a-p,by omega,by have := hp.pos; omega,by rwa [hl],by rwa [hr],?_⟩
    simpa only [hl,hr,← prod] using difference_product (a:=a) (h:=a-p) (Nat.sub_le _ _)
  · rintro ⟨h,pos,lt,hp,hq,eq⟩
    have prod := difference_product lt.le
    have en : n=(a-h)*(a+h) := by omega
    rw [en,prime_product_sum hp hq (by omega)]
    omega

theorem exact_layer {a h : ℕ} (ha : 2 ≤ a) (hh : 0 < h) (hlt : h < a)
    (hi : (2*a+1)^3 < (a^2-h^2)^2) :
    aliquot (a^2-h^2) = 2*a+1 ↔ (a-h).Prime ∧ (a+h).Prime := by
  rw [quadratic_edge ha hi]
  have hle := Nat.pow_le_pow_left hlt.le 2
  constructor
  · rintro ⟨j,_,_,left,right,eq⟩
    have squares : j^2=h^2 := by omega
    have same : j=h := le_antisymm ((pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp squares.le) ((pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp squares.ge)
    exact same ▸ ⟨left,right⟩
  · rintro ⟨left,right⟩
    exact ⟨h,hh,hlt,left,right,Nat.sub_add_cancel hle⟩

private theorem outer_large {a : ℕ} (ha : 10 ≤ a) :
    (2*a+1)^3 < (a^2-1)^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
  have eq : (10+k)^2-1=k^2+20*k+99 := by
    have ex : (10+k)^2 = k^2+20*k+100 := by ring
    omega
  rw [eq]
  ring_nf
  omega

theorem outer_bound {a n : ℕ} (ha : 10 ≤ a) (eq : aliquot n=2*a+1) : n ≤ a^2-1 := by
  by_contra! h
  have hi := (outer_large ha).trans_le (Nat.pow_le_pow_left h.le 2)
  obtain ⟨j,pos,_,_,_,num⟩ := (quadratic_edge (by omega) hi).mp eq
  have hp : 0 < j^2 := pow_pos pos 2
  omega

theorem outer_attained {a : ℕ} (ha : 10 ≤ a) :
    IsGreatest {n : ℕ | aliquot n=2*a+1} (a^2-1) ↔ (a-1).Prime ∧ (a+1).Prime := by
  have crit := exact_layer (by omega : 2 ≤ a) (by decide : 0 < 1) (by omega : 1 < a)
    (by simpa using outer_large ha)
  simp only [one_pow] at crit
  exact ⟨fun h => crit.mp h.1,fun h => ⟨crit.mpr h,fun _ eq => outer_bound ha eq⟩⟩

#print axioms UntouchableNumber.InverseEdge.quadratic_edge
#print axioms UntouchableNumber.InverseEdge.exact_layer
#print axioms UntouchableNumber.InverseEdge.outer_bound
#print axioms UntouchableNumber.InverseEdge.outer_attained

end UntouchableNumber.InverseEdge
