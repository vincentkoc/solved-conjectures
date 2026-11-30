import DiophantineDistinctBranches

/-! # A finite enumeration of all third entries up to a cutoff -/

namespace DiophantineTuple.RegularDescent

open Finset

theorem depth_bound {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (e k : ℕ) :
    2^k ≤ (regularExtension a b)^[k] e + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let x := (regularExtension a b)^[k] e
    have hg := regular_growth (b:=b) (c:=x) ha
    have ht : 2 ≤ 4*a*b := by
      have hb := ha.trans_le hab
      calc
        2 ≤ 4*1*1 := by decide
        _ ≤ 4*a*b := by gcongr <;> omega
    have h2 := Nat.mul_le_mul_right x ht
    rw [Function.iterate_succ_apply',pow_succ]
    change 2^k*2 ≤ regularExtension a b x+1
    change 2^k ≤ x+1 at ih
    omega

open scoped Classical in
noncomputable def seeds (a b : ℕ) := (range (b+1)).filter (Compatible a b)

open scoped Classical in
noncomputable def entries (a b N : ℕ) := (range N).filter (Compatible a b)

/-- Exact enumeration from bounded seeds and bounded depth, including zero and small entries. -/
theorem enumeration {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hr : IsSquare (a*b+1)) (N : ℕ) :
    entries a b N = (((seeds a b ×ˢ range (Nat.log 2 N+1)).image
      fun z : ℕ × ℕ => (regularExtension a b)^[z.2] z.1).filter (· < N)) := by
  classical
  ext c
  simp only [entries,mem_filter,mem_range]
  constructor
  · rintro ⟨hc,hcomp⟩
    obtain ⟨e,he,hec,k,hk⟩ := (orbit_iff ha hab hr c).mp hcomp
    have hpow := depth_bound ha hab e k
    rw [hk] at hpow
    have hlog := Nat.le_log_of_pow_le (b:=2) (by decide) (hpow.trans (by omega : c+1 ≤ N))
    exact ⟨mem_image.mpr ⟨(e,k),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hec⟩,mem_range.mpr (by omega)⟩,hk⟩,hc⟩
  · rintro ⟨hm,hc⟩
    obtain ⟨⟨e,k⟩,hz,hk⟩ := mem_image.mp hm
    obtain ⟨he,_⟩ := mem_product.mp hz
    obtain ⟨he',hce⟩ := mem_filter.mp (show e ∈ seeds a b from he)
    exact ⟨hc,(orbit_iff ha hab hr c).mpr ⟨e,by have := mem_range.mp he'; omega,hce,k,hk⟩⟩

theorem entry_count {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hr : IsSquare (a*b+1)) (N : ℕ) :
    (entries a b N).card ≤ (seeds a b).card * (Nat.log 2 N+1) := by
  classical
  rw [enumeration ha hab hr]
  exact (card_filter_le _ _).trans (card_image_le.trans (by simp))

end DiophantineTuple.RegularDescent
#print axioms DiophantineTuple.RegularDescent.depth_bound
#print axioms DiophantineTuple.RegularDescent.enumeration
#print axioms DiophantineTuple.RegularDescent.entry_count
