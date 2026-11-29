import Erdos478OrderedCollisionAccounting
import Erdos478WindowPairIncidence

/-! # The factorial collision energy on an arbitrary positive interval -/
namespace Erdos478.ModularDecoding
open Finset WindowAverage
noncomputable section

/-- The positive integer interval has length h, and K is the bucket width. -/
theorem local_bucket_pairs {p b h K : ℕ} (hp : p.Prime) (positive : 0<b)
    (fit : b+h≤p) (hK : 0<K) :
    let I := Ico b (b+h)
    let F := fun x : ℕ => (x.factorial%p,(x-b)/K)
    2*(repeats I F).card≤K^2 := by
  let I := Ico b (b+h)
  let F := fun x : ℕ => (x.factorial%p,(x-b)/K)
  let P := repeats I F
  let gap (e : ℕ × ℕ) := e.2-e.1
  have small (e : ℕ × ℕ) (he : e∈P) : gap e∈range K := by
    obtain ⟨⟨hi,hj⟩,lt,eq⟩ := (show (e.1∈I ∧ e.2∈I) ∧ e.1<e.2 ∧ F e.1=F e.2 by
      simpa only [P,repeats,mem_filter,mem_product] using he)
    have a := (mem_Ico.mp hi).1
    have c := (mem_Ico.mp hj).1
    have same : (e.1-b)/K=(e.2-b)/K := congrArg Prod.snd eq
    have v := Nat.div_add_mod (e.1-b) K
    have w := Nat.div_add_mod (e.2-b) K
    rw [←same] at w
    have r := Nat.mod_lt (e.2-b) hK
    apply mem_range.mpr
    dsimp [gap]
    omega
  have cap (d : ℕ) (_hd : d∈range K) : (P.filter (fun e => gap e=d)).card≤d := by
    by_cases dz : d=0
    · subst d
      have empty : P.filter (fun e => gap e=0)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨hp,eq⟩ := mem_filter.mp he
        have lt := (mem_filter.mp hp).2.1
        dsimp [gap] at eq
        omega
      simp [empty]
    have bound := equalStarts_card_le (H:=d) (r:=0) (s:=d) hp (by omega) le_rfl
    rw [Nat.sub_zero] at bound
    apply le_trans _ bound
    apply card_le_card_of_injOn Prod.fst
    · intro e he
      obtain ⟨he,eq⟩ := mem_filter.mp he
      obtain ⟨mem,lt,feq⟩ := mem_filter.mp he
      obtain ⟨a,c⟩ := mem_product.mp mem
      have lo := (mem_Ico.mp a).1
      have hi := (mem_Ico.mp c).2
      dsimp [gap] at eq
      have last : e.1+d=e.2 := by omega
      apply mem_filter.mpr
      refine ⟨mem_starts.mpr ⟨by omega,by omega⟩,?_⟩
      simp only [Nat.add_zero,last]
      exact congrArg Prod.fst feq
    · rintro ⟨i,j⟩ ha ⟨u,v⟩ hc eq
      obtain ⟨ha,ea⟩ := mem_filter.mp ha
      obtain ⟨hc,ec⟩ := mem_filter.mp hc
      have ij : i<j := (mem_filter.mp ha).2.1
      have uv : u<v := (mem_filter.mp hc).2.1
      change i=u at eq
      change j-i=d at ea
      change v-u=d at ec
      exact Prod.ext eq (by omega)
  change 2*P.card≤K^2
  rw [card_eq_sum_card_fiberwise small]
  have sum := sum_le_sum cap
  have formula := Finset.sum_range_id_mul_two K
  nlinarith [Nat.mul_le_mul_left 2 sum,Nat.sub_le K 1]

/-- Cauchy–Schwarz on consecutive buckets gives the classical three-halves energy bound. -/
theorem factorial_energy_buckets {p b h K : ℕ} (hp : p.Prime) (positive : 0<b)
    (fit : b+h≤p) (hK : 0<K) :
    (agreement (Ico b (b+h)) (fun x => x.factorial%p)).card≤(h/K+1)*(h+K^2) := by
  let I := Ico b (b+h)
  let f (n : ℕ) := n.factorial%p
  let g (n : ℕ) := (n-b)/K
  have label (x : ℕ) (hx : x∈I) : g x∈range (h/K+1) := by
    have hi := (mem_Ico.mp hx).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : x-b≤h)))
  have bound := bucket_energy I f g _ label
  have card : I.card=h := by simp [I,Nat.card_Ico]
  have small := local_bucket_pairs hp positive fit hK
  rw [card_range,agreement_count I (fun x => (f x,g x)),card] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left small _))

#print axioms local_bucket_pairs
#print axioms factorial_energy_buckets
end
end Erdos478.ModularDecoding
