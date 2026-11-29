import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
/-! A finite decoding estimate for sparse additive constraints. -/
open Finset
open scoped BigOperators
namespace Green33LiftRecovery
variable {V C G : Type*} [DecidableEq V] [AddCommGroup G] [Fintype G] [DecidableEq G]

def available (rows : Finset C) (support : C → Finset V) (sample : Finset V) (a : V) : Finset C :=
  rows.filter fun c => a∈support c ∧ (support c).erase a ⊆ sample

def prediction (support : C → Finset V) (target : C → G) (a : V) (f : V → G) (c : C) : G :=
  target c - ∑ b ∈ (support c).erase a, f b

noncomputable def plurality (R : Finset C) (g : C → G) : G :=
  (exists_max_image (univ : Finset G) (fun z => (R.filter fun c => g c=z).card) univ_nonempty).choose

theorem plurality_loss (R : Finset C) (g : C → G) (v : G) (different : plurality R g≠v) :
    R.card ≤ 2*(R.filter fun c => g c≠v).card := by
  have top := (exists_max_image (univ : Finset G) (fun z => (R.filter fun c => g c=z).card) univ_nonempty).choose_spec.2 v (mem_univ _)
  change (R.filter fun c => g c=v).card ≤ (R.filter fun c => g c=plurality R g).card at top
  have sub : (R.filter fun c => g c=plurality R g) ⊆ R.filter fun c => g c≠v := by
    intro c hc
    obtain ⟨hc,h⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hc,h ▸ different⟩
  have part := card_filter_add_card_filter_not (s:=R) (p:=fun c => g c=v)
  change (R.filter fun c => g c=v).card + (R.filter fun c => g c≠v).card=R.card at part
  have := card_le_card sub
  omega

omit [Fintype G] [DecidableEq G] in
theorem prediction_eq_iff (support : C → Finset V) (target : C → G) (a : V) (f : V → G)
    (c : C) (used : a∈support c) : prediction support target a f c=f a ↔
      ∑ b ∈ support c,f b=target c := by
  rw [prediction,sub_eq_iff_eq_add,←add_sum_erase _ _ used,eq_comm]

noncomputable def decode (rows : Finset C) (support : C → Finset V) (target : C → G)
    (sample : Finset V) (f : V → G) (a : V) :=
  plurality (available rows support sample a) (prediction support target a f)

theorem decode_eq (rows : Finset C) (support : C → Finset V) (target : C → G)
    (sample : Finset V) {f g : V → G} (same : ∀ a∈sample, f a=g a) (a : V) :
    decode rows support target sample f a=decode rows support target sample g a := by
  classical
  let R := available rows support sample a
  have eq (c : C) (hc : c∈R) : prediction support target a f c=prediction support target a g c := by
    exact congrArg (fun z => target c-z) (sum_congr rfl fun b hb => same b ((mem_filter.mp hc).2.2 hb))
  have counts : (fun z => (R.filter fun c => prediction support target a f c=z).card) =
      (fun z => (R.filter fun c => prediction support target a g c=z).card) := by
    funext z
    exact congrArg card (filter_congr fun c hc => by rw [eq c hc])
  exact congrArg (fun score : G → ℕ => (exists_max_image (univ : Finset G) score univ_nonempty).choose) counts

/-- Each wrongly decoded, well-read coordinate uses at least half its
readable checks in the violated set, while each check has at most r labels. -/
theorem decoding_error_bound (rows : Finset C) (labels sample : Finset V) (support : C → Finset V)
    (target : C → G) (f : V → G) (r L : ℕ) (weight : ∀ c∈rows,(support c).card ≤ r) :
    (labels.filter fun a => L ≤ (available rows support sample a).card ∧
      decode rows support target sample f a≠f a).card*L ≤
      2*(rows.filter fun c => ∑ b ∈ support c,f b ≠ target c).card*r := by
  classical
  let F := labels.filter fun a => L ≤ (available rows support sample a).card ∧ decode rows support target sample f a≠f a
  let E := rows.filter fun c => ∑ b ∈ support c, f b ≠target c
  let adj (a : V) (c : C) : Prop := a∈support c
  have lower (a : V) (ha : a∈F) : L ≤ 2*(E.bipartiteAbove adj a).card := by
    obtain ⟨_,hl,hd⟩ := mem_filter.mp ha
    have h := plurality_loss _ _ _ hd
    apply hl.trans (h.trans (Nat.mul_le_mul_left _ (card_le_card ?_)))
    intro c hc
    obtain ⟨hr,wrong⟩ := mem_filter.mp hc
    obtain ⟨hc,use,_⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc,fun ok => wrong ((prediction_eq_iff _ _ _ _ _ use).mpr ok)⟩,use⟩
  have upper (c : C) (hc : c∈E) : (F.bipartiteBelow adj c).card ≤ r := by
    apply (card_le_card ?_).trans (weight c (mem_filter.mp hc).1)
    exact fun a ha => (mem_filter.mp ha).2
  calc
    F.card*L = ∑ _ ∈ F, L := by simp
    _ ≤ ∑ a ∈ F, 2*(E.bipartiteAbove adj a).card := sum_le_sum lower
    _ = 2*∑ c ∈ E, (F.bipartiteBelow adj c).card := by rw [←mul_sum,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    _ ≤ 2*(E.card*r) := Nat.mul_le_mul_left _ (by simpa using sum_le_sum upper)
    _ = _ := by rw [Nat.mul_assoc]

#print axioms decoding_error_bound
#print axioms plurality_loss
#print axioms prediction_eq_iff
#print axioms decode_eq
end Green33LiftRecovery
