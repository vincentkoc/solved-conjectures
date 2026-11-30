import CunninghamPrimePlaneLines

/-! An incidence-free rectangle of point and line sets has size at most the cube of the field size. -/
namespace CunninghamChain.OffsetIncidence
open Finset
open scoped Classical
noncomputable section

def loadAt {p : ℕ} (S : Finset (Plane p)) (l : Plane p) := ∑ u∈S,hit u l

theorem total_load {p : ℕ} [Fact p.Prime] (S : Finset (Plane p)) :
    ∑ l,loadAt S l=p*S.card := by
  unfold loadAt
  rw [sum_comm]
  simp [through_point,Nat.mul_comm]

theorem second_load {p : ℕ} [Fact p.Prime] (S : Finset (Plane p)) :
    ∑ l,loadAt S l^2 ≤ p*S.card+S.card^2 := by
  have row (l : Plane p) : loadAt S l^2=∑ u∈S,∑ v∈S,hit u l*hit v l := by
    simp only [loadAt,pow_two,sum_mul,mul_sum]
    exact sum_comm
  simp_rw [row]
  rw [sum_comm]
  calc
    _ = ∑ u∈S,∑ v∈S,∑ l,hit u l*hit v l := sum_congr rfl fun u _ => sum_comm
    _ ≤ ∑ u∈S,∑ v∈S,((if u=v then p else 0)+1) :=
      sum_le_sum fun u _ => sum_le_sum fun v _ => through_pair u v
    _ = _ := by
      rw [sum_congr rfl (g:=fun _ => p+S.card) (fun u hu => by simp [sum_add_distrib,hu])]
      simp [pow_two,Nat.mul_add,Nat.mul_comm]

theorem empty_line_bound {p : ℕ} [hp : Fact p.Prime] (S L : Finset (Plane p))
    (empty : ∀ l∈L, loadAt S l=0) : S.card*L.card≤p^3 := by
  classical
  let T := univ \ L
  have outside : ∑ l∈T,loadAt S l=∑ l,loadAt S l := by
    apply sum_subset (subset_univ _)
    intro l _ hl
    exact empty l (by simpa [T] using hl)
  have square : ∑ l∈T,loadAt S l^2≤∑ l,loadAt S l^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  have cs := sq_sum_le_card_mul_sum_sq (s:=T) (f:=loadAt S)
  rw [outside,total_load] at cs
  have card : T.card+L.card=p^2 := by
    dsimp [T]
    rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_prod,ZMod.card,pow_two]
  have bound := cs.trans (Nat.mul_le_mul_left _ (square.trans (second_load S)))
  by_cases pos : S.card=0
  · simp [pos]
  · have h := congrArg (fun b : ℕ => b*(p*S.card+S.card^2)) card
    by_contra! bad
    have hbad := Nat.mul_lt_mul_of_pos_right bad (Nat.pos_of_ne_zero pos)
    nlinarith only [bound,h,hbad,Nat.zero_le (L.card*p*S.card)]

#print axioms empty_line_bound
end
end CunninghamChain.OffsetIncidence
