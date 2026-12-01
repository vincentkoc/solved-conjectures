import Green1OddTowerCardinalities

/-! Finite witnesses to failure of alternating phases on fixed odd towers. -/

open Finset Green1OddTowerCardinalities

namespace Green1PhasePrefixObstruction

def active (B p : Finset ℕ) (i : ℕ) : Finset ℕ := if i%2=0 then p else B\p

def phases (B p : Finset ℕ) : Set ℕ := {x | ∃ i b, b ∈ active B p i ∧ b*2^i=x}

def prefixSet (B p : Finset ℕ) (H : ℕ) : Set ℕ :=
  {x | ∃ i < H, ∃ b ∈ active B p i, b*2^i=x}

theorem prefix_mono {B p : Finset ℕ} {h H : ℕ} (hh : h≤H) : prefixSet B p h ⊆ prefixSet B p H := by
  rintro x ⟨i,hi,b,hb,rfl⟩
  exact ⟨i,by omega,b,hb,rfl⟩

theorem free_sub {A B : Set ℕ} (h : A ⊆ B) (hf : IsSumFree B) : IsSumFree A := by
  rw [isSumFree_iff] at hf ⊢
  exact fun x hx y hy hxy => hf x (h hx) y (h hy) (h hxy)

theorem finite_obstruction {B p : Finset ℕ} (hh : ¬IsSumFree (phases B p)) :
    ∃ H, ¬IsSumFree (prefixSet B p H) := by
  rw [isSumFree_iff] at hh
  push Not at hh
  obtain ⟨x,⟨i,a,ha,ea⟩,y,⟨j,b,hb,eb⟩,k,c,hc,ec⟩ := hh
  refine ⟨i+j+k+1,fun hf => ?_⟩
  exact isSumFree_iff.mp hf x ⟨i,by omega,a,ha,ea⟩ y ⟨j,by omega,b,hb,eb⟩ ⟨k,by omega,c,hc,ec⟩

theorem uniform_obstruction (B : Finset ℕ) (bad : ∀ p ⊆ B, ¬IsSumFree (phases B p)) :
    ∃ H > 0, ∀ p ⊆ B, ¬IsSumFree (prefixSet B p H) := by
  classical
  let q (p : Finset ℕ) := if h : p⊆B then (finite_obstruction (bad p h)).choose else 0
  let H := B.powerset.sup q+1
  refine ⟨H,by dsimp [H]; omega,?_⟩
  intro p hp hf
  have hle : q p ≤ H := Nat.le_succ_of_le (le_sup (mem_powerset.mpr hp))
  have hsmall : ¬IsSumFree (prefixSet B p (q p)) := by simpa [q,hp] using (finite_obstruction (bad p hp)).choose_spec
  exact hsmall (free_sub (prefix_mono hle) hf)

theorem active_step {B p : Finset ℕ} (hp : p⊆B) (i : ℕ) :
    active B p (i+1)=B\active B p i := by
  by_cases e : i%2=0
  · simp [active,e,show (i+1)%2≠0 by omega]
  · simp only [active,show (i+1)%2=0 by omega,if_true,if_neg e]
    exact (Finset.sdiff_sdiff_eq_self hp).symm

theorem prefix_free_of_full {B S : Finset ℕ} (hf : IsSumFree (S:Set ℕ)) (t H : ℕ)
    (full : ∀ j < H, (layer B S (t+j)).card+(layer B S (t+j+1)).card=B.card) :
    IsSumFree (prefixSet B (layer B S t) H) := by
  let p := layer B S t
  have agree (i : ℕ) (hi : i≤H) : active B p i=layer B S (t+i) := by
    induction i with
    | zero => simp [active,p]
    | succ i ih =>
      rw [active_step (layer_sub ..),ih (by omega)]
      exact (saturated hf (t+i) (full i (by omega))).symm
  have sc {x} (hx : x ∈ prefixSet B p H) : x*2^t ∈ S := by
    obtain ⟨i,hi,b,hb,rfl⟩ := hx
    rw [agree i (by omega)] at hb
    have h := (mem_filter.mp hb).2
    simpa only [pow_add,Nat.mul_assoc,Nat.mul_comm (2^t) (2^i)] using h
  rw [isSumFree_iff]
  intro x hx y hy hh
  apply isSumFree_iff.mp hf _ (sc hx) _ (sc hy)
  change x*2^t+y*2^t ∈ S
  rw [← Nat.add_mul]
  exact sc hh

end Green1PhasePrefixObstruction
