import Mathlib.Tactic
import Mathlib.Algebra.Ring.Periodic

/-! # Companion shifts over abelian groups

The recurrence `u(n+b) = u(n+1) + u(n)` realizes a reversible shift on
`b` group coordinates.  On two consecutive block lengths, collisions between
small shift powers have trivial kernel. -/

namespace Green33CompanionTrajectories

variable {G : Type*} [AddCommGroup G]

/-- Sequences satisfying the companion recurrence of order `b`. -/
def trajectories (G : Type*) [AddCommGroup G] (b : ℕ) : AddSubgroup (ℕ → G) where
  carrier := {u | ∀ n, u (n+b) = u (n+1) + u n}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg n; change f (n+b) + g (n+b) = _; rw [hf n, hg n]; simp; abel
  neg_mem' := by intro f hf n; change -(f (n+b)) = _; rw [hf n]; simp [add_comm]

private def extend (b : ℕ) (hb : 2 ≤ b) (a : Fin b → G) (n : ℕ) : G :=
  if h : n < b then a ⟨n,h⟩ else
    extend b hb a (n-b+1) + extend b hb a (n-b)
termination_by n
decreasing_by all_goals omega

private lemma extend_rec {b : ℕ} (hb : 2 ≤ b) (a : Fin b → G) (n : ℕ) :
    extend b hb a (n+b) = extend b hb a (n+1) + extend b hb a n := by
  rw [extend]; simp

/-- The first `b` terms identify trajectories with the Cartesian power. -/
def window {b : ℕ} (hb : 2 ≤ b) : trajectories G b ≃+ (Fin b → G) where
  toFun u i := u.val i
  map_add' _ _ := rfl
  invFun a := ⟨extend b hb a,extend_rec hb a⟩
  right_inv a := by funext i; change extend b hb a i = _; rw [extend]; simp
  left_inv u := by
    apply Subtype.ext
    funext n
    change extend b hb (fun i => u.val i) n = u.val n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [extend]
      split_ifs with hn
      · rfl
      · rw [ih _ (by omega), ih _ (by omega)]
        simpa [Nat.sub_add_cancel (by omega : b ≤ n)] using (u.2 (n-b)).symm

/-- Left translation by `i` terms. -/
def shift (b i : ℕ) : trajectories G b →+ trajectories G b where
  toFun u := ⟨fun n => u.val (i+n), fun n => by
    simpa only [Nat.add_assoc] using u.2 (i+n)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma shift_injective {b : ℕ} (hb : 2 ≤ b) (i : ℕ) :
    Function.Injective (shift (G := G) b i) := by
  have h1 : Function.Injective (shift (G := G) b 1) := by
    intro x y h
    have ht (n : ℕ) : x.val (1+n) = y.val (1+n) := congrArg (fun z : trajectories G b => z.val n) h
    apply Subtype.ext
    funext n
    cases n with
    | zero =>
      have xb := x.2 0
      have yb := y.2 0
      have eqb := ht (b-1)
      have eq1 := ht 0
      simp only [zero_add] at xb yb
      rw [show 1+(b-1)=b by omega] at eqb
      simp only [Nat.add_zero] at eq1
      exact add_left_cancel (xb.symm.trans (eqb.trans (yb.trans (congrArg (· + y.val 0) eq1.symm))))
    | succ n => simpa only [Nat.one_add] using ht n
  induction i with
  | zero =>
    intro x y h
    apply Subtype.ext
    funext n
    simpa [shift] using congrArg (fun z : trajectories G b => z.val n) h
  | succ i ih =>
    intro x y h
    apply ih
    apply h1
    apply Subtype.ext
    funext n
    change x.val (i+(1+n)) = y.val (i+(1+n))
    simpa [shift, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      congrArg (fun z : trajectories G b => z.val n) h

/-- If two powers separated by a divisor of `L` agree on a trajectory in a
block of length `L` or `L+1`, that trajectory is zero. -/
theorem no_collision {L b i j : ℕ} (hb : 2 ≤ b) (hlen : b = L ∨ b = L+1)
    (hij : i < j) (hd : j-i ∣ L) (u : trajectories G b)
    (he : shift b i u = shift b j u) : u = 0 := by
  let v := shift b i u
  have hp : Function.Periodic v.val (j-i) := by
    intro n
    change u.val (i+(n+(j-i))) = u.val (i+n)
    rw [show i+(n+(j-i)) = j+n by omega]
    exact (congrArg (fun z : trajectories G b => z.val n) he).symm
  obtain ⟨c,hc⟩ := hd
  have hL : Function.Periodic v.val L := by
    rw [hc, Nat.mul_comm]; simpa using hp.nsmul c
  have hz : v = 0 := by
    rcases hlen with hbL | hbL
    · apply shift_injective hb 1
      apply Subtype.ext
      funext n
      have hr := v.2 n
      rw [show n+b = n+L by omega, hL n] at hr
      change v.val (1+n) = 0
      rw [Nat.one_add]
      exact add_right_cancel (hr.symm.trans (zero_add _).symm)
    · apply Subtype.ext
      funext n
      have hr := v.2 n
      rw [show n+b = (n+1)+L by omega,hL (n+1)] at hr
      exact add_left_cancel (hr.symm.trans (add_zero _).symm)
  exact shift_injective hb i (by simpa [v] using hz)

#print axioms Green33CompanionTrajectories.trajectories
#print axioms Green33CompanionTrajectories.window
#print axioms Green33CompanionTrajectories.shift
#print axioms Green33CompanionTrajectories.shift_injective
#print axioms Green33CompanionTrajectories.no_collision

end Green33CompanionTrajectories
