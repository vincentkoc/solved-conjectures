import Green35SidonCyclicFibres
import Green35SidonSubleadingPlanes
import Mathlib.NumberTheory.Bertrand

/-! Almost fully occupied cyclic Sidon budgets at moduli close to every target.
The free middle digit has square width. This lets a bounded range of slopes
realize one common cap using only Bertrand's postulate. -/
namespace Green35SidonCyclic
open Filter Finset Green33Multiplicity
open scoped Topology

private theorem primes_for_widths {L : ℕ} (hL : 0 < L) (P : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ p u : ℕ, p.Prime ∧ P≤p ∧ L≤u ∧ u≤2*L ∧
      (u*p)^2≤X ∧ X<((u+1)*p)^2 := by
  filter_upwards [eventually_ge_atTop ((2*L*(P+1))^2)] with X big
  let n := X.sqrt/(2*L)
  have lpos : 0 < 2*L := by omega
  have fit : 2*L*(P+1)≤X.sqrt := Nat.le_sqrt'.mpr big
  have np : P+1≤n := (Nat.le_div_iff_mul_le lpos).mpr (by simpa only [Nat.mul_comm (P+1)] using fit)
  obtain ⟨p,hp,larger,smaller⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have den := hp.pos
  let u := X.sqrt/p
  have lower : L≤u := by
    apply (Nat.le_div_iff_mul_le den).mpr
    have e : n*(2*L)≤X.sqrt := Nat.div_mul_le_self ..
    nlinarith only [Nat.mul_le_mul_left L smaller,e]
  have near := Nat.lt_mul_div_succ X.sqrt lpos
  have upper : u≤2*L := by
    have cut : X.sqrt<(2*L)*p := near.trans_le (Nat.mul_le_mul_left (2*L) larger)
    have := (Nat.div_lt_iff_lt_mul den).mpr cut
    exact this.le
  have reach : u*p≤X.sqrt := Nat.div_mul_le_self ..
  have beyond := Nat.lt_mul_div_succ X.sqrt den
  exact ⟨p,u,hp,by omega,lower,upper,(Nat.pow_le_pow_left reach 2).trans (Nat.sqrt_le' _),
    Nat.sqrt_lt'.mp (by simpa only [Nat.mul_comm p] using beyond)⟩

private theorem plane_budget {L : ℕ} (hL : 0 < L) :
    ∃ K : ℕ, ∀ k≥K, ∃ P : ℕ, ∀ p [Fact p.Prime], P≤p → ∃ A : Finset (ZMod p×ZMod p),
      A.card=1+k*(p-1) ∧ ∀ z,L*reps A z≤(L+1)*k^2 := by
  obtain ⟨K,planes⟩ := Green35SidonParabolas.subleading_planes (1/(L:ℝ)) (by positivity)
  refine ⟨max K 1,?_⟩
  intro k big
  obtain ⟨P,go⟩ := planes k (by omega)
  refine ⟨P,?_⟩
  intro p inst hp
  obtain ⟨A,sz,cap⟩ := go p hp
  refine ⟨A,sz,?_⟩
  intro z
  have hp1 : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
  have sq : Real.sqrt (k:ℝ)≤k := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr hp1)]⟩
  have den : (L:ℝ)≠0 := by positivity
  have bound := mul_le_mul_of_nonneg_left (cap z) (Nat.cast_nonneg (α:=ℝ) L)
  have eq : (L:ℝ)*(1/L*(k:ℝ)*Real.sqrt k)=(k:ℝ)*Real.sqrt k := by field_simp
  have rep : reps A z=(Green35SidonParabolas.ordered A z).card :=
    Green35SidonParabolas.ordered_pair_card A z
  rw [rep]
  exact_mod_cast (show (L:ℝ)*(Green35SidonParabolas.ordered A z).card≤((L:ℝ)+1)*k^2 by
    nlinarith only [bound,eq,mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg (α:=ℝ) k)])

private theorem width_cap {L Q u k g : ℕ} (hL : 0 < L) (lu : L≤u) (sk : u*k=L*Q)
    (cap : L*g≤(L+1)*k^2) : (u^2+1)*g≤((L+1)*Q)^2 := by
  have small : L*(u^2+1)≤(L+1)*u^2 := by nlinarith [Nat.mul_le_mul lu (show 1≤u by omega)]
  have bound := Nat.mul_le_mul small cap
  have tied := congrArg (fun z : ℕ => (L+1)^2*z^2) sk
  have scaled : L^2*((u^2+1)*g)≤L^2*((L+1)*Q)^2 := by nlinarith only [bound,tied]
  exact Nat.le_of_mul_le_mul_left scaled (by positivity)

private theorem width_mass {L Q u k p X M : ℕ} (hL : 0 < L) (lu : L≤u) (lp : L<p)
    (sk : u*k=L*Q) (size : M=(1+k*(p-1))*u^2) (high : X≤((u+1)*p)^2) :
    L^6*(((L+1)*Q)^2)*X ≤ (L+1)^6*M^2 := by
  have first : L*(u+1)≤(L+1)*u := by nlinarith only [lu]
  have second : L*p≤(L+1)*(p-1) := by
    have id := congrArg (L*·) (show p-1+1=p by omega)
    nlinarith only [id,lp]
  have e := Nat.mul_le_mul first second
  have e' := Nat.mul_le_mul_left ((L+1)*L*Q) e
  have same := congrArg (fun z : ℕ => (L+1)^3*u*(p-1)*z) sk
  have scale : L^3*((L+1)*Q)*((u+1)*p)≤(L+1)^3*M := by
    rw [size]; nlinarith only [e',same,Nat.zero_le ((L+1)^3*u^2)]
  have big := Nat.pow_le_pow_left scale 2
  nlinarith only [big,Nat.mul_le_mul_left (L^6*(((L+1)*Q)^2)) high]

/-- At one fixed ordered cap, moduli supporting nearly full Sidon density
approach every sufficiently large size budget from below. -/
theorem dense_moduli {L : ℕ} (hL : 0 < L) : ∃ H : ℕ, 0 < H ∧ ∀ᶠ X : ℕ in atTop,
    ∃ q : ℕ+, (q:ℕ)≤X ∧ L^2*X≤(L+1)^2*(q:ℕ) ∧ ∃ C : Finset (ZMod q),
      (∀ z,reps C z≤H) ∧ L^6*H*X≤(L+1)^6*C.card^2 := by
  classical
  obtain ⟨K,planes⟩ := plane_budget hL
  let F := (2*L).factorial
  let Q := F*(K+1)
  let k (u : ℕ) := L*(F/u)*(K+1)
  have family (u : ℕ) := planes (max K (k u)) (le_max_left ..)
  choose P plane using family
  let cut := max (L+1) ((range (2*L+1)).sup P)
  refine ⟨((L+1)*Q)^2,by dsimp [Q,F];positivity,?_⟩
  filter_upwards [primes_for_widths hL cut] with X data
  obtain ⟨p,u,prime,large,lo,hi,below,above⟩ := data
  let _ : Fact p.Prime := ⟨prime⟩
  have up : 0 < u := hL.trans_le lo
  have : NeZero (u^2) := ⟨by positivity⟩
  have dv : u∣F := Nat.dvd_factorial up hi
  have fm : F/u*u=F := Nat.div_mul_cancel dv
  have pos : 0 < F/u := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,zero_mul] at fm
    exact (Nat.factorial_pos (2*L)).ne' fm.symm
  have km : K≤k u := by
    have m : 1≤L*(F/u) := Nat.mul_pos hL pos
    have h := Nat.mul_le_mul_right (K+1) m
    dsimp [k];omega
  have tied : u*k u=L*Q := by dsimp [k,Q];nlinarith only [congrArg (fun z => L*z*(K+1)) fm]
  have pu : P u≤p := (le_sup (f:=P) (mem_range.mpr (by omega : u<2*L+1))).trans ((le_max_right ..).trans large)
  obtain ⟨A,count,cap⟩ := plane u p pu
  rw [max_eq_right km] at count cap
  let g := (L+1)*(k u)^2/L
  have point (z) : reps A z≤g := (Nat.le_div_iff_mul_le hL).mpr (by simpa [Nat.mul_comm (reps A z)] using cap z)
  let q : ℕ+ := ⟨p*u^2*p,by have := prime.pos;positivity⟩
  have modulus : (q:ℕ)=(u*p)^2 := by dsimp [q];ring
  have density : L^2*X≤(L+1)^2*(q:ℕ) := by
    have ratio : L*(u+1)≤(L+1)*u := by nlinarith only [lo]
    rw [modulus]
    nlinarith only [Nat.mul_le_mul_left (L^2) above.le,Nat.mul_le_mul_right (p^2) (Nat.pow_le_pow_left ratio 2)]
  refine ⟨q,modulus ▸ below,density,lift (u^2) A,?_,?_⟩
  · intro z
    apply (lift_cap A point z).trans
    exact width_cap hL lo tied (by simpa only [Nat.mul_comm L g] using Nat.div_mul_le_self ((L+1)*(k u)^2) L)
  · apply width_mass hL lo (lt_of_lt_of_le (by dsimp [cut];omega : L<cut) large) tied _ above.le
    exact (card_lift (s:=u^2) A).trans (congrArg (·*u^2) count)

#print axioms dense_moduli
end Green35SidonCyclic
