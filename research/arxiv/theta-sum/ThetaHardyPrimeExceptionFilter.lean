import ThetaHardyMovingCharge

/-! A prime filter preserving an X/log² X bound when composing asymptotic statements. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyPrimeExceptionFilter
open ThetaPrimeDensity

def thin (P : ℕ → Prop) := ∃ C : ℝ,0<C ∧ ∀ X : ℕ,2≤X → ((primeSet P X).card:ℝ)≤C*X/(log X)^2

lemma mem {P : ℕ → Prop} {n X : ℕ} : n∈primeSet P X ↔ n≤X ∧ n.Prime ∧ P n := by
  classical
  simp only [primeSet,mem_filter,Nat.mem_primesLE,and_assoc]

lemma mono {P Q : ℕ → Prop} (h : thin Q) (pq : ∀ n,n.Prime → P n → Q n) : thin P := by
  obtain ⟨C,c,b⟩ := h
  refine ⟨C,c,fun X x => le_trans ?_ (b X x)⟩
  exact_mod_cast card_le_card (show primeSet P X⊆primeSet Q X from fun n m =>
    mem.mpr ⟨(mem.mp m).1,(mem.mp m).2.1,pq n (mem.mp m).2.1 (mem.mp m).2.2⟩)

lemma union {P Q : ℕ → Prop} (p : thin P) (q : thin Q) : thin (fun n => P n ∨ Q n) := by
  obtain ⟨A,a,u⟩ := p
  obtain ⟨B,b,v⟩ := q
  refine ⟨A+B,add_pos a b,?_⟩
  intro X x
  have sub : primeSet (fun n => P n ∨ Q n) X ⊆ primeSet P X ∪ primeSet Q X := by
    intro n h
    obtain ⟨le,pr,left|right⟩ := mem.mp h
    · exact mem_union_left _ (mem.mpr ⟨le,pr,left⟩)
    · exact mem_union_right _ (mem.mpr ⟨le,pr,right⟩)
  have c := (card_le_card sub).trans (card_union_le ..)
  rw [add_mul,add_div]
  exact (show ((primeSet (fun n => P n ∨ Q n) X).card:ℝ)≤(primeSet P X).card+(primeSet Q X).card by exact_mod_cast c).trans (add_le_add (u X x) (v X x))

lemma finite (N : ℕ) : thin (fun n => n<N) := by
  refine ⟨4*(N+1:ℕ),by positivity,?_⟩
  intro X x
  have l := log_pos (show (1:ℝ)<X by exact_mod_cast x)
  have z : 0≤√(X:ℝ) := sqrt_nonneg _
  have h : log (X:ℝ)≤2*√(X:ℝ) := by
    have e := log_le_self z
    rw [log_sqrt (Nat.cast_nonneg _)] at e
    linarith
  have b := pow_le_pow_left₀ l.le h 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at b
  have sub : primeSet (fun n => n<N) X⊆range N := fun n hn => mem_range.mpr (mem.mp hn).2.2
  have c : ((primeSet (fun n => n<N) X).card:ℝ)≤N := by exact_mod_cast (card_le_card sub).trans_eq (card_range N)
  rw [le_div_iff₀ (sq_pos_of_pos l)]
  push_cast
  nlinarith only [mul_le_mul c b (sq_nonneg _) (Nat.cast_nonneg (α:=ℝ) N),Nat.cast_nonneg (α:=ℝ) X]

def primes : Filter ℕ where
  sets := {s | thin (fun n => n∉s)}
  univ_sets := mono (finite 0) (by simp)
  sets_of_superset := fun h i => mono h (by intro n _ hn;exact fun m => hn (i m))
  inter_sets := fun h k => mono (union h k) (by
    classical
    intro n _ no
    exact not_and_or.mp no)

theorem top : Tendsto id primes atTop := by
  apply tendsto_atTop.mpr
  intro N
  change thin (fun n => ¬N≤n)
  exact mono (finite N) (fun n _ h => lt_of_not_ge h)

theorem odd : ∀ᶠ n in primes,n.Prime ∧ n%2=1 := by
  change thin (fun n => ¬(n.Prime ∧ n%2=1))
  apply mono (finite 3)
  intro n p no
  rcases p.eq_two_or_odd with h|h
  · omega
  · exact (no ⟨p,h⟩).elim

theorem density {P : ℕ → Prop} (h : thin P) :
    Tendsto (fun X : ℕ => ((primeSet P X).card:ℝ)/Nat.primeCounting X) atTop (𝓝 0) :=
  density_from_count P h

end Arxiv.«2501.03234».ThetaHardyPrimeExceptionFilter
#print axioms Arxiv.«2501.03234».ThetaHardyPrimeExceptionFilter.top
#print axioms Arxiv.«2501.03234».ThetaHardyPrimeExceptionFilter.density
