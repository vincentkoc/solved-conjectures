import Green33ReducedResidueCount
import Mathlib
/-! Periodic covers of arbitrarily small density. -/
namespace Green33PeriodicDeficit
open Finset
open scoped Classical
def coverAt (E:ℕ→Prop) (δ:ℝ):Prop :=
  ∃ P:ℕ,0 < P ∧ ∃ B:Finset ℕ,(B.card:ℝ) ≤ δ*P ∧ ∀ k,E k → k%P∈B

theorem coverAt.mono {δ:ℝ} {E F:ℕ→Prop} (h:coverAt F δ) (sub:∀ k,E k → F k) : coverAt E δ := by
  obtain ⟨P,pos,B,cap,inside⟩:=h
  exact ⟨P,pos,B,cap,fun k hk=>inside k (sub k hk)⟩

/-- Upper Buck density zero, expressed by finite covering residue classes. -/
def PeriodicNull (E:ℕ→Prop):Prop :=
  ∀ ε:ℝ,0 < ε → coverAt E ε

theorem PeriodicNull.mono {E F:ℕ→Prop} (f:PeriodicNull F) (sub:∀ k,E k → F k) : PeriodicNull E := by
  intro ε ep
  obtain ⟨P,pos,B,cap,inside⟩:=f ε ep
  exact ⟨P,pos,B,cap,fun k hk=>inside k (sub k hk)⟩

theorem periodic_initial (L:ℕ): PeriodicNull (fun k=>k<L) := by
  intro ε ep
  obtain ⟨P,gt⟩:=exists_nat_gt (max (L:ℝ) (L/ε))
  have small:(L:ℝ)<P:=(le_max_left ..).trans_lt gt
  have nat:L < P:=by exact_mod_cast small
  refine ⟨P,by omega,range L,?_,fun k hk=>?_⟩
  · rw [card_range];have cap:=(div_lt_iff₀ ep).mp ((le_max_right ..).trans_lt gt)
    linarith only [cap]
  · exact mem_range.mpr (by rw [Nat.mod_eq_of_lt (lt_trans hk nat)];exact hk)

private theorem repeated (P N:ℕ) (pp:0<P) (B:Finset ℕ) :
    ((range (P*N)).filter (fun i=>i%P∈B)).card ≤ N*B.card := by
  rw [←card_range N,←card_product]
  apply card_le_card_of_injOn (fun i:ℕ=>(i/P,i%P))
  · intro i hi
    obtain ⟨idx,mem⟩:=mem_filter.mp hi
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul pp).mpr (by simpa only [card_range,Nat.mul_comm N P] using mem_range.mp idx)),mem⟩
  · intro i _ j _ eq
    have d:i/P=j/P:=congrArg Prod.fst eq
    have r:i%P=j%P:=congrArg Prod.snd eq
    have x:=Nat.mod_add_div i P
    rw [d,r,Nat.mod_add_div] at x
    exact x.symm

theorem coverAt.union {δ:ℝ} {E F:ℕ→Prop} (left:coverAt E (δ/2)) (right:coverAt F (δ/2)) :
    coverAt (fun k=>E k ∨ F k) δ := by
  obtain ⟨P,pp,B,bc,b⟩:=left
  obtain ⟨N,np,C,cc,c⟩:=right
  let X:=(range (P*N)).filter (fun i=>i%P∈B)
  let Y:=(range (P*N)).filter (fun i=>i%N∈C)
  refine ⟨P*N,Nat.mul_pos pp np,X∪Y,?_,?_⟩
  · have l:X.card ≤ N*B.card:=repeated P N pp B
    have r:Y.card ≤ P*C.card:=by simpa only [Nat.mul_comm N P] using repeated N P np C
    have n:(X∪Y).card ≤ N*B.card+P*C.card:=(card_union_le ..).trans (add_le_add l r)
    have real:((X∪Y).card:ℝ) ≤ N*B.card+P*C.card:=by exact_mod_cast n
    push_cast
    nlinarith only [real,mul_le_mul_of_nonneg_left bc (Nat.cast_nonneg (α:=ℝ) N),
      mul_le_mul_of_nonneg_left cc (Nat.cast_nonneg (α:=ℝ) P)]
  · intro k used
    have idx:k%(P*N)∈range (P*N):=mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos pp np))
    rcases used with l|r
    · exact mem_union_left _ (mem_filter.mpr ⟨idx,by rw [Nat.mod_mod_of_dvd _ (dvd_mul_right ..)];exact b k l⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨idx,by rw [Nat.mod_mod_of_dvd _ (dvd_mul_left ..)];exact c k r⟩)
theorem PeriodicNull.union {E F:ℕ→Prop} (left:PeriodicNull E) (right:PeriodicNull F) :
    PeriodicNull (fun k=>E k ∨ F k) := fun ε ep=>(left (ε/2) (by positivity)).union (right (ε/2) (by positivity))

theorem PeriodicNull.finite_union {ι:Type*} (S:Finset ι) (E:ι→ℕ→Prop)
    (each:∀ i∈S,PeriodicNull (E i)) : PeriodicNull (fun k=>∃ i∈S,E i k) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (periodic_initial 0).mono (by simp)
  | @insert i S fresh ih =>
    apply ((each i (mem_insert_self ..)).union (ih (fun j hj=>each j (mem_insert_of_mem hj)))).mono
    intro k hk
    simpa only [exists_prop,Finset.exists_mem_insert] using hk

/-- One translated reduced class gives a finite covering period at the cost
of at most twice its totient ratio. -/
theorem reduced_cover (E:ℕ→Prop) (P b:ℕ) (pp:0<P)
    (inside:∀ k,E k → P.Coprime (k+b)) :
    ∃ B:Finset ℕ,B.card ≤ 2*P.totient ∧ ∀ k,E k → k%P∈B := by
  classical
  let good (i:ℕ):Prop:=P.Coprime (i+b)
  refine ⟨(range P).filter good,?_,?_⟩
  · simpa only [Nat.div_self pp,one_add_one_eq_two] using
      Green33OrderSieve.shifted_count P P b pp good (fun _ h=>h)
  · intro k hk
    apply mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ pp),?_⟩
    have eq:Nat.ModEq P (k%P+b) (k+b):=(Nat.mod_modEq k P).add_right b
    have cop:=inside k hk
    change Nat.gcd P (k%P+b)=1
    change Nat.gcd P (k+b)=1 at cop
    rw [Nat.gcd_comm,eq.gcd_eq,Nat.gcd_comm];exact cop

#print axioms PeriodicNull.finite_union
#print axioms reduced_cover
end Green33PeriodicDeficit
