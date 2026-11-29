import Green33SparsePatternUnions
import Green33PolynomialRootPeriods

/-! If a predicate is sparse on every sufficiently large prime divisor
of a polynomial value, it is sparse globally. The predicate and its
polynomial are independent, so the criterion can be iterated. -/
namespace Green33PolynomialRigidity
open Finset Filter Polynomial Green33PolynomialBudgets Green33OrderSieve
open scoped Classical Topology

def rootHit (P:ℤ[X]) (p n:ℕ):Prop:=(p:ℤ)∣P.eval (n:ℤ)

private theorem root_partition (P:ℤ[X]) (E:ℕ→Prop) (S:Finset ℕ) (ok:∀ p∈S,rootPrime P p) (b V:ℕ) :
    hitCount (fun _=>E) 0 b V≤
    (∑ p∈S,hitCount (fun _ n=>E n ∧ rootHit P p n) 0 b V)+(V/period S+1)*(period S).totient := by
  let x (p:ℕ):ZMod p:=if hp:p∈S then ((ok p hp).2.choose) else 0
  let v (p:ℕ):ℕ:=(-x p).val
  let keep (u:ℕ):Prop:=∀ p∈S,(u:ZMod p)≠x p
  obtain ⟨t,shift⟩:=coprime_shift S (fun p hp=>(ok p hp).1) v keep (by
    intro u good p hp
    let : NeZero p:=⟨(ok p hp).1.ne_zero⟩
    simpa only [v,ZMod.natCast_zmod_val,neg_neg] using good p hp)
  have rest:=shifted_count _ V (b+t) (prod_pos (fun p hp=>(ok p hp).1.pos)) (fun i=>keep (b+i))
    (fun i hi=>by simpa only [period,add_assoc,add_comm,add_left_comm] using shift (b+i) hi)
  let Q (p:ℕ):=(range V).filter (fun u=>E (b+u) ∧ rootHit P p (b+u))
  have sub:(range V).filter (fun i=>E (b+i))⊆S.biUnion Q∪(range V).filter (fun i=>keep (b+i)):=by
    intro i hi
    obtain ⟨idx,hit⟩:=mem_filter.mp hi
    by_cases use:∃ p∈S,rootHit P p (b+i)
    · obtain ⟨p,hp,dv⟩:=use
      exact mem_union_left _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨idx,hit,dv⟩⟩)
    apply mem_union_right _ (mem_filter.mpr ⟨idx,?_⟩)
    intro p hp bad
    apply use;refine ⟨p,hp,?_⟩
    have root:P.eval₂ (Int.castRingHom (ZMod p)) (x p)=0:=by
      dsimp [x];rw [dif_pos hp];exact (ok p hp).2.choose_spec
    change (p:ℤ)∣P.eval ((b+i:ℕ):ℤ)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [←bad] at root
    let φ:=Int.castRingHom (ZMod p)
    have ev:=P.eval₂_at_apply φ ((b+i:ℕ):ℤ)
    change P.eval₂ φ (φ ((b+i:ℕ):ℤ))=φ (P.eval ((b+i:ℕ):ℤ)) at ev
    exact ev.symm.trans (by simpa [φ] using root)
  have count (p:ℕ):hitCount (fun _ n=>E n ∧ rootHit P p n) 0 b V=(Q p).card:=by
    unfold hitCount Q;congr 1;ext t;simp only [mem_filter]
  simp_rw [count]
  exact (card_le_card sub).trans ((card_union_le ..).trans (add_le_add (card_biUnion_le ..) rest))

theorem polynomial_root_sieve (P:ℤ[X]) (pos:0<P.natDegree) (E:ℕ→Prop) (B:ℕ)
    (loc:∀ p>B,p.Prime → Sparse (fun n=>E n ∧ rootHit P p n)) : Sparse E := by
  intro b
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨S,ok,thin⟩:=polynomial_root_period P pos B (show 0<ε/4 by positivity)
  let M:=period S
  let cnt (p V:ℕ):ℕ:=hitCount (fun _ n=>E n ∧ rootHit P p n) 0 (b V) V
  have mass:Tendsto (fun V:ℕ=>∑ p∈S,(cnt p V:ℝ)/V) atTop (𝓝 0):=by
    simpa [cnt] using tendsto_finsetSum S (fun p hp=>loc p (ok p hp).2 (ok p hp).1.1 b)
  have high:∀ᶠ V:ℕ in atTop,(M.totient:ℝ)/(ε/4)<(V:ℝ):=tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [mass.eventually_lt_const (show 0<ε/4 by positivity),high,eventually_ge_atTop 1] with V hits late vpos
  have posV:0<(V:ℝ):=by exact_mod_cast vpos
  have raw:(hitCount (fun _=>E) 0 (b V) V:ℝ)≤
      (∑ p∈S,(cnt p V:ℝ))+((((V/M:ℕ):ℝ))+1)*M.totient := by
    exact_mod_cast root_partition P E S (fun p hp=>(ok p hp).1) (b V) V
  have bulk:(∑ p∈S,(cnt p V:ℝ))<(ε/4)*V:=by
    apply (div_lt_iff₀ posV).mp
    simpa only [sum_div] using hits
  have tiny:(M.totient:ℝ)<(ε/4)*V:=by linarith only [(div_lt_iff₀ (show 0<ε/4 by positivity)).mp late]
  have dr:(((V/M:ℕ):ℝ))*(M:ℝ)≤V:=by exact_mod_cast Nat.div_mul_le_self V M
  change (M.totient:ℝ)≤(ε/4)*M at thin
  have factor:=mul_le_mul_of_nonneg_left thin (Nat.cast_nonneg (α:=ℝ) (V/M))
  have times:=mul_le_mul_of_nonneg_left dr (show 0≤ε/4 by positivity)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) posV.le)]
  apply (div_lt_iff₀ posV).mpr
  nlinarith only [raw,bulk,tiny,factor,times,mul_pos ep posV]

#print axioms polynomial_root_sieve
end Green33PolynomialRigidity
