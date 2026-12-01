import RunnerExactAntipodes
import RunnerNearMissCount

/-! Split tuples attaining the antipode into odd tuples and doubled exact tuples. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

open Finset

noncomputable def hits (k N : ℕ) : Finset (Fin k → ℕ) := by
  classical
  exact (box k N).filter (fun v => deltaTuple (fun i => (v i:ℤ))=1/2)

theorem mem_hits {k N : ℕ} (hk : 0<k) (v : Fin k → ℕ) :
    v∈hits k N ↔ (∀ i, 1≤v i ∧ v i≤N) ∧ ∃ e : ℕ, ∀ i, (v i).factorization 2=e := by
  classical
  change v∈(box k N).filter _ ↔ _
  rw [mem_filter]
  have hb : v∈box k N ↔ ∀ i, 1≤v i ∧ v i≤N := by
    simp only [box,Fintype.mem_piFinset,mem_Icc]
  rw [hb]
  exact and_congr_right fun h => equality_iff_orders hk v (fun i => (h i).1)

def doubled {k : ℕ} : (Fin k → ℕ) ↪ (Fin k → ℕ) where
  toFun v i := 2*v i
  inj' := by
    intro v w he
    funext i
    have hi := congrFun he i
    change 2*v i=2*w i at hi
    omega

def oddLift {k : ℕ} : (Fin k → ℕ) ↪ (Fin k → ℕ) where
  toFun v i := 2*v i+1
  inj' := by
    intro v w he
    funext i
    have hi := congrFun he i
    change 2*v i+1=2*w i+1 at hi
    omega

theorem order_double {n : ℕ} (hn : 0<n) : (2*n).factorization 2=1+n.factorization 2 := by
  rw [Nat.factorization_mul (by decide) hn.ne',Finsupp.add_apply,Nat.prime_two.factorization_self]

theorem order_zero_iff {n : ℕ} (hn : 0<n) : n.factorization 2=0 ↔ Odd n := by
  refine ⟨fun h => ?_,odd_order⟩
  obtain ⟨e,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  rw [he,dyadic_order hm] at h
  simpa [he,h] using hm

def oddTuples (k N : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => range ((N+1)/2))).map oddLift

theorem mem_oddTuples {k N : ℕ} (v : Fin k → ℕ) :
    v∈oddTuples k N ↔ ∀ i, Odd (v i) ∧ v i≤N := by
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := mem_map.mp h
    intro i
    have hi := mem_range.mp (Fintype.mem_piFinset.mp hw i)
    change Odd (2*w i+1) ∧ 2*w i+1≤N
    exact ⟨⟨w i,rfl⟩,by omega⟩
  · intro h
    choose w hw using fun i => (h i).1
    refine mem_map.mpr ⟨w,Fintype.mem_piFinset.mpr (fun i => mem_range.mpr ?_),?_⟩
    · have hu := (h i).2
      have hi := hw i
      omega
    · funext i
      exact (hw i).symm

theorem hit_split {k N : ℕ} (hk : 0<k) :
    hits k N=oddTuples k N ∪ (hits k (N/2)).map doubled := by
  classical
  ext v
  rw [mem_union,mem_oddTuples,mem_hits hk]
  constructor
  · rintro ⟨hv,e,he⟩
    by_cases hz : e=0
    · exact Or.inl (fun i => ⟨(order_zero_iff (hv i).1).mp ((he i).trans hz),(hv i).2⟩)
    · right
      have evenEq (i : Fin k) : v i=2*(v i/2) := by
        have hn : ¬Odd (v i) := fun h => hz ((he i).symm.trans (odd_order h))
        have hodd : v i%2≠1 := fun h => hn ⟨v i/2,by omega⟩
        omega
      refine mem_map.mpr ⟨fun i => v i/2,(mem_hits hk _).mpr ⟨?_,e-1,?_⟩,?_⟩
      · intro i
        have hi := hv i
        have hh := evenEq i
        omega
      · intro i
        have hi := hv i
        have hh := evenEq i
        have hp : 0<v i/2 := by omega
        have ho := congrArg (fun n : ℕ => n.factorization 2) hh
        change (v i).factorization 2=(2*(v i/2)).factorization 2 at ho
        rw [order_double hp,he] at ho
        omega
      · funext i
        exact (evenEq i).symm
  · rintro (ha|hb)
    · exact ⟨fun i => ⟨Nat.pos_of_ne_zero (odd_ne_zero (ha i).1),(ha i).2⟩,0,
        fun i => odd_order (ha i).1⟩
    · obtain ⟨w,hw,rfl⟩ := mem_map.mp hb
      obtain ⟨hbox,e,he⟩ := (mem_hits hk _).mp hw
      refine ⟨?_,1+e,?_⟩
      · intro i
        have hi := hbox i
        change 1≤2*w i ∧ 2*w i≤N
        omega
      · intro i
        exact (order_double (hbox i).1).trans (congrArg (1+·) (he i))

theorem hit_card_rec {k N : ℕ} (hk : 0<k) :
    (hits k N).card=((N+1)/2)^k+(hits k (N/2)).card := by
  classical
  have hd : Disjoint (oddTuples k N) ((hits k (N/2)).map doubled) := by
    apply disjoint_left.mpr
    intro v ha hb
    obtain ⟨w,_,rfl⟩ := mem_map.mp hb
    let i : Fin k := ⟨0,hk⟩
    obtain ⟨t,ht⟩ := ((mem_oddTuples _).mp ha i).1
    change 2*w i=2*t+1 at ht
    omega
  rw [hit_split hk,card_union_of_disjoint hd]
  simp [oddTuples,Fintype.card_piFinset]

#print axioms LonelyRunnerConjecture.HalfScale.hit_split
#print axioms LonelyRunnerConjecture.HalfScale.hit_card_rec

end LonelyRunnerConjecture.HalfScale
