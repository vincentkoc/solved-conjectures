import Green33AbelianSingularFibers
import Green33AbelianTorsionObstruction

/-! Uniform bounds on the deficit at size one modulo three, in groups
of arbitrary rank, including groups with unbounded two- and three-torsion. -/
namespace Green33TernaryDeficit
open Finset Green33TorsionDeficit Green33ReflectionRigidity
open scoped Classical Pointwise

private theorem doubling_fiber {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (z:G) :
    (univ.filter (fun x:G=>x+x=z)).card≤(twoTorsion G).card:=by
  let S:=univ.filter (fun x:G=>x+x=z)
  by_cases h:S.Nonempty
  · obtain ⟨a,ha⟩:=h
    apply card_le_card_of_injOn (f:=fun x=>x-a)
    · intro x hx
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      calc x-a+(x-a)=(x+x)-(a+a):=by abel
           _=0:=by rw [(mem_filter.mp hx).2,(mem_filter.mp ha).2,sub_self]
    · intro x _ y _ eq
      exact sub_left_inj.mp eq
  · change S.card≤_
    simp [not_nonempty_iff_eq_empty.mp h]

private theorem small_bound (H:ℕ):4*H+1≤10000*(H+6)^3:=by
  have h:1≤H+6:=by omega
  have sq:=Nat.mul_le_mul_left (H+6) h
  have cu:=Nat.mul_le_mul_left ((H+6)^2) h
  nlinarith only [sq,cu,Nat.zero_le H]

/-- The bound tracks the maximum number of preimages under doubling.
The tripling map is unrestricted. -/
theorem ordinary_singular_fibers :
    ∃ K:ℕ,∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      ∀ (T:ℕ), (∀ z:G,(univ.filter (fun y:G=>y+y=z)).card≤T) →
      ∀ (D:Finset G), K≤D.card → D+D=univ → D.card%3=1 →
      let d:=D.card^2-2*Fintype.card G+6
      D.card≤10000*(T+1)*d^3 ∨ D.card≤16000*(T+1)^2*d^2 := by
  obtain ⟨K,reflect⟩:=Green33AbelianDefect.reflection_uniform
  refine ⟨K,?_⟩
  intro G _ _ _ T two D big full ph
  let H:=D.card^2-2*Fintype.card G
  have bd:D.card^2≤2*Fintype.card G+H:=by dsimp only [H];omega
  by_cases late:4*H+1≤D.card
  · obtain ⟨c,st⟩:=reflect H G D (by omega) full bd
    exact reflected_singular_bound D c st full T two H bd ph
  · left
    exact (not_le.mp late).le.trans ((small_bound H).trans
      (Nat.mul_le_mul_right _ (show 10000≤10000*(T+1) by omega)))

/-- In all finite abelian groups the positive squared deficit of a
large ordinary two-basis whose size is one modulo three grows at least
as a constant times the sixth root of its size. -/
theorem ordinary_abelian_sixth_deficit :
    ∃ K:ℕ,∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (D:Finset G),
      K≤D.card → D+D=univ → D.card%3=1 →
      D.card≤16000*(D.card^2-2*Fintype.card G+6)^6 := by
  obtain ⟨K,reflect⟩:=Green33AbelianDefect.reflection_uniform
  refine ⟨K,?_⟩
  intro G _ _ _ D big full ph
  let H:=D.card^2-2*Fintype.card G
  let d:=H+6
  have bd:D.card^2≤2*Fintype.card G+H:=by dsimp only [H];omega
  have dp:0<d:=by dsimp [d];omega
  have p5:d^5≤d^6:=Nat.pow_le_pow_right dp (by decide)
  have p3:d^3≤d^6:=Nat.pow_le_pow_right dp (by decide)
  change D.card≤16000*d^6
  by_cases late:4*H+1≤D.card
  · obtain ⟨c,st⟩:=reflect H G D (by omega) full bd
    let T:=(twoTorsion G).card
    have tos:=reflected_budget D c st full H bd
    have tbd:T+1≤d^2:=by dsimp only [d,T];nlinarith only [tos,Nat.zero_le H,Nat.zero_le (H^2)]
    obtain a|b:=reflected_singular_bound D c st full T doubling_fiber H bd ph
    · change D.card≤10000*(T+1)*d^3 at a
      calc D.card≤10000*d^2*d^3:=a.trans (by gcongr)
           _=10000*d^5:=by ring
           _≤16000*d^6:=by omega
    · change D.card≤16000*(T+1)^2*d^2 at b
      calc D.card≤16000*(d^2)^2*d^2:=b.trans (by gcongr)
           _=16000*d^6:=by ring
  · have cut:4*H+1≤10000*d^3:=small_bound H
    omega

/-- At odd orders the same result has the cubic exponent and permits
arbitrary tripling kernel and arbitrary abelian rank. -/
theorem odd_order_cubic_deficit :
    ∃ K:ℕ,∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      (Nat.card G).Coprime 2 → ∀ D:Finset G, K≤D.card → D+D=univ → D.card%3=1 →
      D.card≤20000*(D.card^2-2*Fintype.card G+6)^3 := by
  obtain ⟨K,all⟩:=ordinary_singular_fibers
  refine ⟨K,?_⟩
  intro G _ _ _ cop D big full ph
  have inj:Function.Injective (fun y:G=>y+y):=by simpa only [two_nsmul] using cop.nsmul_right_bijective.1
  have two (z:G):(univ.filter (fun y:G=>y+y=z)).card≤1:=
    card_le_one.mpr (fun _ ha _ hb=>inj ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  let d:=D.card^2-2*Fintype.card G+6
  obtain a|b:=all G 1 two D big full ph
  · exact a
  · change D.card≤64000*d^2 at b
    change D.card≤20000*d^3
    have high:6≤d:=by dsimp [d];omega
    nlinarith only [b,Nat.mul_le_mul_right (d^2) high,Nat.zero_le (d^2)]

#print axioms ordinary_singular_fibers
#print axioms ordinary_abelian_sixth_deficit
#print axioms odd_order_cubic_deficit
end Green33TernaryDeficit
