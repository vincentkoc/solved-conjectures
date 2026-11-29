import Green33AbelianSquareOrderMinimum

/-! The odd-degree abelian Cayley bound, with explicit inverse closure
for undirected graphs and an even-order consequence for directed graphs. -/
namespace Green33SquareOrder
noncomputable section
open Finset Green33EvenOrderDefect Green33TorsionDeficit Green33ReflectionRigidity
open Green33Multiplicity Green33OddResidual Green33FifthDeficit
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem even_generators (S:Finset G) (zero:0∉S) (closed:∀ x∈S,-x∈S)
    (odd:Odd (Fintype.card G)):2∣S.card:=by
  have cp:(Nat.card G).Coprime 2:=by rwa [Nat.card_eq_fintype_card,Nat.coprime_two_right]
  have inj:=cp.nsmul_right_bijective (G:=G) |>.injective
  have stable:reflectedPart S 0=S:=filter_eq_self.mpr (fun x hx=>by simpa using closed x hx)
  have d:diagonalReps S 0=0:=by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hs,ht⟩:=mem_filter.mp hx
    have h:2 • x=2 • (0:G):=by simpa only [two_nsmul,zero_add] using ht
    exact zero (inj h ▸ hs)
  simpa only [←card_reflectedPart,stable,d,add_zero] using paired_count_even S 0

/-- For undirected abelian Cayley graphs the order is at most 2m²−2
at degree at most 2m−1 and diameter at most two, for every m ≥ 3. -/
theorem undirected_odd_degree (m:ℕ) (large:2 < m) (S:Finset G) (zero:0∉S)
    (closed:∀ x∈S,-x∈S) (degree:S.card≤2*m-1) (full:insert 0 S+insert 0 S=univ):
    Fintype.card G+2≤2*m^2:=by
  let D:=insert 0 S
  have dc:D.card=S.card+1:=card_insert_of_notMem zero
  have stable:reflectedPart D 0=D:=by
    apply filter_eq_self.mpr
    intro x hx
    rw [zero_sub]
    rcases mem_insert.mp hx with rfl|hs
    · simp [D]
    exact mem_insert_of_mem (closed x hs)
  have positive:0<(fixed D 0).card:=card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_insert_self _ _,zero_add _⟩⟩
  have raw:=fixed_budget D 0 stable full
  have cap:=Nat.pow_le_pow_left (show D.card≤2*m by omega) 2
  have le:Fintype.card G≤2*m^2:=by nlinarith only [raw,positive,cap]
  have ne:Fintype.card G≠2*m^2:=by
    intro eq
    have h:=reflected_square_minimum m large eq D full 0 stable
    omega
  by_contra! high
  have odd:Odd (Fintype.card G):=⟨m^2-1,by omega⟩
  have div:=even_generators S zero closed odd
  have less:=Nat.pow_le_pow_left (show D.card+1≤2*m by omega) 2
  nlinarith only [raw,positive,less,high,dc,large,Nat.zero_le S.card]

/-- Directed graphs at even order obey the same two-vertex gap for every m ≥ 3. -/
theorem directed_even_order (m:ℕ) (large:2 < m) (even:Even (Fintype.card G))
    (S:Finset G) (degree:S.card≤2*m-1) (full:insert 0 S+insert 0 S=univ):
    Fintype.card G+2≤2*m^2:=by
  let D:=insert 0 S
  have dc:D.card≤2*m:=by have h:=card_insert_le (0:G) S;change (insert 0 S).card≤2*m;omega
  have sq:=Nat.pow_le_pow_left dc 2
  have raw:=order_bound D full
  have le:Fintype.card G≤2*m^2+1:=by nlinarith only [sq,raw]
  have ne:Fintype.card G≠2*m^2:=by
    intro eq
    have h:=ordinary_square_minimum m large eq D full
    omega
  obtain ⟨v,hv⟩:=even
  omega

#print axioms undirected_odd_degree
#print axioms directed_even_order
end
end Green33SquareOrder
