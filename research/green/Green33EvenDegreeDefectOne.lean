import Green33EvenOrderClassExclusion
import Green33AbelianDeficitOrders

/-! Abelian Cayley graphs of sufficiently large even degree cannot attain
the even-degree abelian Cayley--Moore order minus one. -/
namespace Green33EvenOrderDefect
open Finset Green33DilatedProfile Green33TernaryDeficit Green33Multiplicity Green33ReflectionRigidity
open Green33OddResidual Green33FifthDeficit Green33TorsionDeficit
open scoped Pointwise Classical

private theorem center_odd {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D:Finset G) (c:G) (stable:reflectedPart D c=D) (full:D+D=univ) (odd:D.card%2=1):
    ∃ A:Finset G, A.card=D.card ∧ reflectedPart A 0=A ∧ A+A=univ := by
  have par:=paired_count_even D c
  rw [←card_reflectedPart,stable] at par
  have pos:0<diagonalReps D c:=by omega
  obtain ⟨d,hd'⟩:=card_pos.mp pos
  have hd:d+d=c:=(mem_filter.mp hd').2
  let A:=D.image (fun x=>x-d)
  refine ⟨A,card_image_of_injective _ (fun _ _ h=>sub_left_inj.mp h),?_,?_⟩
  · ext x
    constructor
    · exact fun h=>(mem_filter.mp h).1
    intro hx
    obtain ⟨a,ha,eq⟩:=mem_image.mp hx
    have hp:a∈reflectedPart D c:=stable.symm ▸ ha
    apply mem_filter.mpr
    refine ⟨hx,mem_image.mpr ⟨c-a,(mem_filter.mp hp).2,?_⟩⟩
    rw [←hd,←eq];abel
  · apply eq_univ_of_forall
    intro t
    have h:t+(d+d)∈D+D:=full.symm ▸ mem_univ _
    obtain ⟨a,ha,b,hb,eq⟩:=mem_add.mp h
    refine mem_add.mpr ⟨a-d,mem_image_of_mem _ ha,b-d,mem_image_of_mem _ hb,?_⟩
    calc a-d+(b-d)=(a+b)-(d+d):=by abel
         _=t:=by rw [eq,add_sub_cancel_right]

/-- Uniform in the ambient finite abelian group, with unrestricted labels. -/
theorem one_surplus_budget :
    ∃ K:ℕ,∀ k≥K,k%2=1 →
      ∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      k^2=2*Fintype.card G+1 → ∀ D:Finset G,D+D=univ → k<D.card := by
  obtain ⟨K,reflect⟩:=Green33AbelianDefect.reflection_uniform
  obtain ⟨K',six⟩:=abelian_budget_sixth
  refine ⟨max (max K K') (10^36),?_⟩
  intro k big odd G _ _ _ size D full
  by_contra! small
  have large:10^36≤k:=by omega
  have bound:=order_bound D full
  have eq:D.card=k:=by
    by_contra diff
    have h:=Nat.pow_le_pow_left (show D.card+1≤k by omega) 2
    by_cases tiny:D.card≤3
    · have t:=Nat.pow_le_pow_left tiny 2
      have l:=Nat.pow_le_pow_left (show 10≤k by omega) 2
      omega
    · nlinarith only [h,size,bound,show 4≤D.card by omega]
  have phase:k%3≠1:=by
    intro ph
    have h:=six k (by omega) ph G D small full
    have ex:k^2-2*Fintype.card G+6=7:=by omega
    rw [ex] at h
    omega
  obtain ⟨c,st⟩:=reflect 1 G D (by omega) full (by rw [eq];omega)
  obtain ⟨A,card,center,all⟩:=center_odd D c st full (by omega)
  apply regular_one_excluded A center all (by omega) (by rwa [card,eq]) (by omega) (by omega)

/-- Diameter two at order 2m²+2m fails for all sufficiently large m and
every abelian generating set of size at most 2m, including directed sets. -/
theorem even_degree_defect_one :
    ∃ M:ℕ,∀ m≥M,∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      Fintype.card G=2*m^2+2*m → ∀ S:Finset G,S.card≤2*m →
      insert 0 S+insert 0 S≠univ := by
  obtain ⟨K,h⟩:=one_surplus_budget
  refine ⟨K,?_⟩
  intro m big G _ _ _ size S small full
  have ord:(2*m+1)^2=2*Fintype.card G+1:=by nlinarith only [size]
  have high:=h (2*m+1) (by omega) (by omega) G ord (insert 0 S) full
  have cap:=card_insert_le (0:G) S
  omega

#print axioms one_surplus_budget
#print axioms even_degree_defect_one
end Green33EvenOrderDefect
