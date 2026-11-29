import Green33TernaryCharacterTraces
import Green33TernaryLockedTraces
import Green33FifthCenterArithmetic

/-! A square-root lower bound for the squared deficit of arbitrary
ordinary two-bases in elementary abelian groups of exponent three. -/
namespace Green33TernaryDeficit
open Finset Green33ReflectionRigidity
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem reflected_ternary_gap (D:Finset G) (stable:reflectedPart D 0=D)
    (full:D+D=univ) (ternary:∀ x:G,x+x+x=0) (H:ℕ) (bd:D.card^2≤2*Fintype.card G+H) :
    D.card<100*(H+6)^2 := by
  by_contra! large
  let k:ℤ:=D.card
  let q:ℤ:=Fintype.card G
  let e:ℤ:=if 0∈D then 1 else 0
  let I:=AddChar G ℂ
  have big:100*((H:ℤ)+6)^2≤k:=by dsimp only [k];exact_mod_cast large
  have nn:0≤(H:ℤ):=by positivity
  have kbig:1000<k:=by nlinarith only [big,nn,sq_nonneg (H:ℤ)]
  have kg:D.card≤Fintype.card G:=card_le_univ D
  have card:(Fintype.card I:ℤ)=q:=by simp [I,q]
  obtain ⟨χ,nz⟩:∃ χ:AddChar G ℂ,χ≠0:=by
    have t:1<Fintype.card (AddChar G ℂ):=by
      rw [AddChar.card_eq];dsimp only [k] at kbig;omega
    obtain ⟨x,y,ne⟩:=Fintype.one_lt_card_iff.mp t
    by_cases h:x=0
    · exact ⟨y,fun hy=> ne (h.trans hy.symm)⟩
    · exact ⟨x,h⟩
  let h:=|parameter D χ|
  have original:=parameter_window D stable full ternary H bd χ nz
  have win:|h^2-(4*k+1)|≤4*((H:ℤ)+4):=by simpa only [h,sq_abs,k] using original
  have hp:0<h:=by
    by_contra! no
    have z:h=0:=le_antisymm no (abs_nonneg _)
    have lb : -(4*((H:ℤ)+4))≤h^2-(4*k+1) := (abs_le.mp win).1
    rw [z] at lb
    nlinarith only [lb,big,nn,sq_nonneg (H:ℤ)]
  have common (ψ:AddChar G ℂ) (nontrivial:ψ≠0):(parameter D ψ)^2=h^2:=by
    apply square_lock k H _ _ nn big (parameter_window D stable full ternary H bd ψ nontrivial) win
  obtain ⟨first,second⟩:=parameter_traces D stable ternary
  have ident:parameter D 0=2*k+1:=by simp [parameter,k];ring
  obtain ⟨div,eq⟩:=locked_traces (0:AddChar G ℂ) (parameter D) k q h e card ident common first second
  have lo:2*q≤k^2+2:=by dsimp only [k,q];exact_mod_cast order_bound D full
  have hi:k^2≤2*q+H:=by dsimp only [k,q];exact_mod_cast bd
  have ep:e=0 ∨ e=1:=by dsimp [e];split_ifs <;> simp
  have small:=trace_cutoff k q H h e hp ep nn big (by omega) lo hi win div eq
  omega

/-- The same threshold works for all ternary groups, irrespective of
rank. The hypothesis on D uses literal full two-fold coverage. -/
theorem ordinary_ternary_gap :
    ∃ K:ℕ, ∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G], (∀ x:G,x+x+x=0) →
      ∀ D:Finset G, K≤D.card → D+D=univ →
      D.card<100*(D.card^2-2*Fintype.card G+6)^2 := by
  obtain ⟨K,reflect⟩:=Green33AbelianDefect.reflection_uniform
  refine ⟨K,?_⟩
  intro G _ _ _ ternary D big full
  let H:=D.card^2-2*Fintype.card G
  have bd:D.card^2≤2*Fintype.card G+H:=by dsimp only [H];omega
  change D.card<100*(H+6)^2
  by_contra! large
  have cut:4*H+1≤D.card:=by nlinarith only [large,sq_nonneg (H:ℤ),Nat.zero_le H]
  obtain ⟨c,st⟩:=reflect H G D (by omega) full bd
  have onto:Function.Surjective (fun x:G=>x+x):=by
    intro t
    refine ⟨-t,?_⟩
    have d:=eq_neg_of_add_eq_zero_left (ternary (-t))
    simpa only [neg_neg] using d
  obtain ⟨A,card,stable,af⟩:=Green33FifthDeficit.centered_translate D c st full onto
  have finish:=reflected_ternary_gap A stable af ternary H (card ▸ bd)
  omega

#print axioms reflected_ternary_gap
#print axioms ordinary_ternary_gap
end Green33TernaryDeficit
