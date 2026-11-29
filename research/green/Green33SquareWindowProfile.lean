import Green33SquareDeficitOrders
import Green33AbelianTwoAtomBudget

/-! In the range below the square-root deficit the singular class disappears.
All remaining ordinary bases obey a two-level law for every nonzero displacement. -/
namespace Green33QuadraticDeficit
open Finset Green33Multiplicity Green33ReflectionRigidity Green33DilatedProfile Green33TorsionDeficit
open Green33EvenOrderDefect
open scoped Classical Pointwise

theorem square_window_profile : ∃ K:ℕ,∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D:Finset G) (H:ℕ), K≤D.card → D+D=univ → D.card^2≤2*Fintype.card G+H →
    10^10*(H+6)^2<D.card →
    let k:ℝ:=D.card
    let q:ℝ:=Fintype.card G
    let r:=2*D.card%3
    let err:=k*((H:ℝ)+6)^2
    r≤1 ∧ ((univ.filter (fun z=>dilated D z≠r ∧ dilated D z≠r+3)).card:ℝ)≤20*err ∧
      |3*((univ.filter (fun z=>dilated D z=r+3)).card:ℝ)-(2-(r:ℝ))*q|≤22*err ∧
      ∀ v:G,v≠0 → |9*(upperPairs (dilated D) r v:ℝ)-(2-(r:ℝ))^2*q|≤800*err :=by
  obtain ⟨K,reflect⟩:=Green33AbelianDefect.reflection_uniform
  refine ⟨K,?_⟩
  intro G _ _ _ D H big full bd wide
  have small:4*H+1≤D.card:=by nlinarith only [wide,Nat.zero_le H,Nat.zero_le (H^2)]
  obtain ⟨c,st⟩:=reflect H G D (by omega) full bd
  have ph:D.card%3≠1:=fun p=>Nat.not_le_of_lt wide (reflected_quadratic_deficit D c st full H bd p)
  let r:=2*D.card%3
  have low:r≤1:=by dsimp only [r];omega
  let k:ℝ:=D.card
  let q:ℝ:=Fintype.card G
  let d:ℝ:=(H:ℝ)+6
  let T:=(twoTorsion G).card
  have fiber (z:G):(univ.filter (fun t:G=>t+t=z)).card≤T:=by
    change (groupFiber (doubling G) z).card≤_
    rw [doubling_fiber_count];split_ifs <;> omega
  have ts:(T:ℝ)≤d^2:=by
    have b:=reflected_budget D c st full H bd
    dsimp only [T,d];exact_mod_cast (show (twoTorsion G).card≤(H+6)^2 by nlinarith only [b,Nat.zero_le H,Nat.zero_le (H^2)])
  have dn:1≤d:=by dsimp only [d];linarith only [Nat.cast_nonneg (α:=ℝ) H]
  have square:d≤d^2:=by nlinarith only [sq_nonneg (d-1),dn]
  have large:10^10*d^2≤k:=by dsimp only [k,d];exact_mod_cast wide.le
  have kd:d≤k:=by linarith only [large,square,dn]
  have k0:0≤k:=Nat.cast_nonneg _
  have err1:d^2≤k*d^2:=by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1≤k by linarith only [dn,kd]) (sq_nonneg d)
  have h4:(H:ℝ)+4≤d:=by dsimp only [d];linarith
  let C:ℝ:=(k+H+4)*(5*T+2*((H:ℝ)+4))+4*k*d+4
  have cost:C≤20*(k*d^2):=by
    have p:=mul_le_mul (show k+H+4≤2*k by linarith only [kd,h4])
      (show 5*(T:ℝ)+2*((H:ℝ)+4)≤7*d^2 by linarith only [h4,ts,square]) (by positivity) (by positivity)
    dsimp only [C]
    nlinarith only [p,mul_le_mul_of_nonneg_left square k0,err1,square,dn]
  have spec:=two_atom_budget D c st full H T bd fiber r low rfl
  have high:=spec.2.1
  change |k^2-r*q-3*((univ.filter (fun z=>dilated D z=r+3)).card:ℝ)|≤C at high
  have ord:2*q≤k^2+2:=by dsimp only [k,q];exact_mod_cast order_bound D full
  have lim:k^2≤2*q+H:=by dsimp only [k,q];exact_mod_cast bd
  refine ⟨low,spec.1.trans cost,?_,?_⟩
  · change |3*((univ.filter (fun z=>dilated D z=r+3)).card:ℝ)-(2-(r:ℝ))*q|≤22*(k*d^2)
    obtain ⟨lo,hi⟩:=abs_le.mp high
    apply abs_le.mpr;constructor <;> linarith only [lo,hi,ord,lim,cost,err1,square,dn,h4]
  intro v nz
  have h:=two_atom_shift D c v st full H T bd fiber r low rfl
  dsimp only at h
  rw [if_neg nz,sub_zero] at h
  change |9*(upperPairs (dilated D) r v:ℝ)-(2-(r:ℝ))^2*q|≤39*C+2*((H:ℝ)+2) at h
  change _≤800*(k*d^2)
  linarith only [h,cost,err1,square,h4,dn]

#print axioms square_window_profile
end Green33QuadraticDeficit
