import Green33TraceSquareObstruction
import Green33AbelianBoundedDefect

/-! An integer-square distance estimate on full two-bases of arbitrary
finite abelian groups, at every order with a fixed prime divisor three modulo four. -/
namespace Green33TraceParity
open Finset Green33CoreSpectrum Green33ReflectionRigidity Green33AbelianDefect
open scoped Pointwise
universe u

/-- For every large ordinary two-basis, any prime divisor p = 3 mod 4
forces a deficit growing with an integer square close to the size.
At exact square size v² the coefficient is 2/(p−1) at scale v. -/
theorem prime_square_distance :
    ∃ L:ℕ,∀ (G:Type u) [AddCommGroup G] [Fintype G] [DecidableEq G] (A:Finset G),
      L≤A.card → A+A=univ → ∀ (p v:ℕ),p.Prime → p%4=3 → p∣Fintype.card G →
        2*(v:ℝ)≤((p:ℝ)-1)*((A.card:ℝ)^2-2*Fintype.card G+|(A.card:ℝ)-(v:ℝ)^2|+6) := by
  have lt:(1:ℝ)/4<Green33AsymmetricGap.threshold := by
    unfold Green33AsymmetricGap.threshold;linarith only [Real.sqrt_nonneg 41]
  obtain ⟨L,cut⟩:=Green33AsymmetricGap.asymmetric_order.{u} lt
  refine ⟨L,?_⟩
  intro G _ _ _ A large full p v prime cls dv
  have idx:p=4*(p/4)+3 := by omega
  have odd:Odd p := ⟨2*(p/4)+1,by omega⟩
  let pn:ℕ+:=⟨p,prime.pos⟩
  letI:NeZero p:=⟨prime.ne_zero⟩
  have dn:(2:ℝ)≤(p:ℝ)-1 := by
    have n:3≤p:=by omega
    exact_mod_cast (show (2:ℤ)≤(p:ℤ)-1 by omega)
  by_cases symm:∃ c,reflectedPart A c=A
  · obtain ⟨c,stable⟩:=symm
    obtain ⟨π,onto⟩:=prime_quotient G prime dv
    have order:Fintype.card (ZMod p)=4*(p/4)+3 := by rw [ZMod.card,←idx]
    have bound:=distance_to_size A c stable π onto (cyclic_half pn odd) order v
    simp only [full,sdiff_self,bot_eq_empty,card_empty,Nat.cast_zero,mul_zero,add_zero] at bound
    have scale:(p:ℝ)=4*((p/4:ℕ):ℝ)+3:=by exact_mod_cast idx
    rw [show ((p:ℝ)-1)=4*((p/4:ℕ):ℝ)+2 by linarith only [scale]]
    convert bound using 1 <;> ring
  · have gap:=cut G A large full (not_exists.mp symm)
    change 1/4*(A.card:ℝ)<(A.card:ℝ)^2-2*Fintype.card G at gap
    have e:= (abs_le.mp (le_refl |(A.card:ℝ)-(v:ℝ)^2|)).1
    have point:(v:ℝ)≤(A.card:ℝ)^2-2*Fintype.card G+|(A.card:ℝ)-(v:ℝ)^2|+6 := by
      nlinarith only [sq_nonneg ((v:ℝ)-2),gap,e,abs_nonneg ((A.card:ℝ)-(v:ℝ)^2)]
    exact mul_le_mul dn point (Nat.cast_nonneg _) (by linarith only [dn])

#print axioms prime_square_distance
end Green33TraceParity
