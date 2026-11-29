import Green33MooreLeeCongruences
import Green33MooreLeeMoments
import Green33MooreLeeLayers

/-! The third-power layers and fifth-power inequalities exclude every regular
dimension using the residue certificate. -/
namespace Green33FiniteMoore
open Finset Green33Multiplicity Green33ReflectionRigidity Green33FifthDeficit
open Green33TopOrders Green33EvenOrderDefect Green33DilatedProfile Green33CrossDilation
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem regular_exclusion (D : Finset G) (m : ℕ) (big : 3≤ m) (card : D.card=2*m+1)
    (p3 : m%3≠0) (p5 : m%5≠0) (zero : (0:G)∈D) (st : reflectedPart D 0=D)
    (prof : exact D) (two : Function.Bijective (twice:G→G))
    (size : 2*Fintype.card G=D.card^2+1) : False := by
  let T := D.image (fun x=>3 • x)
  let a := bit D
  let b := bit T
  let f (z:G):ℤ := dilated D z
  let g (z:G):ℤ := slopeCount D fourfold z
  let h (z:G):ℤ := (D.filter (fun x=>5 • x=z)).card
  let r : ℤ := if (m:ℤ)%3=1 then 0 else 1
  have rr : r=0 ∨ r=1 := by simp only [r];split <;> simp
  have aa (z:G) : a z=0 ∨ a z=1 := by by_cases e:z∈D <;> simp [a,bit,e]
  have bb (z:G) : b z=0 ∨ b z=1 := by by_cases e:z∈T <;> simp [b,bit,e]
  have cop : (Nat.card G).Coprime 3 := by rw [Nat.card_eq_fintype_card];exact moore_prime_to_three _ _ size
  have inj := cop.nsmul_right_bijective (G:=G) |>.1
  have tc : T.card=D.card := card_image_of_injective D inj
  have cm : (D.card:ℤ)=2*m+1 := by exact_mod_cast card
  have sz : 2*(Fintype.card G:ℤ)=(D.card:ℤ)^2+1 := by exact_mod_cast size
  have q : (Fintype.card G:ℤ)=2*(m:ℤ)^2+2*m+1 := by rw [cm] at sz; linarith
  have az (z:G) : a z=1 ↔ z∈D := by simp [a,bit]
  have bz (z:G) : b z=1 ↔ z∈T := by simp [b,bit]
  have t0 : (0:G)∈T := mem_image.mpr ⟨0,zero,smul_zero 3⟩
  have separate (z:G) (ha : a z=1) (hb : b z=1) : z=0 := by
    obtain ⟨x,hx,e⟩ := mem_image.mp ((bz z).mp hb)
    have tr := triple_separate prof two.1 st hx (e.symm ▸ (az z).mp ha)
    simpa [tr] using e.symm
  have pos (z:G) : b z≤f z := by
    rcases bb z with e|e
    · rw [e]; exact Nat.cast_nonneg _
    obtain ⟨x,hx,eq⟩ := mem_image.mp ((bz z).mp e)
    have pair : 0<slopeCount D twice z := card_pos.mpr
      ⟨(x,x),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hx⟩,by change x+twice x=z;rw [←eq];dsimp [twice];abel⟩⟩
    rw [double_count] at pair
    rw [e]; dsimp only [f];exact_mod_cast (show 1≤dilated D z by omega)
  have both (z:G) (ha : a z=1) (hb : b z=1) : f z=1 := by
    rw [separate z ha hb];dsimp only [f];exact_mod_cast dilated_zero prof st two.1 zero
  have ab (z:G) : a z*b z=(if z=0 then 1 else 0) := by
    by_cases e : z=0
    · subst z;simp [a,b,bit,zero,t0]
    rcases aa z with h₁|h₁ <;> rcases bb z with h₂|h₂ <;> simp_all
  have law (z:G) : (f z)%3=(r+(2-r)*a z-b z)%3 := by
    have raw := triple_law D prof inj z
    change (f z)%3=(2*D.card+((D.card:ℤ)-1)*a z-b z)%3 at raw
    rw [raw,cm]
    have m3 : (m:ℤ)%3≠0 := by exact_mod_cast p3
    rcases aa z with az|az <;> rw [az] <;> simp only [mul_zero,add_zero,mul_one,r] <;> split <;> omega
  have fm : (∑ z,f z)=(2*m+1:ℤ)^2 := by
    have eq (z:G) : labeled D D (doubling G) z=dilated D z := double_count D z
    have M := labeled_mass D D (doubling G)
    simp only [eq,←pow_two] at M
    dsimp only [f];rw [←cm];exact_mod_cast M
  have am : (∑ z,a z)=2*m+1 := (bit_mass D).trans cm
  have bm : (∑ z,b z)=2*m+1 := (bit_mass T).trans (by rw [tc,cm])
  have E := lee_moments D st prof two zero size
  obtain ⟨n,dist⟩ := layer_distribution m r a b f rr aa bb pos both law am bm (by simp [ab]) q fm (by simpa only [←cm] using E.1)
  have hmass : (∑ z,h z)=D.card := by
    have mass : (∑ z : G,(D.filter (fun x=>(5:ℕ) • x=z)).card)=D.card := by
      simpa using sum_card_fiberwise_eq_card_filter D univ (fun x:G=>(5:ℕ) • x)
    dsimp only [h];exact_mod_cast mass
  have gmass : (∑ z,g z)=(D.card:ℤ)^2 := by
    dsimp only [g]; rw [pow_two]; exact_mod_cast labeled_mass D D ((doubling G).comp (doubling G))
  have bound (z:G) := residue_cost (g z) (h z) (residue m (f z) (a z))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (fifth_law D m card prof two size z)
  have cost := sum_le_sum (s:=univ) (fun z _=>(bound z).1)
  have en := sum_le_sum (s:=univ) (fun z _=>(bound z).2)
  have gew (z:G) : weight (g z)=5*g z-(g z)^2 := by unfold weight;ring
  simp only [gew,sum_add_distrib,sum_sub_distrib,←mul_sum,gmass,hmass] at en cost
  have g2 : (∑ z,(g z)^2) ≤ 3*(D.card:ℤ)^2-3*D.card+1 := E.2
  have form : (if (m:ℤ)%3=1 then (2:ℤ) else 3)=2+r := by unfold r;split <;> decide
  apply regular_certificate (m:ℤ) n (by exact_mod_cast big) (by exact_mod_cast p3) (by exact_mod_cast p5)
  · rw [form,←dist]; exact fm
  · rw [form,←dist,←cm];exact cost
  · rw [form,←dist,←cm];linarith

#print axioms regular_exclusion
end Green33FiniteMoore
