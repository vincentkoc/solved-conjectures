import Green33LocalizedDilatedChains

/-! A proper tripling fiber leaves a quantitative gap at every
dilation peak, even when tripling has many preimages. -/
namespace Green33TernaryDeficit
open Finset Green33DilatedProfile Green33ReflectionRigidity
open scoped Classical Pointwise

theorem proper_peak_gap {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (u:G) (nonzero:triple u≠0) (T:ℕ) (two:∀ t:G,(univ.filter (fun y:G=>y+y=t)).card≤T)
    (D:Finset G) (c z:G) (stable:reflectedPart D c=D) (full:D+D=univ)
    (H:ℕ) (bd:D.card^2≤2*Fintype.card G+H) (big:64*(T+1)*(H+6)≤D.card) :
    let k:ℝ:=D.card
    let C:ℝ:=16*((T:ℝ)+1)
    C*|(dilated D z:ℝ)-2|≤(C-1)*k := by
  let k:ℝ:=D.card
  let q:ℝ:=Fintype.card G
  let b:ℝ:=(D.filter (fun y=>triple y=z)).card
  let f:ℝ:=dilated D z
  let t:ℝ:=T
  let d:ℝ:=(H:ℝ)+6
  have t0:0≤t:=Nat.cast_nonneg _
  have H0:=Nat.cast_nonneg (α:=ℝ) H
  have ht:=mul_nonneg t0 H0
  have large:64*(t+1)*d≤k:=by dsimp only [t,d,k];exact_mod_cast big
  dsimp only [d] at large
  have kp:0<k:=by linarith only [large,ht,t0,H0]
  have hlow:(H:ℝ)≤k^2/2:=by
    have a:2≤k:=by linarith only [large,ht,t0,H0]
    nlinarith only [mul_nonneg kp.le (sub_nonneg.mpr a),large,ht,t0,H0]
  have budget:k^2≤2*q+(H:ℝ):=by dsimp only [k,q];exact_mod_cast bd
  have bb: (D.filter (fun y=>triple y=z)).card≤D.card:=card_filter_le ..
  have geom:q≤2*k*(k-b):=by
    dsimp only [q,k,b];rw [←Nat.cast_sub bb];exact_mod_cast proper_fiber_labels D full z u nonzero
  have outside: k≤8*(k-b):=by
    apply le_of_mul_le_mul_left (a:=k) _ kp
    nlinarith only [geom,budget,hlow]
  have chain:f≤t*(k-f)+b+t*((H:ℝ)+5):=by
    dsimp only [f,t,k,b];rw [←Nat.cast_sub (dilated_le_card D z)]
    exact_mod_cast localized_chain T two D c z stable full H bd
  have gap:k≤16*(t+1)*(k-f):=by
    nlinarith only [outside,chain,large,ht,t0,H0]
  change 16*(t+1)*|f-2|≤(16*(t+1)-1)*k
  rcases le_total 2 f with le|le
  · rw [abs_of_nonneg (sub_nonneg.mpr le)]
    linarith only [gap,t0]
  · rw [abs_of_nonpos (sub_nonpos.mpr le)]
    have ff:0≤f:=Nat.cast_nonneg _
    have tk:=mul_nonneg t0 kp.le
    nlinarith only [large,t0,H0,ht,ff,tk,mul_nonneg t0 ff]

#print axioms proper_peak_gap
end Green33TernaryDeficit
