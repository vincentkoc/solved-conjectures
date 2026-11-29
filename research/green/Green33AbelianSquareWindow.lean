import Green33SquareWindowProfile

/-! For varying finite abelian groups the two levels and all their
nonzero shifted densities hold simultaneously below the square-root scale. -/
namespace Green33QuadraticDeficit
open Finset Filter Green33DilatedProfile
open scoped Classical Pointwise Topology

theorem ordinary_square_window {ι:Type} {l:Filter ι}
    (G:ι→Type) [∀ i,AddCommGroup (G i)] [∀ i,Fintype (G i)] [∀ i,DecidableEq (G i)]
    (D:∀ i,Finset (G i)) (H:ι→ℕ) (grow:Tendsto (fun i=>Fintype.card (G i)) l atTop)
    (full:∀ i,D i+D i=univ) (bd:∀ i,(D i).card^2≤2*Fintype.card (G i)+H i)
    (near:Tendsto (fun i=>((H i:ℝ)+6)^2/(D i).card) l (𝓝 0)) (ε:ℝ) (positive:0<ε) :
    ∀ᶠ i in l, let q:ℝ:=Fintype.card (G i)
      let r:=2*(D i).card%3
      r≤1 ∧ ((univ.filter (fun z=>dilated (D i) z≠r ∧ dilated (D i) z≠r+3)).card:ℝ)/q<ε ∧
        |((univ.filter (fun z=>dilated (D i) z=r+3)).card:ℝ)/q-(2-(r:ℝ))/3|<ε ∧
        ∀ v:G i,v≠0 → |(upperPairs (dilated (D i)) r v:ℝ)/q-((2-(r:ℝ))/3)^2|<ε :=by
  obtain ⟨K,profile⟩:=square_window_profile
  have growK:Tendsto (fun i=>(D i).card) l atTop:=by
    apply tendsto_atTop.mpr;intro b
    filter_upwards [tendsto_atTop.mp grow (b^2)] with i hi
    have vol:=card_add_le (s:=D i) (t:=D i)
    rw [full,card_univ,←sq] at vol
    exact (Nat.pow_le_pow_iff_left (by decide:2≠0)).mp (hi.trans vol)
  have sm:=near.eventually_lt_const (show 0<(1:ℝ)/10^10 by norm_num)
  have lim:=near.eventually_lt_const (show 0<ε/3200 by positivity)
  filter_upwards [tendsto_atTop.mp growK (max K 2),sm,lim] with i size gap scale
  let k:ℝ:=(D i).card
  let d:ℝ:=(H i:ℝ)+6
  let q:ℝ:=Fintype.card (G i)
  let r:=2*(D i).card%3
  have big:2≤k:=by dsimp only [k];exact_mod_cast (show 2≤(D i).card by omega)
  have kp:0<k:=by linarith
  have qp:0<q:=by dsimp only [q];exact_mod_cast Fintype.card_pos (α:=G i)
  have se:= (div_lt_iff₀ kp).mp gap
  have wideR:10^10*d^2<k:=by dsimp only [d];linarith only [se]
  have wide:10^10*(H i+6)^2<(D i).card:=by dsimp only [d,k] at wideR;exact_mod_cast wideR
  have result:=profile (G i) (D i) (H i) (by omega) (full i) (bd i) wide
  obtain ⟨rg,off,mean,shift⟩:=result
  have b:k^2≤2*q+H i:=by dsimp only [k,q];exact_mod_cast bd i
  have hsmall:H i≤(D i).card:=by nlinarith only [wide,Nat.zero_le (H i),Nat.zero_le ((H i)^2)]
  have hr:(H i:ℝ)≤k:=by dsimp only [k];exact_mod_cast hsmall
  have sq:k^2≤4*q:=by nlinarith only [b,hr,mul_nonneg kp.le (sub_nonneg.mpr big)]
  have tiny:800*(k*d^2)<ε*q:=by
    have sc:d^2<(ε/3200)*k:=(div_lt_iff₀ kp).mp scale
    nlinarith only [mul_lt_mul_of_pos_left sc kp,mul_le_mul_of_nonneg_left sq positive.le]
  have en:0≤k*d^2:=mul_nonneg kp.le (sq_nonneg d)
  have ep:0<ε*q:=mul_pos positive qp
  refine ⟨rg,(div_lt_iff₀ qp).mpr (by linarith only [off,tiny,en]),?_,?_⟩
  · let M:ℝ:=(univ.filter (fun z=>dilated (D i) z=r+3)).card
    change |M/q-(2-(r:ℝ))/3|<ε
    have eq:M/q-(2-(r:ℝ))/3=(3*M-(2-(r:ℝ))*q)/(3*q):=by field_simp [qp.ne']
    rw [eq,abs_div,abs_of_pos (show 0<3*q by positivity),div_lt_iff₀ (show 0<3*q by positivity)]
    change |3*M-(2-(r:ℝ))*q|≤22*(k*d^2) at mean
    linarith only [mean,tiny,ep,en]
  intro v nz
  let P:ℝ:=upperPairs (dilated (D i)) r v
  change |P/q-((2-(r:ℝ))/3)^2|<ε
  have eq:P/q-((2-(r:ℝ))/3)^2=(9*P-(2-(r:ℝ))^2*q)/(9*q):=by field_simp [qp.ne'];ring
  rw [eq,abs_div,abs_of_pos (show 0<9*q by positivity),div_lt_iff₀ (show 0<9*q by positivity)]
  have sh:=shift v nz
  change |9*P-(2-(r:ℝ))^2*q|≤800*(k*d^2) at sh
  linarith only [sh,tiny,ep]

#print axioms ordinary_square_window
end Green33QuadraticDeficit
