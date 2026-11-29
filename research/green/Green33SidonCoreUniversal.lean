import Green33SidonCoreHalf
import Green33SidonCoreMixed

/-! A lower bound for the number of outside labels that does not assume a size
coefficient for the basis. -/
namespace Green33SidonCore
open Finset Filter
open scoped Pointwise Topology

private theorem optimize {c z w t h : ℝ} (cn : 0≤c) (zn : 0≤z) (tn : 0≤t)
    (small : t≤1/100000) (holes : h≤1/10000) (sid : c^2≤1+c*t)
    (visible : 3≤(c+z)^2+3*(c+z)*t+2*z^2+4*h)
    (mixed : 2*(1-h)≤c^2+c*z+z^2+(c+z)*t+w)
    (energy : w^2≤(1-c^2+c*t)*(z*c+z^2)) : 5/9<z := by
  by_contra! neg
  have ctop : c≤100001/100000 := by
    by_contra! far
    have hi : 1<c-t := by linarith
    nlinarith only [sid,mul_lt_mul_of_pos_left hi (lt_trans (by norm_num) far),far]
  have cts : c*t ≤ (100001/100000)*(1/100000) := mul_le_mul ctop small tn (by norm_num)
  have czt : (c+z)*t≤(100001/100000+5/9)*(1/100000) :=
    mul_le_mul (add_le_add ctop neg) small tn (by norm_num)
  have zz := pow_le_pow_left₀ zn neg 2
  have force : 79/80<c := by
    by_contra! low
    have sum := pow_le_pow_left₀ (add_nonneg cn zn) (add_le_add low neg) 2
    linarith only [visible,sum,zz,czt,holes]
  have zc := mul_le_mul neg ctop cn (by norm_num)
  have energy' (a : ℝ) (an : 0≤a) (le : a≤c) (fit : a≤1) :
      w^2 ≤ (1-a^2+(100001/100000)*(1/100000))*((5/9)*(100001/100000)+(5/9)^2) := by
    have aa := pow_le_pow_left₀ an le 2
    have upper := pow_le_pow_left₀ an fit 2
    apply energy.trans
    exact mul_le_mul (by linarith) (add_le_add zc zz) (by positivity) (by nlinarith only [upper])
  have m (a : ℝ) (an : 0≤a) (le : c≤a) :
      2≤a^2+a*(5/9)+(5/9)^2+(100001/100000+5/9)*(1/100000)+w+2*(1/10000) := by
    have c2 := pow_le_pow_left₀ cn le 2
    have prod := mul_le_mul le neg zn an
    linarith only [mixed,c2,prod,zz,czt,holes]
  by_cases mid : c≤99/100
  · have e := energy' (79/80) (by norm_num) force.le (by norm_num)
    have cap : w≤3/20 := by by_contra! hi;nlinarith only [e,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/20) hi.le 2]
    linarith only [m (99/100) (by norm_num) mid,cap]
  · have e := energy' (99/100) (by norm_num) (le_of_not_ge mid) (by norm_num)
    have cap : w≤2/15 := by by_contra! hi;nlinarith only [e,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2/15) hi.le 2]
    linarith only [m (100001/100000) (by norm_num) ctop,cap]
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- At every sufficiently large order, even a fixed positive allowance of holes
forces more than five ninths of the square-root scale outside each Sidon set.
There is no upper bound on the number of labels of A. -/
theorem finite_five_ninths (A I : Finset G) (si : IsSidon (I : Set G)) (inside : I⊆A)
    (large : 100000≤Real.sqrt (Fintype.card G:ℝ))
    (cover : 10000*(univ\(A+A)).card≤Fintype.card G) :
    5*Real.sqrt (Fintype.card G:ℝ)<9*((A\I).card:ℝ) := by
  let Q := Real.sqrt (Fintype.card G:ℝ)
  let R := (I.card:ℝ)
  let S := ((A\I).card:ℝ)
  let H := ((univ\(A+A)).card:ℝ)
  have qp : 0<Q := lt_of_lt_of_le (by norm_num) large
  have q2 : Q^2=(Fintype.card G:ℝ) := Real.sq_sqrt (by positivity)
  have rp : 0≤R := by dsimp [R];positivity
  have sp : 0≤S := by dsimp [S];positivity
  have total : R+S=(A.card:ℝ) := by
    dsimp only [R,S];rw [add_comm];exact_mod_cast card_sdiff_add_card_eq_card inside
  have occupied : ((A+A).card:ℝ)+H=Q^2 := by
    rw [q2];dsimp only [H]
    exact_mod_cast (by rw [add_comm,card_sdiff_add_card_eq_card (subset_univ _),card_univ] :
      (A+A).card+(univ\(A+A)).card=Fintype.card G)
  obtain ⟨e,fresh,inc⟩ := mixed_certificate A I si inside
  let E := (e:ℝ)
  have holes : 10000*H≤Q^2 := by rw [q2];dsimp only [H];exact_mod_cast cover
  have vis : 3*Q^2≤(R+S)^2+3*(R+S)+2*S^2+4*H := by
    rw [q2,total];dsimp only [S,H];exact_mod_cast weak_holes A I si inside
  have mix : 2*(Q^2-H)≤R^2+R*S+S^2+(R+S)+E := by
    have cast : 2*((A+A).card:ℝ)≤R^2+R+S*R+E+S^2+S := by
      dsimp only [R,S,E];exact_mod_cast fresh
    nlinarith only [occupied,cast]
  have diff : R^2≤((I-I).card:ℝ)+R := by
    rcases I.eq_empty_or_nonempty with rfl|ne
    · simp [R]
    · have eq := Green33ReflectedLayers.sidon_difference_size si ne
      dsimp only [R];linarith
  have rest := card_compl_add_card (I-I)
  have rest' : ((I-I)ᶜ.card:ℝ)+((I-I).card:ℝ)=Q^2 := by rw [q2];exact_mod_cast rest
  have sid : R^2≤Q^2+R := by linarith only [diff,rest',Nat.cast_nonneg (α:=ℝ) (I-I)ᶜ.card]
  have err : E^2≤(Q^2-R^2+R)*(S*R+S^2) := by
    have cast : E^2≤((I-I)ᶜ.card:ℝ)*(S*R+S^2) := by dsimp only [E,S,R];exact_mod_cast inc
    exact cast.trans (mul_le_mul_of_nonneg_right (by linarith only [diff,rest']) (by positivity))
  have inv : 1/Q≤1/100000 := one_div_le_one_div_of_le (by norm_num) large
  have hh : H/Q^2≤1/10000 := (div_le_iff₀ (by positivity)).mpr (by linarith only [holes])
  have db : (R/Q)^2≤1+(R/Q)*(1/Q) := by
    rw [div_pow];apply (div_le_iff₀ (by positivity)).mpr
    calc _ ≤ Q^2+R := sid
         _ = _ := by field_simp
  have vb : 3≤(R/Q+S/Q)^2+3*(R/Q+S/Q)*(1/Q)+2*(S/Q)^2+4*(H/Q^2) := by
    calc (3:ℝ) = 3*Q^2/Q^2 := by field_simp
         _ ≤ ((R+S)^2+3*(R+S)+2*S^2+4*H)/Q^2 := by gcongr
         _ = _ := by field_simp
  have mb : 2*(1-H/Q^2)≤(R/Q)^2+R/Q*(S/Q)+(S/Q)^2+(R/Q+S/Q)*(1/Q)+E/Q^2 := by
    calc _ = (2*(Q^2-H))/Q^2 := by field_simp
         _ ≤ (R^2+R*S+S^2+(R+S)+E)/Q^2 := by gcongr
         _ = _ := by field_simp
  have eb : (E/Q^2)^2≤(1-(R/Q)^2+(R/Q)*(1/Q))*(S/Q*(R/Q)+(S/Q)^2) := by
    rw [div_pow]
    calc _ ≤ (Q^2-R^2+R)*(S*R+S^2)/(Q^2)^2 := by gcongr
         _ = _ := by field_simp
  have close := optimize (div_nonneg rp qp.le) (div_nonneg sp qp.le) (by positivity)
    inv hh db vb mb eb
  have := (lt_div_iff₀ qp).mp close
  change 5*Q<9*S
  linarith

#print axioms finite_five_ninths
/-- The finite outside bound holds for every Sidon set in the ambient group. -/
theorem outside_every_seed (A B : Finset G) (si : IsSidon (B : Set G))
    (large : 100000≤Real.sqrt (Fintype.card G:ℝ))
    (cover : 10000*(univ\(A+A)).card≤Fintype.card G) :
    5*Real.sqrt (Fintype.card G:ℝ)<9*((A\B).card:ℝ) := by
  have sub : (↑(A∩B) : Set G)⊆(B : Set G) := fun _ h => (mem_inter.mp h).2
  have hit := finite_five_ninths A (A∩B) (Set.IsSidon.subset si sub) inter_subset_left large cover
  have eq : A\(A∩B)=A\B := by ext a;simp
  rwa [eq] at hit

/-- The estimate is uniform in the Sidon seed and in the size of the covering
sets. Only the cyclic orders and the sumset densities are prescribed. -/
theorem density_one_outside {N : ℕ→ℕ+} (grow : Tendsto (fun i => (N i:ℕ)) atTop atTop)
    (A : ∀ i,Finset (ZMod (N i)))
    (cover : Tendsto (fun i => ((univ\(A i+A i)).card:ℝ)/((N i:ℕ):ℝ)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop,∀ B : Finset (ZMod (N i)), IsSidon (B : Set (ZMod (N i))) →
      5*Real.sqrt ((N i:ℕ):ℝ)<9*((A i\B).card:ℝ) := by
  have big : Tendsto (fun i => Real.sqrt ((N i:ℕ):ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp grow)
  filter_upwards [tendsto_atTop.mp big 100000,cover.eventually_lt_const (by norm_num : (0:ℝ)<1/10000)]
    with i large small B si
  have step := (div_lt_iff₀ (by exact_mod_cast (N i).pos : (0:ℝ)<(N i:ℕ))).mp small
  have fit : 10000*(univ\(A i+A i)).card≤(N i:ℕ) := by
    exact_mod_cast (show (10000:ℝ)*(univ\(A i+A i)).card≤((N i:ℕ):ℝ) by linarith only [step])
  simpa only [ZMod.card] using outside_every_seed (A i) B si
    (by simpa only [ZMod.card] using large) (by simpa only [ZMod.card] using fit)

#print axioms outside_every_seed
#print axioms density_one_outside
end Green33SidonCore
