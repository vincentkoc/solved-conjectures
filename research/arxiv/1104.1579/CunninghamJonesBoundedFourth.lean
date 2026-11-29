import CunninghamJonesOrbitParameterPolynomials
import CunninghamJonesFourthOrderFamily

/-! The bounded unshifted exponent restricts the two coordinates of the same Jones factor pair. -/
namespace CunninghamChain.JonesShiftedFour
open Polynomial ArithmeticFunction

/-- Polynomial specialization recovers both consecutive integer orbit coordinates. -/
theorem evaluation_pair {k s : ℕ} {b : ℤ} (edge : (s:ℤ)=k+b) (n : ℕ) :
    (orbitPolynomial b n).eval (k:ℤ)=((orbit k s n).1:ℤ) ∧
    (orbitPolynomial b (n+1)).eval (k:ℤ)=((orbit k s n).2:ℤ) := by
  induction n with
  | zero => simp [orbitPolynomial,orbit,edge]
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [show n+1+1=n+2 by omega,orbitPolynomial]
    simp only [eval_add,eval_mul,eval_X,ih.1,ih.2,orbit,Nat.cast_add,Nat.cast_mul]

private theorem orbit_growth (k s n : ℕ) (hs : 0<s) : k^n ≤ (orbit k s n).2 := by
  induction n with
  | zero => simpa [orbit] using (show 1 ≤ s by omega)
  | succ n ih =>
    simp only [orbit,pow_succ]
    rw [mul_comm]
    exact (Nat.mul_le_mul_left k ih).trans (Nat.le_add_right ..)

private theorem parameter_divisibility {k u v d : ℕ} (odd : Odd d)
    (eq : (v:ℤ)^2-(k:ℤ)*u*v-(u:ℤ)^2= -(k:ℤ))
    (left : u^(2*d) ≡ 1 [MOD v]) (right : v^(2*d) ≡ 1 [MOD u]) :
    (v:ℤ)∣(k:ℤ)^d-1 ∧ (u:ℤ)∣(k:ℤ)^d+1 := by
  have first : (k:ZMod v)=(u:ZMod v)^2 := by
    have h := congrArg (Int.castRingHom (ZMod v)) eq
    simpa [sub_eq_iff_eq_add] using h.symm
  have second : -(k:ZMod u)=(v:ZMod u)^2 := by
    have h := congrArg (Int.castRingHom (ZMod u)) eq
    simpa using h.symm
  have a := (ZMod.natCast_eq_natCast_iff ..).mpr left
  have b := (ZMod.natCast_eq_natCast_iff ..).mpr right
  rw [Nat.cast_pow,Nat.cast_one,pow_mul,←first] at a
  rw [Nat.cast_pow,Nat.cast_one,pow_mul,←second,odd.neg_pow] at b
  constructor
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    push_cast; rw [a,sub_self]
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    push_cast; linear_combination -b

private theorem depth_lt {k s n d : ℕ} (hk : 1<k) (hs : 1<s) (hd : 0<d)
    (div : ((orbit k s n).2:ℤ)∣(k:ℤ)^d-1) : n<d := by
  have pos : 1<k^d := Nat.one_lt_pow hd.ne' hk
  have posZ : (1:ℤ)<(k:ℤ)^d := by exact_mod_cast pos
  have bound := Int.le_of_dvd (sub_pos.mpr posZ) div
  have g := orbit_growth k s n (by omega)
  by_contra! le
  have h := Nat.pow_le_pow_right (by omega : 0<k) le
  have bound' : ((orbit k s n).2:ℤ)<((k^d:ℕ):ℤ) := by push_cast; omega
  exact (not_lt_of_ge (h.trans g)) (by exact_mod_cast bound')

private theorem orbit_finite {b : ℤ} (sgn : b=1 ∨ b= -1) (n d : ℕ) (hn : 2≤n) (hd : 0<d) :
    {k : ℕ | (orbitPolynomial b n).eval (k:ℤ) ∣ (k:ℤ)^d+1 ∧
      (orbitPolynomial b (n+1)).eval (k:ℤ) ∣ (k:ℤ)^d-1}.Finite := by
  let r := (n-2)/2
  have parity : n=2*r+3 ∨ n+1=2*r+3 := by dsimp [r]; omega
  have fin := (finite_orbit_power_parameters sgn r (2*d) (by omega)).preimage (f:=(Nat.cast : ℕ → ℤ))
    (Int.ofNat_injective.injOn)
  refine fin.subset ?_
  intro k h
  change (orbitPolynomial b (2*r+3)).eval (k:ℤ) ∣ (k:ℤ)^(2*d)-1
  have fac : (k:ℤ)^(2*d)-1=((k:ℤ)^d-1)*((k:ℤ)^d+1) := by rw [mul_comm 2 d,pow_mul]; ring
  rw [fac]
  rcases parity with e|e
  · rw [←e]; exact dvd_mul_of_dvd_right h.1 _
  · rw [←e]; exact dvd_mul_of_dvd_left h.2 _

private theorem small_parameter {k u v : ℕ} (hu : 1<u) (hv : u<v)
    (eq : (v:ℤ)^2-(k:ℤ)*u*v-(u:ℤ)^2= -(k:ℤ)) (hk : k=1)
    (d : ℕ) (dv : (u:ℤ)∣(k:ℤ)^d+1) : cubic 2 = u*v := by
  subst k
  have bound := Int.le_of_dvd (by decide : (0:ℤ)<2) (show (u:ℤ)∣2 by simpa using dv)
  have U : u=2 := by omega
  subst u
  have V : v=3 := by
    have fact : ((v:ℤ)-3)*((v:ℤ)+1)=0 := by push_cast at eq; linarith only [show ((v:ℤ)-3)*((v:ℤ)+1)=(v:ℤ)^2-2*v-3 by ring,eq]
    rcases mul_eq_zero.mp fact with h|h <;> omega
  subst v; decide

/-- A single reducible degree supplies both exponents. -/
def boundedFourth (B m : ℕ) := 3 ≤ m ∧ ∃ j : ℕ, 0<j ∧
    (j+1).gcd (carmichael (m-1))=4 ∧ j.gcd (carmichael m)≤B ∧
    ¬Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ))

private def candidates (b : ℤ) (n d : ℕ) :=
    {k : ℕ | (orbitPolynomial b n).eval (k:ℤ) ∣ (k:ℤ)^d+1 ∧
      (orbitPolynomial b (n+1)).eval (k:ℤ) ∣ (k:ℤ)^d-1}

private def coefficients (b : ℤ) (n d : ℕ) :=
    (fun k : ℕ => product k ((k:ℤ)+b).toNat n) '' candidates b n d

private theorem finite_coefficients {b : ℤ} (sgn : b=1 ∨ b= -1) {n d : ℕ} (hn : 2≤n) (hd : 0<d) :
    (coefficients b n d).Finite := (orbit_finite sgn n d hn hd).image _

private theorem membership {k s n d u v : ℕ} {b : ℤ}
    (edge : (s:ℤ)=(k:ℤ)+b) (orb : orbit k s n=(u,v))
    (dv : (v:ℤ)∣(k:ℤ)^d-1) (du : (u:ℤ)∣(k:ℤ)^d+1) :
    u*v ∈ coefficients b n d := by
  refine ⟨k,?_,?_⟩
  · have ev := evaluation_pair edge n
    rw [orb] at ev
    exact ⟨ev.1.symm ▸ du,ev.2.symm ▸ dv⟩
  · simp [←edge,product,orb]

private def bins (B : ℕ) :=
  ⋃ d ∈ Set.Icc 1 B, ⋃ n ∈ Set.Icc 2 d, coefficients 1 n d ∪ coefficients (-1) n d

private theorem finite_bins (B : ℕ) : (bins B).Finite := by
  apply (Set.finite_Icc 1 B).biUnion
  intro d hd
  apply (Set.finite_Icc 2 d).biUnion
  intro n hn
  exact (finite_coefficients (Or.inl rfl) hn.1 hd.1).union (finite_coefficients (Or.inr rfl) hn.1 hd.1)

private theorem all_bounded_orbits {B m : ℕ} (hm : boundedFourth B m) :
    m=cubic 2 ∨
    ∃ k s n d : ℕ, 1<k ∧ 1<s ∧ (s=k+1 ∨ s+1=k) ∧ 1≤n ∧ n<d ∧ d≤B ∧ Odd d ∧
      (n=1 → ∃ x, 1<x ∧ cubic x=m) ∧
      product k s n=m ∧ ((orbit k s n).2:ℤ)∣(k:ℤ)^d-1 ∧ ((orbit k s n).1:ℤ)∣(k:ℤ)^d+1 := by
  obtain ⟨bound,j,hj,four,cap,red⟩ := hm
  let d := j.gcd (carmichael m)
  have hd : 0<d := Nat.gcd_pos_of_pos_left _ hj
  have mult := Nat.gcd_dvd_left (j+1) (carmichael (m-1))
  rw [four] at mult
  have od : Odd d := (show Odd j by rw [Nat.odd_iff]; omega).of_dvd_nat (Nat.gcd_dvd_left ..)
  obtain ⟨u,v,hu,le,pr,cop,left,right,shift⟩ := JonesOrderSparsity.paired_factor_orders bound hj red
  have lt : u<v := by
    by_contra! ge
    obtain rfl := le_antisymm le ge
    simp_all
  rw [four,←pr] at shift
  obtain ⟨k,hk,eq⟩ := conic_of_four hu lt shift
  obtain ⟨s,n,edge,hs,orb⟩ := orbit_of_conic (by omega) lt cop (Or.inr eq)
  obtain ⟨dv,du⟩ := parameter_divisibility od eq left right
  by_cases one : k=1
  · exact Or.inl (((small_parameter hu lt eq one d du).trans pr).symm)
  have K : 1<k := by omega
  have V : ((orbit k s n).2:ℤ)∣(k:ℤ)^d-1 := by simpa [orb] using dv
  have hn : 1 ≤ n := by
    by_contra! h
    have z : n=0 := by omega
    have fst := congrArg Prod.fst orb
    simp [z,orbit] at fst
    omega
  refine Or.inr ⟨k,s,n,d,K,hs,edge,hn,depth_lt K hs hd V,cap,od,?_,by simp [product,orb,pr],V,by simpa [orb] using du⟩
  rintro rfl
  obtain ⟨U,W⟩ := Prod.mk.inj (show (s,k*s+1)=(u,v) from orb)
  subst s
  have w : (v:ℤ)=(k:ℤ)*u+1 := by exact_mod_cast W.symm
  rw [w] at eq
  have den : ((u:ℤ)+1)*((k:ℤ)+1-u)=0 := by linear_combination eq
  have ku : k+1=u := by rcases mul_eq_zero.mp den with z|z <;> omega
  refine ⟨u,hu,?_⟩
  unfold cubic
  rw [←pr,←W,show u-1=k by omega,Nat.mul_comm u k]

/-- Outside the cubic family, a reducible witness yields a bounded depth and parameter divisibilities. -/
theorem bounded_orbit {B m : ℕ} (hm : boundedFourth B m)
    (out : ∀ u, 1<u → cubic u ≠ m) :
    ∃ k s n d : ℕ, 1<k ∧ 1<s ∧ (s=k+1 ∨ s+1=k) ∧ 2≤n ∧ n<d ∧ d≤B ∧
      product k s n=m ∧ ((orbit k s n).2:ℤ)∣(k:ℤ)^d-1 ∧ ((orbit k s n).1:ℤ)∣(k:ℤ)^d+1 := by
  rcases all_bounded_orbits hm with six|⟨k,s,n,d,hk,hs,edge,hn,nd,dd,_,first,eq,dv,du⟩
  · exact (out 2 (by decide) six.symm).elim
  have H : n ≠ 1 := by
    intro h
    obtain ⟨u,hu,e⟩ := first h
    exact out u hu e
  exact ⟨k,s,n,d,hk,hs,edge,by omega,nd,dd,eq,dv,du⟩

/-- At the minimal shifted exponent, only finitely many constants outside the
cubic family can support a reducible degree with bounded unshifted exponent. -/
theorem finite_noncubic_bounded (B : ℕ) :
    {m | boundedFourth B m ∧ ∀ u, 1<u → cubic u ≠ m}.Finite := by
  refine (finite_bins B).subset ?_
  rintro m ⟨hm,out⟩
  obtain ⟨k,s,n,d,hk,hs,edge,hn,nd,dd,eq,dv,du⟩ := bounded_orbit hm out
  change m ∈ ⋃ d ∈ Set.Icc 1 B, ⋃ n ∈ Set.Icc 2 d, coefficients 1 n d ∪ coefficients (-1) n d
  refine Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨⟨by omega,dd⟩,Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨⟨hn,nd.le⟩,?_⟩⟩⟩⟩
  rw [←eq]; unfold product
  rcases edge with h|h
  · left; exact membership (by exact_mod_cast h : (s:ℤ)=(k:ℤ)+1) (u:=(orbit k s n).1) (v:=(orbit k s n).2) rfl dv du
  · right; exact membership (by omega : (s:ℤ)=(k:ℤ)+(-1)) (u:=(orbit k s n).1) (v:=(orbit k s n).2) rfl dv du

#print axioms evaluation_pair
#print axioms bounded_orbit
#print axioms finite_noncubic_bounded

private theorem no_depth_two {k s : ℕ} (hk : 1<k) (hs : 1<s) (edge : s=k+1 ∨ s+1=k) :
    ¬((orbit k s 2).2:ℤ)∣(k:ℤ)^3-1 := by
  let K : ℤ := k
  let S : ℤ := s
  let V := K*(K*S+1)+S
  have k2 : (2:ℤ)≤K := by dsimp [K]; exact_mod_cast (show 2 ≤ k by omega)
  have s2 : (2:ℤ)≤S := by dsimp [S]; exact_mod_cast (show 2 ≤ s by omega)
  have orbitV : ((orbit k s 2).2:ℤ)=V := by simp [orbit,V,K,S]
  rw [orbitV]
  change ¬V∣K^3-1
  intro dv
  have pos : 0<K^3-1 := by nlinarith [mul_self_nonneg K,mul_nonneg (sq_nonneg K) (show 0≤K-2 by omega)]
  have le := Int.le_of_dvd pos dv
  rcases edge with e|e
  · have eq : S=K+1 := by dsimp [S,K]; exact_mod_cast e
    dsimp [V] at le; rw [eq] at le; nlinarith [sq_nonneg K]
  · have eq : S+1=K := by dsimp [S,K]; exact_mod_cast e
    have h3 : 3≤K := by omega
    have ex : V=K^3-K^2+2*K-1 := by dsimp [V]; rw [show S=K-1 by omega]; ring
    have lo : V<K^3-1 := by rw [ex]; nlinarith [mul_pos (show 0<K by omega) (show 0<K-2 by omega)]
    have hi : K^3-1<2*V := by rw [ex]; nlinarith [mul_nonneg (sq_nonneg K) (show 0≤K-2 by omega)]
    have vpos : 0<V := by omega
    obtain ⟨c,eqc⟩ := dv
    rcases le_or_gt c 1 with h|h
    · nlinarith [mul_le_mul_of_nonneg_left h vpos.le]
    · nlinarith [mul_le_mul_of_nonneg_left (show (2:ℤ)≤c by omega) vpos.le]

theorem low_order_is_cubic {m : ℕ} (hm : boundedFourth 3 m) : ∃ u, 1<u ∧ cubic u=m := by
  by_contra! out
  obtain ⟨k,s,n,d,hk,hs,edge,hn,nd,cap,_,dv,_⟩ := bounded_orbit hm out
  obtain rfl : n=2 := by omega
  obtain rfl : d=3 := by omega
  exact no_depth_two hk hs edge dv

#print axioms low_order_is_cubic

/-- The cutoff three is exactly the cubic family, with the given coefficient realized at degree three. -/
theorem cutoff_three (m : ℕ) : boundedFourth 3 m ↔ ∃ u, 1<u ∧ cubic u=m := by
  refine ⟨low_order_is_cubic,?_⟩
  rintro ⟨u,hu,rfl⟩
  obtain ⟨bound,four,red⟩ := cubic_degree_three hu
  exact ⟨bound,3,by decide,four,Nat.gcd_le_left _ (by decide),red⟩

/-- For cutoffs one and two the only coefficient is six. -/
theorem cutoff_below_three {B : ℕ} (hB : 0<B) (small : B<3) (m : ℕ) :
    boundedFourth B m ↔ m=6 := by
  constructor
  · intro h
    rcases all_bounded_orbits h with six|⟨_,_,n,d,_,_,_,hn,lt,db,od,_⟩
    · exact six
    · obtain ⟨a,ha⟩ := od
      omega
  · rintro rfl
    obtain ⟨bound,four,red⟩ := cubic_degree_three (u:=2) (by decide)
    have div := (Nat.gcd_dvd_right 3 (carmichael 6)).trans (carmichael_dvd_totient 6)
    have one := Nat.dvd_gcd (Nat.gcd_dvd_left 3 (carmichael 6)) div
    have cut : (Nat.gcd 3 (carmichael 6))∣1 := by simpa only [show Nat.gcd 3 (Nat.totient 6)=1 by decide] using one
    exact ⟨bound,3,by decide,four,(Nat.le_of_dvd (by decide) cut).trans hB,red⟩

#print axioms cutoff_three
#print axioms cutoff_below_three


/-- For a fixed bound at least three, all sufficiently large coefficients have
a reducible witness with those two bounds exactly when they belong to the cubic family. -/
theorem eventually_bounded_iff_cubic {B : ℕ} (hB : 3≤B) :
    ∀ᶠ m in Filter.atTop, boundedFourth B m ↔ ∃ u, 1<u ∧ cubic u=m := by
  have rare := (finite_noncubic_bounded B).compl_mem_cofinite
  rw [Nat.cofinite_eq_atTop] at rare
  filter_upwards [rare] with m hm
  constructor
  · intro h
    by_contra! out
    exact hm ⟨h,out⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨bound,four,red⟩ := cubic_degree_three hu
    exact ⟨bound,3,by decide,four,(Nat.gcd_le_left _ (by decide)).trans hB,red⟩

#print axioms JonesOrderSparsity.paired_factor_orders
#print axioms cubic_degree_three
#print axioms conic_of_four
#print axioms eventually_bounded_iff_cubic

end CunninghamChain.JonesShiftedFour
