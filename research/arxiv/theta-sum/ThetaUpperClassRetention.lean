import ThetaUniformPrimeClasses

/-! Primes up to the square root cost at most a quarter of the ordinary progression count. -/
namespace Arxiv.«2501.03234».ThetaUpperClassRetention
open Filter Finset Real ThetaUniformPrimeClasses ThetaOccupancyScales
noncomputable section
open scoped Classical

def upperGood (X q a : ℕ) (P : ℕ → Prop) :=
  (primes X q a).filter (fun p => X.sqrt < p ∧ P p)

theorem square_root_budget (H : Maynard) : ∃ c : ℝ,0<c ∧ ∃ Q : ℕ,∀ᶠ X : ℕ in atTop,
    ∀ q a : ℕ,Q≤q → (q:ℝ)≤exp (saving X) → a<q → a.Coprime q →
    4*sqrt X ≤ (primes X q a).card ∧
    c*((X:ℝ)*log q) ≤ ((primes X q a).card:ℝ)*(sqrt q*q.totient*log X) := by
  obtain ⟨c,hc,H⟩ := H
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (H.and ((tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1))
  refine ⟨c,hc,Q,?_⟩
  filter_upwards [bounds,saving_tendsto.eventually_ge_atTop (log (4/c))]
    with X hx hh q a hq he ha hg
  obtain ⟨hM,hlog⟩ := hQ q hq
  let s := saving X
  let L := log (X:ℝ)
  have hL : 1≤L := hx.2.1
  have hs : 8*s≤L := by
    have h := div_le_self (by linarith : 0≤L) (show 1≤1+log L by linarith only [log_nonneg hL])
    change 8*(L/(1+log L)/268435456) ≤ L
    linarith
  have h8 : (q:ℝ)^8 ≤ X := by
    calc _ ≤ (exp s)^8 := pow_le_pow_left₀ (Nat.cast_nonneg _) he _
         _ = exp (8*s) := by rw [show (8:ℝ)=(8:ℕ) by norm_num,exp_nat_mul]
         _ ≤ _ := (le_log_iff_exp_le hx.1).mp hs
  have hm := hM X a (by exact_mod_cast h8) ha hg
  refine ⟨?_,hm⟩
  have hlog' : 1 ≤ log (q:ℝ) := hlog
  have hq' : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hsqr : sqrt (q:ℝ) ≤ q := sqrt_le_self_iff.mpr (Or.inr hq')
  have htot : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hlogX : L≤exp s := by
    apply le_trans _ hx.2.2.2.2.1
    nlinarith [sq_nonneg L,mul_nonneg (sq_nonneg L) (by linarith : 0≤L)]
  have hD := mul_le_mul (hsqr.trans he) (htot.trans he) (Nat.cast_nonneg _) (exp_pos _).le
  have hD' := mul_le_mul hD hlogX (by linarith : 0≤L) (by positivity)
  have hscale : exp s*exp s*exp s=exp (3*s) := by rw [←exp_add,←exp_add];congr 1;ring
  rw [hscale] at hD'
  have hK : c*X ≤ ((primes X q a).card:ℝ)*exp (3*s) :=
    ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hx.1.le hlog') hc.le).trans hm).trans
      (mul_le_mul_of_nonneg_left hD' (Nat.cast_nonneg _))
  have hc' : 4 ≤ c*exp s := by
    have h := (log_le_iff_le_exp (show 0<4/c by positivity)).mp hh
    rwa [div_le_iff₀ hc,mul_comm] at h
  have hroot : exp (4*s) ≤ sqrt X := by
    apply (le_sqrt (exp_pos _).le (Nat.cast_nonneg X)).mpr
    rw [←exp_nat_mul]
    convert (le_log_iff_exp_le hx.1).mp hs using 2
    norm_num
    ring
  have hprod : (4*sqrt X)*exp (3*s) ≤ c*X := by
    calc _ ≤ (c*exp s*sqrt X)*exp (3*s) := by gcongr
         _ = c*sqrt X*exp (4*s) := by rw [show (4:ℝ)*s=s+3*s by ring,exp_add];ring
         _ ≤ c*sqrt X*sqrt X := by gcongr
         _ = c*X := by rw [mul_assoc,mul_self_sqrt (Nat.cast_nonneg X)]
  exact le_of_mul_le_mul_right (hprod.trans hK) (exp_pos _)

theorem retain {X q a : ℕ} (P : ℕ → Prop)
    (hearly : 4*sqrt X ≤ (primes X q a).card)
    (hbad : 4*(bad (fun p => ¬P p) X q a:ℝ) ≤ (primes X q a).card) :
    ((primes X q a).card:ℝ) ≤ 2*(upperGood X q a P).card := by
  let K := primes X q a
  let B := K.filter P
  have hpart := card_filter_add_card_filter_not (s:=K) P
  have hpart' := card_filter_add_card_filter_not (s:=B) (fun p => X.sqrt<p)
  have hsub : B.filter (fun p => ¬X.sqrt<p) ⊆ Icc 1 X.sqrt := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    have hK := (mem_filter.mp (mem_filter.mp h).1).1
    exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hK).2.pos,by omega⟩
  have hsmall : ((B.filter (fun p => ¬X.sqrt<p)).card:ℝ) ≤ sqrt X := by
    apply le_trans _ nat_sqrt_le_real_sqrt
    exact_mod_cast (show (B.filter (fun p => ¬X.sqrt<p)).card≤X.sqrt by simpa using card_le_card hsub)
  have hsame : B.filter (fun p => X.sqrt<p)=upperGood X q a P := by
    ext p
    simp [B,K,upperGood,and_left_comm,and_comm,and_assoc]
  have hbad_eq : bad (fun p => ¬P p) X q a=(K.filter (fun p => ¬P p)).card := by
    unfold bad
    congr 1
    ext p
    simp [K]
  rw [hbad_eq] at hbad
  change 4*sqrt X ≤ K.card at hearly
  rw [hsame] at hpart'
  change (K.card:ℝ)≤_
  linarith only [hbad,hearly,hsmall,
    show (B.card:ℝ)+(K.filter (fun p => ¬P p)).card=K.card by exact_mod_cast hpart,
    show ((upperGood X q a P).card:ℝ)+(B.filter (fun p => ¬X.sqrt<p)).card=B.card by exact_mod_cast hpart']

#print axioms square_root_budget
#print axioms retain
end
end Arxiv.«2501.03234».ThetaUpperClassRetention
