import ThetaRowLabelPacking
import Mathlib.Analysis.PSeries

/-! Harmonic weight of primitive odd denominators and parity classes of their units. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaOddTotientMass
open ThetaRowLabelPacking

def odds (K : ℕ) := (Icc 1 K).filter fun d => d%2=1
def phiWeight (b : ℕ) : ℝ := (b.totient : ℝ)/(b : ℝ)^2

theorem class_card {b s : ℕ} (hb : 3 ≤ b) (ho : b%2=1) (hs : s ≤ 1) :
    2*(residues b s).card = b.totient := by
  let U := (range b).filter fun j => j.Coprime b
  have memU {j : ℕ} : j ∈ U ↔ j<b ∧ j.Coprime b := by simp [U]
  have flip {i : ℕ} (hi : i ∈ U) : b-i ∈ U := by
    obtain ⟨hl,hc⟩ := memU.mp hi
    have hp : 0 < i := by
      by_contra! h
      obtain rfl : i=0 := by omega
      simp at hc
      omega
    exact memU.mpr ⟨by omega,(Nat.coprime_self_sub_left hl.le).mpr hc⟩
  let B := U.filter fun j => j%2=s
  let C := U.filter fun j => ¬j%2=s
  have he : B.card = C.card := by
    apply card_bij (fun j _ => b-j)
    · intro j hj
      obtain ⟨hj,he⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨flip hj,by have := (memU.mp hj).1; omega⟩
    · intro j hj k hk he
      have h₁ := (memU.mp (mem_filter.mp hj).1).1
      have h₂ := (memU.mp (mem_filter.mp hk).1).1
      omega
    · intro k hk
      obtain ⟨hk,he⟩ := mem_filter.mp hk
      have h₁ := (memU.mp hk).1
      exact ⟨b-k,mem_filter.mpr ⟨flip hk,by omega⟩,by omega⟩
  have hfull : B.card+C.card=U.card := card_filter_add_card_filter_not (fun j : ℕ => j%2=s)
  have hB : B=residues b s := by ext j; simp [B,U,residues,and_assoc]
  have hU : U.card=b.totient := by simp [U,Nat.totient_eq_card_coprime,Nat.coprime_comm]
  rw [← hB,← hU]
  omega

theorem divisor_bound (K : ℕ) :
    ∑ n ∈ odds K, 1/(n : ℝ) ≤ 2*∑ d ∈ odds K, phiWeight d := by
  let A := (odds K).sigma fun n => n.divisors
  let f (z : Σ _ : ℕ, ℕ) := (z.2,z.1/z.2)
  have info {z : Σ _ : ℕ, ℕ} (hz : z ∈ A) :
      z.2 ∈ odds K ∧ z.1/z.2 ∈ Ioo 0 (K+1) ∧ z.2*(z.1/z.2)=z.1 := by
    obtain ⟨hn,hd⟩ := mem_sigma.mp hz
    have h₁ := mem_Icc.mp (mem_filter.mp hn).1
    have h₂ := (mem_filter.mp hn).2
    have hdiv := Nat.dvd_of_mem_divisors hd
    have hpos := Nat.pos_of_mem_divisors hd
    have hle := Nat.le_of_dvd (by omega : 0<z.1) hdiv
    have he := Nat.mul_div_cancel' hdiv
    have hodd : z.2%2=1 := by
      have hh := congrArg (·%2) he
      rw [Nat.mul_mod] at hh
      change z.1%2=1 at h₂
      by_contra! h
      rw [show z.2%2=0 by omega,zero_mul] at hh
      omega
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,hle.trans h₁.2⟩,hodd⟩,
      mem_Ioo.mpr ⟨Nat.div_pos hle hpos,by have := Nat.div_le_self z.1 z.2; omega⟩,he⟩
  have hi : Set.InjOn f A := by
    rintro ⟨n,d⟩ hz ⟨m,e⟩ hw h
    have hd : d=e := congrArg Prod.fst h
    have hh : n/d=m/e := congrArg Prod.snd h
    have hn := (info hz).2.2
    have hm := (info hw).2.2
    subst e
    change d*(n/d)=n at hn
    change d*(m/d)=m at hm
    rw [hh,hm] at hn
    subst m
    rfl
  let g (v : ℕ × ℕ) := phiWeight v.1*((v.2 : ℝ)^2)⁻¹
  have line (n : ℕ) (hn : n ∈ odds K) :
      1/(n : ℝ) = ∑ d ∈ n.divisors, g (f ⟨n,d⟩) := by
    have hpos : 0<n := (mem_Icc.mp (mem_filter.mp hn).1).1
    have h : ∑ d ∈ n.divisors, (d.totient : ℝ) = n := by exact_mod_cast Nat.sum_totient n
    calc
      _ = (∑ d ∈ n.divisors, (d.totient : ℝ))/(n : ℝ)^2 := by rw [h]; field_simp
      _ = _ := by
        rw [sum_div]
        apply sum_congr rfl
        intro d hd
        have hc := (info (mem_sigma.mpr ⟨hn,hd⟩ : (⟨n,d⟩ : Σ _ : ℕ, ℕ) ∈ A)).2.2
        have hc' : (d : ℝ)*(n/d : ℕ) = n := by exact_mod_cast hc
        change (d.totient : ℝ)/(n : ℝ)^2 = phiWeight d*(((n/d : ℕ) : ℝ)^2)⁻¹
        unfold phiWeight
        rw [← hc',mul_pow]
        ring
  have hsub : A.image f ⊆ odds K ×ˢ Ioo 0 (K+1) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨(info hz).1,(info hz).2.1⟩
  calc
    _ = ∑ z ∈ A, g (f z) := by rw [sum_sigma]; exact sum_congr rfl line
    _ = ∑ z ∈ A.image f, g z := (sum_image hi).symm
    _ ≤ ∑ z ∈ odds K ×ˢ Ioo 0 (K+1), g z := sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => by dsimp [g,phiWeight]; positivity)
    _ = (∑ d ∈ odds K, phiWeight d)*∑ k ∈ Ioo 0 (K+1), ((k : ℝ)^2)⁻¹ := by
      simp only [sum_product,g,← mul_sum,← sum_mul]
    _ ≤ _ := by
      rw [mul_comm (2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun i _ => by unfold phiWeight; positivity)
      simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 (K+1))

theorem weight_lower (L : ℕ) :
    (harmonic L : ℝ)/4-1 ≤ ∑ b ∈ denoms (2*L+1), phiWeight b := by
  let K := 2*L+1
  have he : odds K = insert 1 (denoms K) := by
    ext x
    simp only [odds,denoms,mem_filter,mem_insert,mem_Icc]
    dsimp [K]
    omega
  have h₁ : 1 ∉ denoms K := by simp [denoms]
  have hdiv := divisor_bound K
  have hw : phiWeight 1=1 := by norm_num [phiWeight]
  have hwK : (∑ d ∈ odds K, phiWeight d) = 1+∑ d ∈ denoms K, phiWeight d := by rw [he,sum_insert h₁,hw]
  rw [hwK] at hdiv
  have hsub : (range L).image (fun j : ℕ => (2*j+1 : ℕ)) ⊆ odds K := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have hh := mem_range.mp hj
    simp only [odds,mem_filter,mem_Icc,K]; omega
  have hi : Set.InjOn (fun j : ℕ => 2*j+1) (range L) := by intro a _ b _ h; change 2*a+1=2*b+1 at h; omega
  have hH : (harmonic L : ℝ)/2 ≤ ∑ n ∈ odds K, 1/(n : ℝ) := by
    calc
      _ = ∑ j ∈ range L, 1/(2*((j : ℝ)+1)) := by
        simp [harmonic,div_eq_mul_inv,mul_inv_rev,← sum_mul]
        <;> ring
      _ ≤ ∑ j ∈ range L, 1/((2*j+1 : ℕ) : ℝ) := by
        apply sum_le_sum
        intro j _
        push_cast
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        linarith
      _ = ∑ n ∈ (range L).image (fun j : ℕ => (2*j+1 : ℕ)), 1/(n : ℝ) := (sum_image (f := fun n : ℕ => 1/(n : ℝ)) hi).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  linarith

#print axioms weight_lower
#print axioms class_card
#print axioms divisor_bound
end Arxiv.«2501.03234».ThetaOddTotientMass
