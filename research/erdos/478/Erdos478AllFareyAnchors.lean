import Erdos478MixedAnchorUnion

/-! # All reduced fractions in a denominator box as actual factorial starts -/
namespace Erdos478.RisingOverlaps
open Finset AnchorQuotients
open scoped Classical
noncomputable section

def farey (Q : ℕ) : Finset (Σ _ : ℕ,ℕ) := (Icc 2 Q).sigma fun q => (range q).filter (q.Coprime ·)

theorem farey_card (Q : ℕ) : (farey Q).card=∑ q∈Icc 2 Q,q.totient := by
  rw [farey,card_sigma]
  rfl

theorem farey_spec {Q : ℕ} (x : farey Q) :
    2≤x.val.1 ∧ x.val.1≤Q ∧ 0<x.val.2 ∧ x.val.2<x.val.1 ∧ x.val.2.Coprime x.val.1 := by
  have mem := mem_sigma.mp x.prop
  obtain ⟨lo,hi⟩ := mem_Icc.mp mem.1
  obtain ⟨lt,red⟩ := mem_filter.mp mem.2
  refine ⟨lo,hi,?_,mem_range.mp lt,red.symm⟩
  by_contra! zero
  have z : x.val.2=0 := by omega
  rw [z,Nat.coprime_zero_right] at red
  omega

def fractionAnchor {p : ℕ} [Fact p.Prime] (m q : ℕ) (mp : 0<m) (mq : m<q) (qp : q<p)
    (red : m.Coprime q) : Anchor 1 0 p :=
  { Anchor.ofFraction m q mp mq qp red 1 with valuation := Nat.factorization_one_right q }

theorem floor_strict {p q : ℕ} (qpos : 0<q) (qp : q≤p) : StrictMono (fun m => m*p/q) := by
  apply strictMono_nat_of_lt_succ
  intro m
  change m*p/q+1≤(m+1)*p/q
  rw [←Nat.add_div_right _ qpos, Nat.add_mul,one_mul]
  exact Nat.div_le_div_right (Nat.add_le_add_left qp _)

def fromFarey {p Q : ℕ} [Fact p.Prime] (qp : Q<p) (x : farey Q) : Anchor 1 0 p :=
  let h := farey_spec x
  fractionAnchor x.val.2 x.val.1 h.2.2.1 h.2.2.2.1 (h.2.1.trans_lt qp) h.2.2.2.2

theorem farey_injective {p Q : ℕ} [Fact p.Prime] (qp : Q<p) : Function.Injective (fromFarey qp) := by
  rintro ⟨⟨q,m⟩,hm⟩ ⟨⟨r,n⟩,hn⟩ eq
  have den : q=r := congrArg Anchor.q eq
  subst r
  have lo : 2≤q := (farey_spec ⟨⟨q,m⟩,hm⟩).1
  have hi : q≤Q := (farey_spec ⟨⟨q,m⟩,hm⟩).2.1
  have m_eq := (floor_strict (by omega : 0<q) (hi.trans qp.le)).injective
    (show m*p/q=n*p/q from congrArg Anchor.s eq)
  subst n
  rfl

def allAnchors {p Q : ℕ} [Fact p.Prime] (qp : Q<p) : Finset (Anchor 1 0 p) := (farey Q).attach.image (fromFarey qp)

theorem allAnchors_card {p Q : ℕ} [Fact p.Prime] (qp : Q<p) : (allAnchors qp).card=∑ q∈Icc 2 Q,q.totient := by
  rw [allAnchors,card_image_of_injective _ (farey_injective qp),card_attach,farey_card]

theorem floor_valid {m q p h : ℕ} (mq : m<q) (room : q*h<p) : m*p/q+h<p := by
  have qpos : 0<q := by omega
  have next := Nat.mul_le_mul_right p (Nat.succ_le_of_lt mq)
  rw [Nat.succ_mul] at next
  have bound := Nat.div_mul_le_self (m*p) q
  by_contra! no
  have fail := Nat.mul_le_mul_right q no
  rw [Nat.add_mul,mul_comm h q,mul_comm p q] at fail
  omega

theorem allAnchors_valid {p Q h : ℕ} [Fact p.Prime] (qp : Q<p) (room : Q*h<p) (a : Anchor 1 0 p)
    (mem : a∈allAnchors qp) : a.q≤Q ∧ a.s+h<p := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp mem
  have spec := farey_spec x
  exact ⟨spec.2.1,floor_valid spec.2.2.2.1 ((Nat.mul_le_mul_right h spec.2.1).trans_lt room)⟩

theorem full_farey_image {p Q H : ℕ} [Fact p.Prime] (qp : Q<p) (good : ¬Hit 1 0 p Q H)
    (room : Q*H<p) :
    let M := ∑ q∈Icc 2 Q,q.totient
    let D := ((indices (allAnchors qp) H).image (fun i => i.factorial%p)).card
    M*(H+1)≤D+3*M.choose 2 ∧ M*H≤D+2*M.choose 2 := by
  simpa only [←allAnchors_card qp] using
    canonical_mixed_family good (le_refl H) (allAnchors qp) (allAnchors_valid qp room)

#print axioms farey_injective
#print axioms full_farey_image
end
end Erdos478.RisingOverlaps
