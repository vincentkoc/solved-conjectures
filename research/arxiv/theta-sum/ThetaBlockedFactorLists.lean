import Mathlib.Data.List.Pairwise
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! A list whose every pair exceeds a multiplicative capacity has a large squared product. -/
namespace Arxiv.«2501.03234».ThetaBlockedFactorLists

def blocked (H : ℕ) (l : List ℕ) := l.Pairwise fun a b => H<a*b

theorem bound (H : ℕ) (l : List ℕ) (h : blocked H l) (len : 2≤l.length) : H^l.length<l.prod^2 := by
  match l with
  | [] => simp at len
  | [_] => simp at len
  | [a,b] =>
    have ab := (List.pairwise_cons.mp h).1 b (by simp)
    simpa only [List.length_cons,List.length_nil,List.prod_cons,List.prod_nil,mul_one] using
      Nat.pow_lt_pow_left ab (by decide : (2:ℕ)≠0)
  | [a,b,c] =>
    have ab := (List.pairwise_cons.mp h).1 b (by simp)
    have ac := (List.pairwise_cons.mp h).1 c (by simp)
    have bc := (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).1 c (by simp)
    have p : H*H*H<(a*b)*(a*c)*(b*c) := by gcongr
    simpa only [List.length_cons,List.length_nil,List.prod_cons,List.prod_nil,mul_one] using
      (show H^3<(a*(b*c))^2 by nlinarith only [p])
  | a::b::c::d::t =>
    have ab := (List.pairwise_cons.mp h).1 b (by simp)
    have rem := bound H (c::d::t) ((List.pairwise_cons.mp (List.pairwise_cons.mp h).2).2)
      (by simp)
    have step : H^2*H^(c::d::t).length<(a*b)^2*(c::d::t).prod^2 := by gcongr
    change H^((c::d::t).length+1+1)<(a*(b*(c::d::t).prod))^2
    rw [pow_succ,pow_succ]
    nlinarith only [step]
termination_by l.length

end Arxiv.«2501.03234».ThetaBlockedFactorLists
#print axioms Arxiv.«2501.03234».ThetaBlockedFactorLists.bound
