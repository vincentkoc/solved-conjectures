import SubprimeTwoRunCertificate

/-! A short postfix encoding for the explicit subdivision certificate.
The letters t,s,p,q,u,v select an axis and the next character gives the cut, offset from A.
The symbols + and - are strict sign leaves. A star is a surviving parameter cell. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

namespace Plan

def readAxis : Char → Option Axis
  | 't' => some .t | 's' => some .s | 'p' => some .p | 'q' => some .q
  | 'u' => some .u | 'v' => some .v | _ => none

def readChar (st : Option Axis × List Plan) (c : Char) : Option Axis × List Plan :=
  match st.1 with
  | some i =>
    match st.2 with
    | r::l::rest => (none,.split i (c.toNat-'A'.toNat) l r :: rest)
    | _ => (none,[.fail])
  | none =>
    match c with
    | '+' => (none,.positive::st.2)
    | '-' => (none,.negative::st.2)
    | '*' => (none,.single::st.2)
    | ch => (readAxis ch,st.2)

def unpack (s : String) : Plan :=
  match s.toList.foldl readChar (none,[]) with
  | (none,[p]) => p
  | _ => .fail

end Plan

end Arxiv.«1207.5099».TwoRun
