import SC24ZeroComparison
import SC24LowerRelativeWedge
import SC24Comparison
import SC24HighDegree

/-! Literal scalar wedge in every degree of the original four-dimensional
native complex. In degrees above four the target itself is zero, by the
proved original tangent-space dimension bound. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC20Actual SC22 SC22Deck
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

def filledFullWedge : (p q : ℕ) → SC01.OmegaF x d n hn p →
    SC01.OmegaF x d n hn q → SC01.OmegaF x d n hn (p+q)
  | 0,0,a,b => filledZeroWedge x d n hn a b
  | 0,1,a,b => filledLowerWedge x d n hn .s01 a b
  | 1,0,a,b => filledLowerWedge x d n hn .s10 a b
  | 0,2,a,b => filledLowerWedge x d n hn .s02 a b
  | 1,1,a,b => filledLowerWedge x d n hn .s11 a b
  | 2,0,a,b => filledLowerWedge x d n hn .s20 a b
  | 0,3,a,b => filledLowerWedge x d n hn .s03 a b
  | 1,2,a,b => filledLowerWedge x d n hn .s12 a b
  | 2,1,a,b => filledLowerWedge x d n hn .s21 a b
  | 3,0,a,b => filledLowerWedge x d n hn .s30 a b
  | 0,4,a,b => filledTopWedge x d n hn 0 a b
  | 1,3,a,b => filledTopWedge x d n hn 1 a b
  | 2,2,a,b => filledTopWedge x d n hn 2 a b
  | 3,1,a,b => filledTopWedge x d n hn 3 a b
  | 4,0,a,b => filledTopWedge x d n hn 4 a b
  | _,_,_,_ => 0

def relativeFullWedge : (p q : ℕ) → SC01.Erel x d n hn p →
    SC01.OmegaF x d n hn q → SC01.Erel x d n hn (p+q)
  | 0,0,a,b => relativeZeroWedge x d n hn a b
  | 0,1,a,b => relativeLowerWedge x d n hn .s01 a b
  | 1,0,a,b => relativeLowerWedge x d n hn .s10 a b
  | 0,2,a,b => relativeLowerWedge x d n hn .s02 a b
  | 1,1,a,b => relativeLowerWedge x d n hn .s11 a b
  | 2,0,a,b => relativeLowerWedge x d n hn .s20 a b
  | 0,3,a,b => relativeLowerWedge x d n hn .s03 a b
  | 1,2,a,b => relativeLowerWedge x d n hn .s12 a b
  | 2,1,a,b => relativeLowerWedge x d n hn .s21 a b
  | 3,0,a,b => relativeLowerWedge x d n hn .s30 a b
  | 0,4,a,b => SC25.topRelative x d n hn (filledTopWedge x d n hn 0 a.val b)
  | 1,3,a,b => SC25.topRelative x d n hn (filledTopWedge x d n hn 1 a.val b)
  | 2,2,a,b => SC25.topRelative x d n hn (filledTopWedge x d n hn 2 a.val b)
  | 3,1,a,b => SC25.topRelative x d n hn (filledTopWedge x d n hn 3 a.val b)
  | 4,0,a,b => SC25.topRelative x d n hn (filledTopWedge x d n hn 4 a.val b)
  | _,_,_,_ => 0

theorem relativeFullWedge_underlying (p q : ℕ) (a : SC01.Erel x d n hn p)
    (b : SC01.OmegaF x d n hn q) :
    (relativeFullWedge x d n hn p q a b).val = filledFullWedge x d n hn p q a.val b := by
  by_cases h : 4 < p+q
  · exact (filledForm_high_zero x d n hn (p+q) h _).trans
      (filledForm_high_zero x d n hn (p+q) h _).symm
  · have hp : p ≤ 4 := by omega
    have hq : q ≤ 4 := by omega
    interval_cases p <;> interval_cases q <;> first | omega | rfl

def firstFullWedge (p q : ℕ) (a : SC01.Erel x d n hn p)
    (b : SC01.OmegaF x d n hn q) : SC01.Erel x d n hn (p+q) :=
  relativeFullWedge x d n hn p q (conjugateRelative x d n hn p a) b

/-- This is the same original SC10 FIRST product in every top split. -/
theorem firstFullWedge_original (p : Fin 5) (a : SC01.Erel x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val)) :
    Eq.mp (congrArg (fun k => SC01.OmegaF x d n hn k) (topDegreeEq p))
      (firstFullWedge x d n hn p.val (4-p.val) a b).val =
      SC10.originalFilledFirstProduct x d n hn p a.val b := by
  fin_cases p <;> rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
