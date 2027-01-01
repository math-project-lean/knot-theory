import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10NativeFilledWedge
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC04
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Manifold Set
open scoped Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01 SC04 SC09
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "IF" => 𝓡∂ 4

/-- On the filled original manifold (including its boundary) this top form is
the ordinary wedge with conjugation in the first slot only. -/
def originalFilledFirstProduct (p : Fin 5) (a : OmegaF x d n hn p.val)
    (b : OmegaF x d n hn (4-p.val)) : OmegaF x d n hn 4 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact filledWedgeFour (M:=Fc) IF p (smoothFirstConj IF p.val a) b

/-- Actual pre-quotient pairing, independent of the compact regularization. -/
def originalFilledFirstValue (p : Fin 5) (a : Erel x d n hn p.val)
    (b : OmegaF x d n hn (4-p.val)) : ℂ :=
  originalMixedScale n * (actualSC09 x d n hn).TF (originalFilledFirstProduct x d n hn p a.val b)

theorem originalFilledFirstValue_literal (p : Fin 5) (a : Erel x d n hn p.val)
    (b : OmegaF x d n hn (4-p.val)) : originalFilledFirstValue x d n hn p a b =
    ((((-1 : ℝ) / (n : ℝ)) : ℝ) : ℂ) * actualTF x d n hn (originalFilledFirstProduct x d n hn p a.val b) := rfl

#print axioms originalFilledFirstProduct
#print axioms originalFilledFirstValue_literal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
