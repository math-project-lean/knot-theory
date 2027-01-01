import P040CT08PositiveGauge
import P040SurfacePositiveChartTransfer

universe uRaw36
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 6000
open Set Function CategoryTheory Manifold DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040CT08
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.Dots.SharedGeometry
open SourceEndpointContracts SourceActualTwoCapGluing001 SourceCapBranchedCarrier
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031052 GP031054
open DG01 DG01.RationalCap P040DG11 TE09 Geometry.GG02
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "YS" => OriginalSigma x d raw.completion
local instance : ChartedSpace (PD04.V 2) YS := originalSigmaChartedSpace x d raw.completion
local instance : IsManifold (𝓡 2) ∞ YS :=
  (GP031067.actual_closed_surface_law x d n raw).2.1
local instance : T2Space YS := originalSigmaHausdorff x d raw.completion

/-- The unchanged CT09 selected class has the exact positive local mark
in every actual smooth source chart with the original Sigma orientation. -/
theorem selectedClass_positive_chart
    (a : SmoothBaseChart YS) (y : YS) (hy : y ∈ a.val.source)
    (positive : CT01ActualOriginalSurfaceRay.actualSigmaRay x d raw.completion
      (GP031044Record.actual_same_completion x d n raw) y
        (fun k => (a.tangentFrame y).symm (EuclideanSpace.basisFun (Fin 2) ℝ k))) :
    (CT01LiteralIntegralRationalAbsolute.absoluteRestriction 2 {y}).hom
      (CT09Packet.selectedClass x d n raw) =
      chartPointClass 2 a.val y hy PD04.literalPlaneTwo := by
  have h := selectedClass_canonical_positive x d n raw y
  rw [PD06.ct08_absoluteRestriction_eq_point_projection] at h
  have hp : 0 < a.volume (selectedOrientation x d n raw) y :=
    (selectedOrientation_ray x d n raw y _).mpr positive
  exact h.trans (positive_smooth_chart_point_class (selectedOrientation x d n raw) a y hy hp).symm

variable (hn : 0<n) (D7 : GG07Data x d n raw hn)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D5 : GG05Data x d n raw hn g D7.charts.beta)

/-- Literal CP046 zero-ball base-chart gauge. The positive frame is read
from that very ball's original oriented-jet law, with no new premise. -/
theorem actual_zero_ball_base_positive (t : ℝ)
    (y : (TE09.actual x d n raw hn D7).2.Z)
    (b : NE02.ActualDiagonalZeroBall x d n raw hn D7 g D5 t y) :
    (CT01LiteralIntegralRationalAbsolute.absoluteRestriction 2 {y.val}).hom
      (CT09Packet.selectedClass x d n raw) =
      chartPointClass 2 ((TE09ActualNormal.normalAtlas x d n raw hn D7).chart b.val.j).base
        y.val b.property.1.1 PD04.literalPlaneTwo := by
  let a := (TE09ActualNormal.normalAtlas x d n raw hn D7).chart b.val.j
  exact selectedClass_positive_chart x d n raw ⟨a.base,a.base_smooth⟩ y.val
    b.property.1.1 b.property.2.1.2.1

#print axioms selectedClass_positive_chart
#print axioms actual_zero_ball_base_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040CT08
