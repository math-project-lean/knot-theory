import KnotHolonomy.ContractRevision20261110.SourceOriginalIncomingPositiveWinding001
import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapPositiveMeridianTransport

/-!
The exact positive transport needed by the incoming physical seam gauge.
The existing actual tube theorem supplies its radius, punctured product
chart, physical readback and circle. Its former sign disjunction is not
re-proved: that same circle is restricted to the already proved positive
winding radius, and the already constructed bounded product homotopy is
reused. The resulting path transports to the positive original normal
generator, with its actual moving basepoint retained.

PositiveNormalConvention is the existing original SOURCE premise. This
does not assert a new global gauge or omit its period/descent obligations.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
open Set Function Filter Manifold Topology
open scoped Topology Manifold ContDiff unitInterval

namespace KnotHolonomy.ContractRevision20261110.SourceOriginalIncomingPositiveTransport001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Topology.FourPuncturedPlaneBasedMaps
open KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint
open KnotHolonomy.ContractRevision20261031
open ActualOriginalEndPuncturedChart ActualOriginalTubeMeridianTransport
open ActualOriginalEndNormalWinding FixedPuncturedProductWinding
open SourceOriginalIncomingPositiveWinding001 SourceActualTwoCapPositiveMeridianTransport

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
theorem exists_actualOriginalIncomingTube_positive_transport
    (hPositive : PositiveNormalConvention S) (z : Model 2) (hz : 0 < z 1) :
    let C := S.metricData.normalCharts (surfaceEndPoint false z)
    let b := baseCoordinates (C.chart.symm (originalEndTube (d := d) false z 0))
    ∃ R : ℝ, 0 < R ∧ ∃ hb : EndProductBox S.completion C false b R,
      ∃ delta : ℝ, 0 < delta ∧ ∀ r : ℝ, 0 < r → r < delta →
        ∃ f : C(Circle,PuncturedProductBall b R),
          (∀ w : Circle, (f w).val =
            originalEndTubeProduct S.completion C false z (r • (w : ℂ))) ∧
          (∀ w : Circle, (actualEndProductChart S.completion C false b R hb (f w)).val =
            tubeMap (endKnot (K := K) false) (Circle.exp (z 0), r • circleCoordinates w)) ∧
          ∀ (rho : ℝ) (hrho : 0 < rho) (hrhoR : rho < R),
            ∃ p : Path (actualEndProductChart S.completion C false b R hb (f 1))
              (actualEndProductChart S.completion C false b R hb
                (puncturedProductSection b R rho hrho hrhoR 1)),
              FundamentalGroup.fundamentalGroupMulEquivOfPath p
                (FundamentalGroup.map ((actualEndProductChart S.completion C false b R hb).comp f)
                  1 positiveClass) =
                FundamentalGroup.map ((actualEndProductChart S.completion C false b R hb).comp
                  (puncturedProductSection b R rho hrho hrhoR)) 1 positiveClass := by
  obtain ⟨R, hR, hb, delta, hdelta, hlocal⟩ :=
    exists_actualOriginalTube_normalMeridian_transport S hS false z hz
  obtain ⟨hJ, Rw, hRw, hcw, hew, hwinding⟩ :=
    exists_actualOriginalIncomingNormal_positive_winding S hS hPositive z hz
  let C := S.metricData.normalCharts (surfaceEndPoint false z)
  let b := baseCoordinates (C.chart.symm (originalEndTube (d := d) false z 0))
  let fn := originalEndNormalComplexMap S.completion C false z
  let J := originalEndNormalComplexDerivative S.completion C false z
  refine ⟨R, hR, hb, min delta Rw, lt_min hdelta hRw, ?_⟩
  intro r hr hrd
  have hrl : r < delta := hrd.trans_le (min_le_left _ _)
  have hrw : r < Rw := hrd.trans_le (min_le_right _ _)
  obtain ⟨f, hf, hread, _⟩ := hlocal r hr hrl
  refine ⟨f, hf, hread, ?_⟩
  intro rho hrho hrhoR
  apply puncturedProduct_positive_transport b R rho hrho hrhoR
    (actualEndProductChart S.completion C false b R hb) f
  have hn : (puncturedProductNormal b R).comp f =
      derivativeCircleMap fn J hJ Rw r hr hrw hcw hew := by
    apply ContinuousMap.ext
    intro w
    apply Subtype.ext
    change (f w).val.2 = fn (r • (w : ℂ))
    rw [hf w]
    exact originalEndTubeProduct_normal S.completion C false z (r • (w : ℂ))
  rw [hn]
  exact (hwinding r hr hrw).2

#print axioms exists_actualOriginalIncomingTube_positive_transport
end KnotHolonomy.ContractRevision20261110.SourceOriginalIncomingPositiveTransport001
