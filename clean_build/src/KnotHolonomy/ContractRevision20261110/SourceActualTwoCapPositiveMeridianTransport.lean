import KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingPositiveWinding
import KnotHolonomy.ContractRevision20261031.ActualOriginalTubeMeridianTransport

/-!
The exact positive transport needed by the outgoing physical seam gauge.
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

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapPositiveMeridianTransport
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
open SourceOriginalOutgoingPositiveWinding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The existing based product homotopy consumes a positive winding
identity and returns its actual positive transport without a disjunction. -/
theorem puncturedProduct_positive_transport {Y : Type} [TopologicalSpace Y]
    (b : E) (R r : ℝ) (hr : 0 < r) (hrR : r < R)
    (post : C(PuncturedProductBall b R,Y)) (f : C(Circle,PuncturedProductBall b R))
    (hw : FundamentalGroup.mapOfEq
      (basedDirectionMap ((puncturedProductNormal b R).comp f)) (basedDirectionMap_one _)
        positiveClass = positiveClass) :
    ∃ p : Path (post (f 1)) (post (puncturedProductSection b R r hr hrR 1)),
      FundamentalGroup.fundamentalGroupMulEquivOfPath p
        (FundamentalGroup.map (post.comp f) 1 positiveClass) =
          FundamentalGroup.map (post.comp (puncturedProductSection b R r hr hrR)) 1 positiveClass := by
  let sec := puncturedProductSection b R r hr hrR
  let n := (puncturedProductNormal b R).comp f
  let k := post.comp sec
  let H := (ContinuousMap.Homotopy.refl post).comp
    (puncturedProductBasedHomotopy b R r hr hrR f)
  have hy : (k.comp (basedDirectionMap n)) 1 = k 1 := by
    change k (basedDirectionMap n 1) = k 1
    rw [basedDirectionMap_one]
  let p : Path (post (f 1)) (k 1) := (H.evalAt 1).cast rfl hy.symm
  have h := homotopy_based_transport_ofEq H 1 (k 1) hy positiveClass
  have hc := mapOfEq_comp (b := (1 : Circle)) (c := (1 : Circle))
    (f := basedDirectionMap n) (hf := basedDirectionMap_one n) (d := k 1) (k := k) (hk := rfl)
  change FundamentalGroup.mapOfEq (k.comp (basedDirectionMap n)) hy =
    (FundamentalGroup.mapOfEq k rfl).comp
      (FundamentalGroup.mapOfEq (basedDirectionMap n) (basedDirectionMap_one n)) at hc
  change FundamentalGroup.fundamentalGroupMulEquivOfPath p
    (FundamentalGroup.map (post.comp f) 1 positiveClass) =
      FundamentalGroup.mapOfEq (k.comp (basedDirectionMap n)) hy positiveClass at h
  rw [hc, MonoidHom.comp_apply, mapOfEq_rfl] at h
  exact ⟨p, h.trans (congrArg (FundamentalGroup.map k 1) hw)⟩

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
theorem exists_actualOriginalOutgoingTube_positive_transport
    (hPositive : PositiveNormalConvention S) (z : Model 2) (hz : 0 < z 1) :
    let C := S.metricData.normalCharts (surfaceEndPoint true z)
    let b := baseCoordinates (C.chart.symm (originalEndTube (d := d) true z 0))
    ∃ R : ℝ, 0 < R ∧ ∃ hb : EndProductBox S.completion C true b R,
      ∃ delta : ℝ, 0 < delta ∧ ∀ r : ℝ, 0 < r → r < delta →
        ∃ f : C(Circle,PuncturedProductBall b R),
          (∀ w : Circle, (f w).val =
            originalEndTubeProduct S.completion C true z (r • (w : ℂ))) ∧
          (∀ w : Circle, (actualEndProductChart S.completion C true b R hb (f w)).val =
            tubeMap (endKnot (K := K) true) (Circle.exp (z 0), r • circleCoordinates w)) ∧
          ∀ (rho : ℝ) (hrho : 0 < rho) (hrhoR : rho < R),
            ∃ p : Path (actualEndProductChart S.completion C true b R hb (f 1))
              (actualEndProductChart S.completion C true b R hb
                (puncturedProductSection b R rho hrho hrhoR 1)),
              FundamentalGroup.fundamentalGroupMulEquivOfPath p
                (FundamentalGroup.map ((actualEndProductChart S.completion C true b R hb).comp f)
                  1 positiveClass) =
                FundamentalGroup.map ((actualEndProductChart S.completion C true b R hb).comp
                  (puncturedProductSection b R rho hrho hrhoR)) 1 positiveClass := by
  obtain ⟨R, hR, hb, delta, hdelta, hlocal⟩ :=
    exists_actualOriginalTube_normalMeridian_transport S hS true z hz
  obtain ⟨hJ, Rw, hRw, hcw, hew, hwinding⟩ :=
    exists_actualOriginalOutgoingNormal_positive_winding S hS hPositive z hz
  let C := S.metricData.normalCharts (surfaceEndPoint true z)
  let b := baseCoordinates (C.chart.symm (originalEndTube (d := d) true z 0))
  let fn := originalEndNormalComplexMap S.completion C true z
  let J := originalEndNormalComplexDerivative S.completion C true z
  refine ⟨R, hR, hb, min delta Rw, lt_min hdelta hRw, ?_⟩
  intro r hr hrd
  have hrl : r < delta := hrd.trans_le (min_le_left _ _)
  have hrw : r < Rw := hrd.trans_le (min_le_right _ _)
  obtain ⟨f, hf, hread, _⟩ := hlocal r hr hrl
  refine ⟨f, hf, hread, ?_⟩
  intro rho hrho hrhoR
  apply puncturedProduct_positive_transport b R rho hrho hrhoR
    (actualEndProductChart S.completion C true b R hb) f
  have hn : (puncturedProductNormal b R).comp f =
      derivativeCircleMap fn J hJ Rw r hr hrw hcw hew := by
    apply ContinuousMap.ext
    intro w
    apply Subtype.ext
    change (f w).val.2 = fn (r • (w : ℂ))
    rw [hf w]
    exact originalEndTubeProduct_normal S.completion C true z (r • (w : ℂ))
  rw [hn]
  exact (hwinding r hr hrw).2

#print axioms puncturedProduct_positive_transport
#print axioms exists_actualOriginalOutgoingTube_positive_transport
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapPositiveMeridianTransport
