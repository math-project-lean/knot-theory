import PatchIndex036
import TopTest036
import NativeHomotopy036
import GridTests036
import TraceTerms036
import JoinedCells036
import SmoothPrimitive036
import SliceFrame036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Knot036.Membrane
open CategoryTheory CategoryTheory.Limits Topology Set Function
open scoped BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open KnotHolonomy.ProofContracts20261013.Classical
open DifferentialGeometry.Topology
open SourceCapBranchedCarrier SourceActualCapNormalCharts
open SourceCapFiniteLocalNormal SourceCapFiniteRepresentativeLocation SourceCapAngularSphereClass
open SourceCapSmallConePair SourceCapSignedGaussPairing001 SourcePinchedMayerNaturality001
open SourceOriginalCircleTorus001 SourceOriginalRationalTorus001
open SourceIntegralChainQInterface001 SourceOriginalClockProduct001
open SourceOriginalCubeFourClass001 SourceOriginalCubeMayerEvaluation001
open SourceOriginalCubeComplexEvaluation001 SourceAmbientLocalToSphereIso001
open SourceOriginalCubeSphereNormalization001 SourceSquarePositiveClockBoundary001
open SourceCapRawChartPair SourceSphereMembraneCycle001

open KnotHolonomy.Dots.SharedGeometry P040MP07 P040DG11 P040DG11.Coefficient DG01 DG01.RationalCap PD05 PD06 P040DG03 P040DG06 DG07 Metric

open SourceCapAngularNormalBox SourceCapSmallRadialBody SourceActualCapSlitSheets SourceCapOriginBall
open KnotHolonomy.Dots.SharedGeometry
local notation "Σ₂" => (↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
local notation "Z₂" => (↥ComplexUnitDisk)

@[reducible] private def sphereTopologyM : TopologicalSpace TauCeti.Sphere2 :=
  inferInstanceAs (TopologicalSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
@[reducible] private def coreTopologyM (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    TopologicalSpace (CapInteriorCore x d) :=
  inferInstanceAs (TopologicalSpace ↥(SourceIntrinsicCollarClamp.capClampCore x d))

attribute [local instance] sphereTopologyM coreTopologyM

local notation "Ω" => (Σ₂ × Σ₂)
open P040Sphere

variable (F G : C(unitInterval × Z₂, Σ₂)) (b c : Bool)

theorem slice_push
    (hF : ∀ u, (F (1,u)).val = poleModel b u.val)
    (hG : ∀ u, (G (1,u)).val = poleModel c u.val)
    (hf : ∀ s u k, F (s,u) = pole k ↔ u.val = 0 ∧ k = b)
    (hg : ∀ s u k, G (s,u) = pole k ↔ u.val = 0 ∧ k = c)
    (z : Ω) (hz : z = (pole b,pole c))
    (ha : MapsTo (tslice F G 0) {(0:E4)}ᶜ {z}ᶜ) :
    supportMap coeff 4 {0} {z} (tslice F G 0) ha unitFour =
      (if b = c then (1:ℤ) else -1) •
        chartPointClass (X:=Ω) 4 (actualSourceChart z) z (actualSourceChart_mem z) PD04.literalFourClass := by
  have hav (s : unitInterval) : MapsTo (tslice F G s) {(0:E4)}ᶜ {z}ᶜ := by
    intro v hv he
    exact hv ((diskPair_hit F G b c hf hg s v b c).mp
      ((show diskPair F G (s,v) = z from he).trans hz)).1
  have hz₁ : tslice F G 1 0 = z :=
    ((diskPair_hit F G b c hf hg 1 0 b c).mpr ⟨rfl,rfl,rfl⟩).trans hz.symm
  have he := support_homotopy _ _ ha (hav 1) (diskPair F G)
    (fun _ => rfl) (fun _ => rfl) (fun s _ hv => hav s hv)
  obtain ⟨L,hd,hs⟩ := pole_deriv F G b c hF hG z.1 z.2
  have hl := signed_germ _ z (hav 1) hz₁ (actualSourceChart z) (actualSourceChart_mem z) L hd
  rw [he,hl,hs]

#print axioms slice_push
end Knot036.Membrane
end
