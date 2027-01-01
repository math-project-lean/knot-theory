import OutgoingRetainedCross
import MapEvaluation036
import NativeComparison036
import FullGreen036
import BoxInteger036
import BoxEvaluation036
import BoxCenter036
import PositiveBox036
import ScalarCohomology036
import PairMaps036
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

@[reducible] private def sphereTopologyM : TopologicalSpace TauCeti.Sphere2 :=
  inferInstanceAs (TopologicalSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
@[reducible] private def coreTopologyM (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    TopologicalSpace (CapInteriorCore x d) :=
  inferInstanceAs (TopologicalSpace ↥(SourceIntrinsicCollarClamp.capClampCore x d))

attribute [local instance] sphereTopologyM coreTopologyM

local notation "Ω" => (Σ₂ × Σ₂)
open P040Sphere

open SourceCapClockwiseDeck SourceActualCapMembraneCycle
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (e f : CapSlitCoverFiber x d n) {p q : CapSurface x} (γ : Path p p) (η : Path q q)
local notation "amp₀" => (capIntersectionAmplitude x d)
local notation "K₀" => (coincidences x d n hn e f γ η)
local notation "φ₀" => (capFiniteAngularSphereMap x d n hn e amp₀
  (capIntersectionAmplitude_pos x d) (capIntersectionAmplitude_bound x d) γ)
local notation "ψ₀" => (capFiniteAngularSphereMap x d n hn f (2 * amp₀)
  (capIntersectionDouble_pos x d) (capIntersectionDouble_bound x d) η)

theorem pole_param (bc : ↥(sharedSheets x d n e f)) :
    let z := polePairs x d n hn e f γ η bc
    ∃ i : C(E4,Ω),
      (∀ v, i v ∈ K₀ ↔ v = 0) ∧ i 0 = z.val ∧
      (∀ ha : MapsTo i {(0:E4)}ᶜ {z.val}ᶜ,
        supportMap coeff 4 {0} {z.val} i ha unitFour =
          (if bc.val.1 = bc.val.2 then (1:ℤ) else -1) •
            chartPointClass (X:=Ω) (E:=E4) 4 (actualSourceChart z.val) z.val
              (actualSourceChart_mem z.val) PD04.literalFourClass) ∧
      (pairMap x d n hn e f γ η).comp i =
        shiftPair (sheetInc x d n hn (capFiniteBodyIndex x d n e bc.val.1))
          (diskPiece x d γ amp₀ bc.val.1 leftC) (diskPiece x d η (2 * amp₀) bc.val.2 rightC) := by
  let z := polePairs x d n hn e f γ η bc
  obtain ⟨F,h0,h1,hF⟩ := disk_slide x d γ bc.val.1
  obtain ⟨G,k0,k1,hG⟩ := disk_slide x d η bc.val.2
  let i := tslice F G 0
  have hi : i 0 = z.val :=
    ((diskPair_hit F G _ _ hF hG 0 0 _ _).mpr ⟨rfl,rfl,rfl⟩).trans
      (polePairs_apply x d n hn e f γ η bc).symm
  refine ⟨i,?_,hi,slice_push F G _ _ h1 k1 hF hG z.val
    (polePairs_apply x d n hn e f γ η bc),?_⟩
  · intro v
    constructor
    · intro hv
      obtain ⟨p,hp⟩ := (polePairs x d n hn e f γ η).surjective ⟨i v,hv⟩
      have he : (polePairs x d n hn e f γ η p).val = i v := congrArg Subtype.val hp
      exact ((diskPair_hit F G _ _ hF hG 0 v p.val.1 p.val.2).mp
        (he.symm.trans (polePairs_apply x d n hn e f γ η p))).1
    · rintro rfl
      exact hi.symm ▸ z.property
  · exact switch_origin x d n hn e f γ η bc i
      (fun v => h0 n hn e amp₀ (capIntersectionAmplitude_pos x d) (capIntersectionAmplitude_bound x d) _)
      (fun v => k0 n hn f (2*amp₀) (capIntersectionDouble_pos x d) (capIntersectionDouble_bound x d) _)

#print axioms pole_param
end Knot036.Membrane
end
