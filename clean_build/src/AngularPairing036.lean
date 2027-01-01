import TargetBackBound
import ActualCycle036
import ShufflePair036
import OneContribution036

universe uRaw36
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

local notation "P₀" => (pairMap x d n hn e f γ η)
local notation "F₀" => (coincidences_finite x d n hn e f γ η)
local notation "J₀" => (pair_avoid x d n hn e f γ η)
local notation "A₀" => (supportMap coeff 4 K₀ actualDiagonal P₀ J₀)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "τ₀" => (originalAmbientThomEvaluation x d n hn raw)
local notation "T₀" => (TopCat.of Σ₂)
local notation "s₀" => (originalSphereChain)
local notation "c₀" => (absoluteShuffleClass22 T₀ T₀ s₀ s₀ originalSphereChain_closed originalSphereChain_closed)
local notation "Q₀" => (fun b => (↑(capSignedSourceForm x b (loopClassZ γ) (loopClassZ η)) : ℚ))
local notation "σ₀" => (capClockwiseSlitIndex x d n)
open scoped Classical
@[reducible] private def sphereT1M : T1Space TauCeti.Sphere2 :=
  inferInstanceAs (T1Space Σ₂)
attribute [local instance] sphereT1M

local notation "D₀" => ((if e = f then Q₀ false + Q₀ true else 0) -
      (if e = σ₀ f then Q₀ true else 0) - (if σ₀ e = f then Q₀ false else 0))
local notation "α₀" => ((HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom
  (capCycle x d n hn e γ))
local notation "β₀" => ((HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom
  (capCycle x d n hn f η))

theorem all_contributions (h : ActualPairingRealizationGoal) :
    τ₀ (A₀ ((absoluteRestriction Ω 4 K₀).hom c₀)) = D₀ := by
  letI : DecidableEq ↥K₀ := Classical.typeDecidableEq _
  letI : Fintype ↥K₀ := (F₀).fintype
  let ev := (τ₀).comp A₀
  let w := (absoluteRestriction Ω 4 K₀).hom c₀
  let value := fun p : ↥K₀ => ev (finitePointContribution coeff (X:=Ω) 4 K₀ F₀ p
    ((absoluteRestriction Ω 4 {p.val}).hom c₀))
  refine (finite_support_evaluation_sum coeff (X:=Ω) 4 K₀ F₀ ev w).trans ?_
  refine Eq.trans (b:=∑ p, value p) ?_
    (pole_sum x d n hn e f γ η value Q₀ (slit_inj x d n) (contribution_value x d n hn e f γ η raw h))
  apply Finset.sum_congr rfl
  intro z hz
  exact congrArg (fun u => ev (finitePointContribution coeff (X:=Ω) 4 K₀ F₀ z u))
    (absoluteRestriction_support_point (TopCat.of Ω) K₀ z 4 c₀)

theorem angular_pairing (raw₀ : ASDSetup.Raw.{uRaw36} d.disk n x.omega) (h : ActualPairingRealizationGoal) :
    originalIntersectionPairing x d n hn α₀ β₀ = (↑(D₀ : ℚ) : ℂ) := by
  have he := shuffled_pairing x d n hn e f γ η raw₀
  have hl :
      (HomologicalComplex.homologyMap (qPush (TopCat.ofHom (firstMap x d n hn e γ))) 2).hom
       DG08.currentPositiveSphereGenerator = α₀ :=
    cap_cycle_eq x d n hn e γ amp₀ (capIntersectionAmplitude_pos x d) (capIntersectionAmplitude_bound x d)
  have hr :
      (HomologicalComplex.homologyMap (qPush (TopCat.ofHom (secondMap x d n hn f η))) 2).hom
       DG08.currentPositiveSphereGenerator = β₀ :=
    cap_cycle_eq x d n hn f η (2 * amp₀) (capIntersectionDouble_pos x d) (capIntersectionDouble_bound x d)
  rw [hl,hr] at he
  exact he.symm.trans (congrArg (fun t : ℚ => (t:ℂ)) (all_contributions x d n hn e f γ η raw₀ h))

#print axioms all_contributions
#print axioms angular_pairing
end Knot036.Membrane
end
