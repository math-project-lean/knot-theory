import P040DG03ActualTube
import DG11R1013ActualSigma

universe uRaw36

/-! The actual original GP03 Sigma and its original DG02 tangent tube.
The raw ASD data and the PD06 positive surface class are retained. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
open Set Function Filter Bundle Manifold CategoryTheory DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GP01 Geometry.GP02 Geometry.GP03 GC02 DG01 DG01.RationalCap
open PD05 PD06 GC11 DG07 P040DG03
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)

abbrev sigmaTop : TopCat.{0} := TopCat.of (OriginalSigma x d raw.completion)
local instance : ChartedSpace (PD04.V 2) (OriginalSigma x d raw.completion) :=
  originalSigmaChartedSpace x d raw.completion
local instance : IsManifold 𝓘(ℝ,PD04.V 2) ∞ (OriginalSigma x d raw.completion) :=
  originalSigmaIsManifold x d raw.completion (actualGP01 x d n raw)
local instance : CompactSpace (OriginalSigma x d raw.completion) :=
  originalSigma_compact x d raw.completion
local instance : T2Space (OriginalSigma x d raw.completion) :=
  originalSigmaHausdorff x d raw.completion

def originalSigmaMetric :
    GC02Data (M:=OriginalSigma x d raw.completion) (B:=OriginalSigma x d raw.completion)
      𝓘(ℝ,PD04.V 2) 𝓘(ℝ,PD04.V 2) none raw :=
  buildGC02 𝓘(ℝ,PD04.V 2) 𝓘(ℝ,PD04.V 2) (Or.inl (by simp [PD04.V])) none raw

theorem originalSigmaMetric_retains_raw :
    (originalSigmaMetric x d n raw).retainedPhysical = raw :=
  (originalSigmaMetric x d n raw).physical_unchanged

def originalSigmaNativeCover :
    GC07Data 𝓘(ℝ,PD04.V 2) 2 (originalSigmaMetric x d n raw).metric
      univ univ ∅ (fun _ => 0) :=
  Classical.choice (closedNativeGC07 (by simp [PD04.V])
    (originalSigmaMetric x d n raw).metric
    (originalSigmaMetric x d n raw).metric_smooth
    (originalSigmaMetric x d n raw).metric_symm
    (originalSigmaMetric x d n raw).metric_pos)

def originalSigmaExponentialPair : DG02Data (originalSigmaNativeCover x d n raw) :=
  Classical.choice (DG02.buildDG02 (originalSigmaNativeCover x d n raw)
    (originalSigmaMetric x d n raw).metric_smooth
    (originalSigmaMetric x d n raw).metric_symm
    (originalSigmaMetric x d n raw).metric_pos isCompact_univ)

def originalSigmaTube : Set (sigmaTop x d n raw × sigmaTop x d n raw) :=
  nativeTube (originalSigmaExponentialPair x d n raw)

theorem originalSigmaTube_open : IsOpen (originalSigmaTube x d n raw) :=
  nativeTube_open (originalSigmaExponentialPair x d n raw)

theorem originalSigmaTube_diagonal (p : sigmaTop x d n raw) :
    (p,p) ∈ originalSigmaTube x d n raw :=
  nativeTube_contains (originalSigmaExponentialPair x d n raw) ⟨p,mem_univ p⟩

def originalSigmaProjectionHomotopy :
    TopCat.Homotopy (tubeFirst (originalSigmaTube x d n raw))
      (tubeSecond (originalSigmaTube x d n raw)) :=
  nativeProjectionHomotopy (Y:=sigmaTop x d n raw) (I:=𝓘(ℝ,PD04.V 2))
    (originalSigmaExponentialPair x d n raw)
    (originalSigmaMetric x d n raw).metric_smooth
    (originalSigmaMetric x d n raw).metric_symm
    (originalSigmaMetric x d n raw).metric_pos

def originalSigmaOrientation : SmoothOrientation (n:=2) (sigmaTop x d n raw) :=
  Classical.choose (PD06.actual.originalClosedSurface x d n raw)

theorem originalSigmaOrientation_ray (q : sigmaTop x d n raw) (w : Fin 2 → PD04.V 2) :
    0 < (originalSigmaOrientation x d n raw).topForm q w ↔
      actualSigmaRay x d raw.completion (actualGP01 x d n raw) q w :=
  (Classical.choose_spec (PD06.actual.originalClosedSurface x d n raw)).1 q w

def originalSigmaFundamentalClass : AbsoluteH (sigmaTop x d n raw) 2 :=
  Classical.choose (Classical.choose_spec (PD06.actual.originalClosedSurface x d n raw)).2

theorem originalSigmaFundamentalClass_positive (p : sigmaTop x d n raw) :
    (absoluteRestriction (sigmaTop x d n raw) 2 {p}).hom
      (originalSigmaFundamentalClass x d n raw) =
      trueTwoPointOrientation (surfacePointChart (originalSigmaOrientation x d n raw))
        (surfacePointChart_source (originalSigmaOrientation x d n raw)) p :=
  (Classical.choose_spec (Classical.choose_spec
    (PD06.actual.originalClosedSurface x d n raw)).2).1 p

theorem originalSigmaPositiveSupportFamily :
    CofinalSignedHulls 2 (univ : Set (sigmaTop x d n raw))
      (trueTwoPointOrientation (surfacePointChart (originalSigmaOrientation x d n raw))
        (surfacePointChart_source (originalSigmaOrientation x d n raw))) :=
  (Classical.choose_spec (Classical.choose_spec
    (PD06.actual.originalClosedSurface x d n raw)).2).2.1

theorem originalSigmaTube_compact_support
    (C : PD07Reentry1056.CompactSupportIndex (sigmaTop x d n raw)) :
    ∃ Z : PD07Reentry1056.CompactSupportIndex
        (TopCat.of (sigmaTop x d n raw × sigmaTop x d n raw)),
      (fun p : sigmaTop x d n raw => (p,p)) '' C.val ⊆ interior Z.val ∧
      Z.val ⊆ originalSigmaTube x d n raw :=
  compactDiagonalSupport (sigmaTop x d n raw) (originalSigmaTube x d n raw)
    (originalSigmaTube_open x d n raw) (originalSigmaTube_diagonal x d n raw) C

#print axioms originalSigmaExponentialPair
#print axioms originalSigmaProjectionHomotopy
#print axioms originalSigmaFundamentalClass_positive
#print axioms originalSigmaPositiveSupportFamily
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
