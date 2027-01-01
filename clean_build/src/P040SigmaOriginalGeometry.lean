import P040SigmaActualTube
import P040SigmaLocalCubeClasses
import P040SigmaNormalBoxLinear

universe uRaw36

/-! The named later TE07 input is only a normalized rank-two Thom class
on the actual original Sigma tube. Its cap projection is not an input.
The TE06 parameter retains the independent positive product class. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 16000
open Set Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualTwoCapGluing001
open Geometry.GP01 Geometry.GP02 Geometry.GP03 DG01 DG01.RationalCap DG07
open P040SigmaModel PD05 PD06
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "Y" => sigmaTop x d n raw
local instance : ChartedSpace (PD04.V 2) (OriginalSigma x d raw.completion) :=
  originalSigmaChartedSpace x d raw.completion
local instance : IsManifold 𝓘(ℝ,PD04.V 2) ∞ (OriginalSigma x d raw.completion) :=
  originalSigmaIsManifold x d raw.completion (actualGP01 x d n raw)
local instance : CompactSpace (OriginalSigma x d raw.completion) :=
  originalSigma_compact x d raw.completion
local instance : T2Space (OriginalSigma x d raw.completion) :=
  originalSigmaHausdorff x d raw.completion

def originalSigmaPositiveChart (p : Y) : OpenPartialHomeomorph Y (PD04.V 2) :=
  surfacePointChart (originalSigmaOrientation x d n raw) p

theorem originalSigmaPositiveChart_mem (p : Y) :
    p ∈ (originalSigmaPositiveChart x d n raw p).source :=
  surfacePointChart_source (originalSigmaOrientation x d n raw) p

def originalSigmaNormalBox : P040SigmaModel.NormalBoxGeometry Y
    (originalSigmaPositiveChart x d n raw) (originalSigmaTube x d n raw) :=
  positiveNormalBoxGeometry Y (originalSigmaPositiveChart x d n raw)
    (originalSigmaPositiveChart_mem x d n raw) (originalSigmaTube x d n raw)
    (originalSigmaTube_open x d n raw) (originalSigmaTube_diagonal x d n raw)

def originalSigmaNormalFiberGeometry : P040SigmaModel.NormalFiberGeometry Y
    (originalSigmaPositiveChart x d n raw) (originalSigmaTube x d n raw) :=
  (originalSigmaNormalBox x d n raw).normalFiberGeometry Y
    (originalSigmaPositiveChart x d n raw) (originalSigmaPositiveChart_mem x d n raw)

def originalSigmaNormalFiberPair (p : Y) : planeModelPair ⟶
    normalTubePair Y (originalSigmaTube x d n raw) :=
  P040SigmaModel.normalFiberPair Y (originalSigmaPositiveChart x d n raw)
    (originalSigmaNormalFiberGeometry x d n raw) p


#print axioms originalSigmaNormalBox
#print axioms originalSigmaNormalFiberPair
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sigma
