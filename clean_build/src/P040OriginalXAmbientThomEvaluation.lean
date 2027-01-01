import P040OriginalXNormalizedThom
import P040DG11OriginalThomEvaluation

universe uRaw36
/-! The original-X DG03 supplier has the literal retained AD08 +1 gauge
in the same native CT04 positive charts and actual DG02 metric tube. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110 SourceEndpointContracts
open SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open DG01 DG01.RationalCap DG07 P040DG03 P040DG05 P040DG06 P040DG11 P040DG11.Coefficient P040FourOrientation
attribute [local instance] GP031045V2.quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "XX" => ActualTwoCapAttachment x d raw.completion
local notation "Y" => originalXTop x d n raw
local notation "I4" => 𝓘(ℝ,E4)
local instance : ChartedSpace E4 XX := (actualGP02 x d n raw).ordinaryCharts
local instance : IsManifold I4 ∞ XX := (actualGP02 x d n raw).ordinaryManifold
local instance : T2Space XX := (actualGP02 x d n raw).hausdorff
local instance : CompactSpace XX := (actualGP02 x d n raw).compact
local notation "e" => fourPointChart (originalXPhysicalTopForm x d n raw)
local notation "ec" => fourPointChart_source (originalXPhysicalTopForm x d n raw)
local notation "T" => originalXTube x d n raw
local notation "τ" => originalXTubeThomCochain x d n raw
local notation "hτ" => originalXTubeThomCochain_closed x d n raw

abbrev originalXAmbientDiagonalPair := PD05.supportPair (actualDiagonal (X:=originalXTop x d n raw))

def originalXAmbientThomClass :
    (originalXAmbientDiagonalPair x d n raw).singularCohomology coeff ℚ coeff 4 :=
  ambientThomClass (originalXTop x d n raw) (originalXTube x d n raw)
    (originalXTube_open x d n raw) (originalXTube_diagonal x d n raw)
    (originalXTubeThomClass x d n raw)

def originalXAmbientThomCochain : (dualQ (originalXAmbientDiagonalPair x d n raw)).X 4 :=
  Classical.choose (cocycle4_exists _ (originalXAmbientThomClass x d n raw))

theorem originalXAmbientThomCochain_closed :
    ((dualQ (originalXAmbientDiagonalPair x d n raw)).d 4 5).hom
      (originalXAmbientThomCochain x d n raw) = 0 :=
  Classical.choose (Classical.choose_spec (cocycle4_exists _ (originalXAmbientThomClass x d n raw)))

theorem originalXAmbientThomCochain_class :
    cohomologyClass4 _ (originalXAmbientThomCochain x d n raw)
      (originalXAmbientThomCochain_closed x d n raw) = originalXAmbientThomClass x d n raw :=
  Classical.choose_spec (Classical.choose_spec (cocycle4_exists _ (originalXAmbientThomClass x d n raw)))

def originalXAmbientThomEvaluation :
    supportH coeff 4 (actualDiagonal (X:=originalXTop x d n raw)) →ₗ[ℚ] ℚ :=
  ambientThomEvaluation (originalXTop x d n raw) (originalXTube x d n raw)
    (originalXTube_open x d n raw) (originalXTube_diagonal x d n raw)
    (originalXTubeThomCochain x d n raw) (originalXTubeThomCochain_closed x d n raw)

theorem originalXAmbientThomEvaluation_kronecker :
    originalXAmbientThomEvaluation x d n raw =
      rationalPairEvaluation _ (originalXAmbientThomCochain x d n raw)
        (originalXAmbientThomCochain_closed x d n raw) := by
  apply ambientThomEvaluation_kronecker
  rw [originalXTubeThomCochain_class]
  exact originalXAmbientThomCochain_class x d n raw

/-- This is the actual positive original normal fibre followed by the
actual tube inclusion. Its source remains the fixed punctured R4 pair. -/
def originalXAmbientNormalFiber
    (G : NormalFiberGeometry (originalXTop x d n raw) (fourPointChart (originalXPhysicalTopForm x d n raw)) (originalXTube x d n raw))
    (p : originalXTop x d n raw) :
    PD05.supportPair ({(0:PD04.V 4)} : Set (PD04.V 4)) ⟶ originalXAmbientDiagonalPair x d n raw :=
  normalFiberPair (originalXTop x d n raw) (fourPointChart (originalXPhysicalTopForm x d n raw)) G p ≫ tubeInclude (originalXTop x d n raw) (originalXTube x d n raw)

/-- The actual fixed tube cocycle evaluates +1 on its actual positive
normal fibre. The value follows from the exact AD08 cube representative. -/
theorem originalXTube_normal_value
    (G : NormalFiberGeometry (originalXTop x d n raw) (fourPointChart (originalXPhysicalTopForm x d n raw)) (originalXTube x d n raw))
    (p : originalXTop x d n raw) :
    rationalPairEvaluation (tubeDiagonalPair (originalXTube x d n raw))
      (originalXTubeThomCochain x d n raw) (originalXTubeThomCochain_closed x d n raw)
      ((TopPair.singularHomologyMap (normalFiberPair (originalXTop x d n raw) (fourPointChart (originalXPhysicalTopForm x d n raw)) G p) coeff 4).hom
        (rationalizeSupport 4 _ nativePositiveFour)) = 1 := by
  refine (rationalPairEvaluation_natural (normalFiberPair (originalXTop x d n raw) (fourPointChart (originalXPhysicalTopForm x d n raw)) G p)
    (originalXTubeThomCochain x d n raw) (originalXTubeThomCochain_closed x d n raw)
      (rationalizeSupport 4 _ nativePositiveFour)).trans ?_
  rw [nativePositiveFour_rational,literalFour_rational_model]
  unfold modelFourCubeClass
  rw [rationalPairEvaluation_cycle]
  change ((normalThomPullback (originalXTop x d n raw) (fourPointChart (originalXPhysicalTopForm x d n raw)) G (originalXTubeThomCochain x d n raw) p).hom
    (((qSubsetπ ({(0:PD04.V 4)}ᶜ : Set (PD04.V 4))).f 4).hom (cubeQ 4))).down = 1
  rw [←AD08_original_cube_literal]
  exact congrArg ULift.down (modelThom_positive_cube (originalXTop x d n raw)
    (fourPointChart (originalXPhysicalTopForm x d n raw)) (originalXTubeThomCochain x d n raw)
    (originalXModelThomNormalization x d n raw G) p)

/-- The ambient relative extension has the same proved +1 normal value.
No local evaluation or count is an input to this original receiving cut. -/
theorem originalXAmbient_normal_value
    (G : NormalFiberGeometry (originalXTop x d n raw) (fourPointChart (originalXPhysicalTopForm x d n raw)) (originalXTube x d n raw))
    (p : originalXTop x d n raw) :
    originalXAmbientThomEvaluation x d n raw
      ((TopPair.singularHomologyMap (originalXAmbientNormalFiber x d n raw G p) coeff 4).hom
        (rationalizeSupport 4 _ nativePositiveFour)) = 1 := by
  unfold originalXAmbientNormalFiber
  rw [TopPair.singularHomologyMap_comp]
  change ambientThomEvaluation _ _ _ _ _ _
    ((TopPair.singularHomologyMap (tubeInclude _ _) coeff 4).hom
      ((TopPair.singularHomologyMap (normalFiberPair (originalXTop x d n raw) (fourPointChart (originalXPhysicalTopForm x d n raw)) G p) coeff 4).hom _)) = 1
  rw [ambientThomEvaluation_tube]
  exact originalXTube_normal_value x d n raw G p

#print axioms originalXAmbientThomCochain_class
#print axioms originalXAmbientThomEvaluation_kronecker
#print axioms originalXAmbient_normal_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
