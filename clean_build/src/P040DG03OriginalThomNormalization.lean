import P040DG03OriginalFiberClass
import P040DG03ThomGauge

universe uRaw36

/-! The exact original DG03 cochain normalization, including its actual
AD08 coboundary correction and positive literal cube value. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GC01 GC02 DG01 DG01.RationalCap DG07
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
variable (G : OriginalNormalFiberGeometry x d n hn (originalTube x d n hn raw))

def originalTubeModelThomNormalization :
    OriginalDG03ThomNormalization x d n hn (originalTubeThomCochain x d n hn raw) :=
  modelThomNormalizationOfClass (doubleTop x d n hn) (originalPositiveChart x d n hn) G
    (originalTubeThomCochain x d n hn raw) (originalTubeThomCochain_closed x d n hn raw)
    (fun p => by
      change (TopPair.singularCohomologyMap (originalNormalFiberPair x d n hn G p) 4).hom
        (cohomologyClass4 (tubeDiagonalPair (originalTube x d n hn raw))
          (originalTubeThomCochain x d n hn raw) (originalTubeThomCochain_closed x d n hn raw)) = _
      rw [originalTubeThomCochain_class]
      exact originalNormalFiber_class x d n hn raw G p)

theorem originalTubeModelThomNormalization_geometry :
    (originalTubeModelThomNormalization x d n hn raw G).geometry = G := rfl

def originalTubeThomCorrection (p : doubleTop x d n hn) : AD08.C.X 3 ⟶ AD08.R :=
  (originalTubeModelThomNormalization x d n hn raw G).correction p

theorem originalTubeThomCochain_readback (p : doubleTop x d n hn) :
    originalNormalThomPullback x d n hn G (originalTubeThomCochain x d n hn raw) p =
      AD08.normalizedCochain AD08.retainedCocycle +
        AD08.C.d 4 3 ≫ originalTubeThomCorrection x d n hn raw G p :=
  (originalTubeModelThomNormalization x d n hn raw G).original_readback p

theorem originalTubeThom_positive_cube (p : doubleTop x d n hn) :
    (originalNormalThomPullback x d n hn G (originalTubeThomCochain x d n hn raw) p).hom
      AD08.OriginalCube.chain = ULift.up (1:ℚ) :=
  originalThom_positive_cube x d n hn (originalTubeThomCochain x d n hn raw)
    (originalTubeModelThomNormalization x d n hn raw G) p

/-- The default exact original geometry selected from the same DG02 tube. -/
def originalDG03ThomNormalization :
    OriginalDG03ThomNormalization x d n hn (originalTubeThomCochain x d n hn raw) :=
  originalTubeModelThomNormalization x d n hn raw
    (originalTubePositiveNormalGeometry x d n hn raw)

#print axioms originalTubeModelThomNormalization
#print axioms originalTubeThomCochain_readback
#print axioms originalTubeThom_positive_cube
#print axioms originalDG03ThomNormalization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
