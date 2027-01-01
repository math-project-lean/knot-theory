import DG07OriginalPositiveCharts
import DG07NormalFiberGeometry

/-! The original DG03 normal-fibre readback is the specialization to the
same retained PD11 point charts as its original double fundamental class.
The normal cochain is the retained AD08 model plus an actual coboundary. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap
attribute [local irreducible] originalPositiveChart
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

abbrev originalNormalCoordinate :=
  normalCoordinate (doubleTop x d n hn) (originalPositiveChart x d n hn)

abbrev originalNormalPoint :=
  normalPoint (doubleTop x d n hn) (originalPositiveChart x d n hn)

abbrev originalNormalTubePair := normalTubePair (doubleTop x d n hn)

abbrev OriginalNormalFiberGeometry :=
  NormalFiberGeometry (doubleTop x d n hn) (originalPositiveChart x d n hn)

variable {T : Set (doubleTop x d n hn × doubleTop x d n hn)}

abbrev originalNormalFiber (G : OriginalNormalFiberGeometry x d n hn T) :=
  normalFiber (doubleTop x d n hn) (originalPositiveChart x d n hn) G

abbrev originalNormalFiberPair (G : OriginalNormalFiberGeometry x d n hn T) :=
  normalFiberPair (doubleTop x d n hn) (originalPositiveChart x d n hn) G

abbrev originalNormalThomPullback (G : OriginalNormalFiberGeometry x d n hn T)
    (tau : (dualQ (originalNormalTubePair x d n hn T)).X 4) :=
  normalThomPullback (doubleTop x d n hn) (originalPositiveChart x d n hn) G tau

abbrev OriginalDG03ThomNormalization
    (tau : (dualQ (originalNormalTubePair x d n hn T)).X 4) :=
  ModelThomNormalization (doubleTop x d n hn) (originalPositiveChart x d n hn) tau

theorem originalNormalFiber_first (G : OriginalNormalFiberGeometry x d n hn T)
    (p : doubleTop x d n hn) (v : PD04.V 4) :
    (originalNormalFiber x d n hn G p v).val.1 = p := rfl

theorem originalNormalFiber_coordinate (G : OriginalNormalFiberGeometry x d n hn T)
    (p : doubleTop x d n hn) (v : PD04.V 4) :
    originalPositiveChart x d n hn p ((originalNormalFiber x d n hn G p v).val.2) =
      originalPositiveChart x d n hn p p + G.radius p • PD06.clamped4 v :=
  normalFiber_coordinate _ _ G p v

theorem originalNormalFiber_zero (G : OriginalNormalFiberGeometry x d n hn T)
    (p : doubleTop x d n hn) :
    (originalNormalFiber x d n hn G p 0).val = (p,p) :=
  normalFiber_zero _ _ (originalPositiveChart_mem x d n hn) G p

theorem originalThom_positive_cube
    (tau : (dualQ (originalNormalTubePair x d n hn T)).X 4)
    (D3 : OriginalDG03ThomNormalization x d n hn tau) (p : doubleTop x d n hn) :
    (originalNormalThomPullback x d n hn D3.geometry tau p).hom AD08.OriginalCube.chain =
      ULift.up (1 : ℚ) :=
  modelThom_positive_cube _ _ tau D3 p

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
