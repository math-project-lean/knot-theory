import DG07OriginalPDInverse
import SC25CorrectedGeneratorNormalization

/-! Reuse of the exact positive four-dimensional point charts chosen in
the same retained PD11 physical package as its original double class. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local instance dg07PositiveChartT2 : T2Space (doubleTop x d n hn) :=
  GC01.actualAuxiliaryDouble_hausdorff x d n hn

def originalPositiveChart (p : doubleTop x d n hn) :
    OpenPartialHomeomorph (doubleTop x d n hn) (PD04.V 4) :=
  SC25.correctedGeneratorChart x d n hn
    (PD11.originalPhysicalGenerators x d n hn) (PD11.originalPhysicalOrientation x d n hn)
    (PD11.originalPhysicalChartIndex x d n hn p) p

theorem originalPositiveChart_mem (p : doubleTop x d n hn) :
    p ∈ (originalPositiveChart x d n hn p).source :=
  PD11.originalPhysicalChartCenters x d n hn p

theorem originalPositiveChart_same_fundamental :
    PD05.positiveReadback 4
      (PD05.primitivePointOrientation 4 PD04.literalFourClass
        (originalPositiveChart x d n hn) (originalPositiveChart_mem x d n hn))
      ((PD06.absoluteToUnivSupport (doubleTop x d n hn) 4).hom.hom
        (PD11.originalDoubleFundamentalClass x d n hn)) :=
  (PD11.originalDoubleFundamentalClass_spec x d n hn).1

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
