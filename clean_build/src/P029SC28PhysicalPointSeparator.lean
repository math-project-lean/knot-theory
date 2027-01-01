import P029SC28DensePointRestriction
import P029SC28FixedAxisGeometry

/-! The exact original PD11 class lives in a top homology group whose
restriction at the actual fixed axis point is injective.  Both the global
separator and the geometric connectedness are original, proved inputs. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000
open CategoryTheory Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.DoubleDeck
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem originalPoint_restriction_injective
    (p : GC01.ActualAuxiliaryDouble x d n hn) :
    Injective (PD06.absoluteRestriction (GC01.ActualAuxiliaryDouble x d n hn) 4 {p}).hom := by
  letI := GC01.actualAuxiliaryDouble_hausdorff x d n hn
  letI := GC01.actualAuxiliaryDouble_compact x d n hn
  letI := double_preconnected x d n hn
  have sep := allPointRestrictionInjective_univ_of_cofinal 4 _
    (PD11.originalDoubleFundamentalClass_spec x d n hn).2.2.2.1
  have pointSep := pointRestriction_injective_of_preconnected
    (E := PD04.V 4) _ (PD11.originalPhysicalChartCenters x d n hn) 4 sep p
  intro u v huv
  apply (PD06.absoluteToUnivSupport (GC01.ActualAuxiliaryDouble x d n hn) 4).toLinearEquiv.injective
  exact pointSep huv

theorem originalFixedPoint_restriction_injective :
    Injective (PD06.absoluteRestriction (GC01.ActualAuxiliaryDouble x d n hn) 4
      {fixedDoublePoint x d n hn}).hom :=
  originalPoint_restriction_injective x d n hn (fixedDoublePoint x d n hn)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.DoubleDeck
