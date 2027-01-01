import KnotHolonomy.ContractRevision20261109.SourceActualCapPuncturedCollar
import KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm

/-! Actual punctured SOURCE cap collar in the original native end coordinates.
The spatial knot complement and positive time are the original carriers.
No cap is cast to an ImmersedDisk Raw, and no new geometric supplier is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapProductCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity
open SourceActualCapInteriorCollar SourceActualCapOriginalCollar
open SourceActualCapPuncturedCollar

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capPuncturedParameter (y : capPuncturedCollarOpen x d) : capInteriorParameterOpen x d :=
  (capInteriorCollarDiffeomorph x d).symm (capPuncturedToInterior x d y)

theorem capPuncturedParameter_smooth :
    ContMDiff (𝓡 4) SphereTimeModel ∞ (capPuncturedParameter x d) :=
  (capInteriorCollarDiffeomorph x d).symm.contMDiff.comp
    (capPuncturedToInterior_smooth x d)

theorem capPuncturedParameter_off_knot (y : capPuncturedCollarOpen x d) :
    (capPuncturedParameter x d y).val.1 ∉ range d.representative :=
  (capInteriorCollar_inverse_divisor_iff x d (capPuncturedToInterior x d y)).not.mp
    y.property.2

def capProductCoordinates (y : capPuncturedCollarOpen x d) :
    KnotHolonomy.Family.KnotComplement.Complement d.representative × Completion.PositiveTime :=
  (⟨(capPuncturedParameter x d y).val.1,capPuncturedParameter_off_knot x d y⟩,
    (capShiftedEndParameter x d (capPuncturedParameter x d y)).2)

theorem capProductCoordinates_smooth :
    ContMDiff (𝓡 4) Completion.ambientEndModel ∞ (capProductCoordinates x d) := by
  have hp := (contMDiff_subtype_val (U := capInteriorParameterOpen x d)).comp
    (capPuncturedParameter_smooth x d)
  have hs : ContMDiff (𝓡 4) (𝓡 3) ∞ (fun y => (capProductCoordinates x d y).1) := by
    apply (ContMDiff.subtypeVal_comp_iff
      (KnotHolonomy.Family.KnotComplement.complementOpen d.representative) _).mp
    exact hp.fst
  exact hs.prodMk ((capShiftedEndParameter_smooth x d).comp
    (capPuncturedParameter_smooth x d)).snd

theorem capProductCoordinates_time (y : capPuncturedCollarOpen x d) :
    (capProductCoordinates x d y).2.val = 2+SeifertRadialPushIn.ballDefiner y.val := by
  change 2+(capPuncturedParameter x d y).val.2=_
  rw [capPuncturedParameter,capInteriorCollar_time]
  rfl

theorem capProductCoordinates_time_gt_two (y : capPuncturedCollarOpen x d) :
    2<(capProductCoordinates x d y).2.val := by
  have ht := (capPuncturedParameter x d y).property.1
  change 0<(capPuncturedParameter x d y).val.2 at ht
  change 2<2+(capPuncturedParameter x d y).val.2
  linarith

variable (G : Completion.Geometry d.disk)

def capProductPhysicalPoint (y : capPuncturedCollarOpen x d) : ASDGeometry.Complement G :=
  nativeProductEndPoint G true (capProductCoordinates x d y)

theorem capProductPhysicalPoint_eq (y : capPuncturedCollarOpen x d) :
    capProductPhysicalPoint x d G y = (capPuncturedOriginalDiffeomorph x d G y).val := by
  apply Subtype.ext
  rfl

theorem capProductPhysicalPoint_smooth :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (capProductPhysicalPoint x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact (nativeProductEndPoint_contMDiff G true).comp (capProductCoordinates_smooth x d)

theorem capProductPhysicalPoint_mfderiv (y : capPuncturedCollarOpen x d)
    (v : TangentSpace (𝓡 4) y) :
    mfderiv (𝓡 4) (𝓡 4) (capProductPhysicalPoint x d G) y v =
      mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G true)
        (capProductCoordinates x d y)
        (mfderiv (𝓡 4) Completion.ambientEndModel (capProductCoordinates x d) y v) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact congrArg (fun L => L v) (mfderiv_comp y
    ((nativeProductEndPoint_contMDiff G true _).mdifferentiableAt (by simp))
    ((capProductCoordinates_smooth x d y).mdifferentiableAt (by simp)))

#print axioms capProductCoordinates_smooth
#print axioms capProductPhysicalPoint_eq
#print axioms capProductPhysicalPoint_mfderiv
end KnotHolonomy.ContractRevision20261109.SourceActualCapProductCoordinates
