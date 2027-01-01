import KnotHolonomy.ContractRevision20261109.SourceActualCapCollarMetric
import KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryTube

/-! The actual original radius-preserving boundary cover, followed by the
same SOURCE cap collar.  The cover parameter is punctured only in this
projection lemma; its full-axis metric extension is a separate construction.
No genus-one cap is cast to an immersed-disk Raw. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapCoveredCollar
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity
open SourceActualCapInteriorCollar SourceActualCapOriginalCollar
open SourceActualCapPuncturedCollar SourceActualCapProductCoordinates
open SourceActualCapBoundaryTube SourceActualCapCollarMetric

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capCoveredTimeOpen : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (0 : ℝ) (capFlowWidth x d),isOpen_Ioo⟩

abbrev CapCoveredCollarSource := nativeTubeSourceOpen d.representative × capCoveredTimeOpen x d
abbrev CoveredCollarModel := sourceModel.prod 𝓘(ℝ,ℝ)

def capCoveredSphereParameter (n : ℕ) (p : CapCoveredCollarSource x d) :
    capInteriorParameterOpen x d :=
  ⟨((nativeTubeCoveredParam d.representative n p.1).val,p.2.val),p.2.property⟩

theorem capCoveredSphereParameter_smooth (n : ℕ) :
    ContMDiff CoveredCollarModel SphereTimeModel ∞ (capCoveredSphereParameter x d n) := by
  apply (ContMDiff.subtypeVal_comp_iff (capInteriorParameterOpen x d) _).mp
  exact (((contMDiff_subtype_val (U := complementOpen d.representative)).comp
    (nativeTubeCoveredParam_contMDiff d.representative n)).comp contMDiff_fst).prodMk
      ((contMDiff_subtype_val (U := capCoveredTimeOpen x d)).comp contMDiff_snd)

def capCoveredCollarPoint (n : ℕ) (p : CapCoveredCollarSource x d) :
    capPuncturedCollarOpen x d := by
  let z := capInteriorCollarDiffeomorph x d (capCoveredSphereParameter x d n p)
  refine ⟨z.val,z.property,?_⟩
  exact (capInteriorCollar_divisor_iff x d (capCoveredSphereParameter x d n p)).not.mpr
    (nativeTubeCoveredParam d.representative n p.1).property

theorem capCoveredCollarPoint_smooth (n : ℕ) :
    ContMDiff CoveredCollarModel (𝓡 4) ∞ (capCoveredCollarPoint x d n) := by
  apply (ContMDiff.subtypeVal_comp_iff (capPuncturedCollarOpen x d) _).mp
  exact (contMDiff_subtype_val (U := capInteriorCollarOpen x d)).comp
    ((capInteriorCollarDiffeomorph x d).contMDiff.comp
      (capCoveredSphereParameter_smooth x d n))

theorem capCoveredCollarPoint_parameter (n : ℕ) (p : CapCoveredCollarSource x d) :
    capPuncturedParameter x d (capCoveredCollarPoint x d n p)=
      capCoveredSphereParameter x d n p := by
  change (capInteriorCollarDiffeomorph x d).symm
    (capInteriorCollarDiffeomorph x d (capCoveredSphereParameter x d n p))=_
  exact Diffeomorph.symm_apply_apply _ _

def capCoveredTime (t : capCoveredTimeOpen x d) : Completion.PositiveTime :=
  ⟨2+t.val,by change 0<2+t.val; linarith [t.property.1]⟩

theorem capCoveredTime_smooth :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (capCoveredTime x d) := by
  apply (ContMDiff.subtypeVal_comp_iff Completion.positiveTimeOpen _).mp
  exact contMDiff_const.add contMDiff_subtype_val

def capCoveredProductParameter (n : ℕ) (p : CapCoveredCollarSource x d) :
    Complement d.representative × Completion.PositiveTime :=
  (nativeTubeCoveredParam d.representative n p.1,capCoveredTime x d p.2)

theorem capCoveredProductParameter_smooth (n : ℕ) :
    ContMDiff CoveredCollarModel Completion.ambientEndModel ∞
      (capCoveredProductParameter x d n) :=
  ((nativeTubeCoveredParam_contMDiff d.representative n).comp contMDiff_fst).prodMk
    ((capCoveredTime_smooth x d).comp contMDiff_snd)

theorem capCoveredCollarPoint_product (n : ℕ) (p : CapCoveredCollarSource x d) :
    capProductCoordinates x d (capCoveredCollarPoint x d n p)=
      capCoveredProductParameter x d n p := by
  apply Prod.ext
  · apply Subtype.ext
    change (capPuncturedParameter x d (capCoveredCollarPoint x d n p)).val.1=
      (nativeTubeCoveredParam d.representative n p.1).val
    rw [capCoveredCollarPoint_parameter]
    rfl
  · apply Subtype.ext
    change 2+(capPuncturedParameter x d (capCoveredCollarPoint x d n p)).val.2=2+p.2.val
    rw [capCoveredCollarPoint_parameter]
    rfl

/-- The cap projection uses the original native angle cover and the literal
actual boundary tube, with the same radial coordinate. -/
theorem capCoveredCollarPoint_boundaryTube (n : ℕ) (p : CapCoveredCollarSource x d) :
    (capCoveredCollarPoint x d n p).val=
      capBoundaryTube x d ((p.1.val.1,NormalCone.coverMap n p.1.val.2),p.2.val) := by
  rfl

theorem capCoveredCollarPoint_physical (n : ℕ) (G : Completion.Geometry d.disk)
    (p : CapCoveredCollarSource x d) :
    capProductPhysicalPoint x d G (capCoveredCollarPoint x d n p)=
      KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm.nativeProductEndPoint
        G true (capCoveredProductParameter x d n p) := by
  unfold capProductPhysicalPoint
  rw [capCoveredCollarPoint_product]

#print axioms capCoveredCollarPoint_smooth
#print axioms capCoveredCollarPoint_product
#print axioms capCoveredCollarPoint_boundaryTube
end KnotHolonomy.ContractRevision20261109.SourceActualCapCoveredCollar
