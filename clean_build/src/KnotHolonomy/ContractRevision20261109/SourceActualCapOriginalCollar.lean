import KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorCollar
import KnotHolonomy.ContractRevision20261109.SourceActualCollarIdentification

/-!
The actual ordinary SOURCE cap collar is identified with a band of the
same original outgoing ambient end, including the divisor.  Its literal
coordinates are (q,tau) -> (q,2+tau).  This is an interior collar map, not
a choice of the final attachment orientation or an orbifold metric lift.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapOriginalCollar
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity SourceActualCapInteriorCollar
open SourceActualCollarIdentification

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

def capShiftedEndParameter (p : capInteriorParameterOpen x d) :
    UnitS3 × Completion.PositiveTime :=
  (p.val.1,⟨2+p.val.2,by have ht := p.property.1; change 0<2+p.val.2; linarith⟩)

theorem capShiftedEndParameter_smooth :
    ContMDiff SphereTimeModel Completion.ambientEndModel ∞ (capShiftedEndParameter x d) := by
  have ht : ContMDiff SphereTimeModel 𝓘(ℝ,ℝ) ∞
      (fun p : capInteriorParameterOpen x d => (capShiftedEndParameter x d p).2) := by
    apply (ContMDiff.subtypeVal_comp_iff Completion.positiveTimeOpen _).mp
    exact contMDiff_const.add contMDiff_subtype_val.snd
  exact contMDiff_subtype_val.fst.prodMk ht

def capOriginalEndBand : TopologicalSpace.Opens (actualEndOpen G true) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact ⟨{q | (((actualEndDiffeomorph G true).symm q).2 : ℝ)∈
      Ioo (2 : ℝ) (2+capFlowWidth x d)},
    isOpen_Ioo.preimage
      (continuous_subtype_val.comp (actualEndDiffeomorph G true).symm.continuous.snd)⟩

def capOriginalBandPoint (p : capInteriorParameterOpen x d) : capOriginalEndBand x d G := by
  letI := G.ambientCharts; letI := G.ambientManifold
  refine ⟨actualEndDiffeomorph G true (capShiftedEndParameter x d p),?_⟩
  change (((actualEndDiffeomorph G true).symm
    (actualEndDiffeomorph G true (capShiftedEndParameter x d p))).2 : ℝ)∈ Ioo (2 : ℝ) (2+capFlowWidth x d)
  rw [Diffeomorph.symm_apply_apply]
  exact ⟨by have ht := p.property.1; change 2<2+p.val.2; linarith,
    by have ht := p.property.2; change 2+p.val.2<2+capFlowWidth x d; linarith⟩

def capOriginalBandParameter (y : capOriginalEndBand x d G) : capInteriorParameterOpen x d := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let p := (actualEndDiffeomorph G true).symm y.val
  exact ⟨(p.1,p.2.val-2),by
    have ht := y.property
    change 2<p.2.val ∧ p.2.val<2+capFlowWidth x d at ht
    change 0<p.2.val-2 ∧ p.2.val-2<capFlowWidth x d
    constructor <;> linarith [ht.1,ht.2]⟩

theorem capOriginalBandPoint_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff SphereTimeModel (𝓡 4) ∞ (capOriginalBandPoint x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff (capOriginalEndBand x d G) _).mp
  exact (actualEndDiffeomorph G true).contMDiff.comp (capShiftedEndParameter_smooth x d)

theorem capOriginalBandParameter_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff (𝓡 4) SphereTimeModel ∞ (capOriginalBandParameter x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff (capInteriorParameterOpen x d) _).mp
  have he := (actualEndDiffeomorph G true).symm.contMDiff.comp
    (contMDiff_subtype_val (U := capOriginalEndBand x d G))
  exact he.fst.prodMk ((contMDiff_subtype_val.comp he.snd).sub contMDiff_const)

theorem capShiftedEndParameter_parameter (y : capOriginalEndBand x d G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    capShiftedEndParameter x d (capOriginalBandParameter x d G y)=
      (actualEndDiffeomorph G true).symm y.val := by
  letI := G.ambientCharts; letI := G.ambientManifold
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change 2+(((actualEndDiffeomorph G true).symm y.val).2.val-2)=_
    ring

def capParameterOriginalDiffeomorph :
    letI := G.ambientCharts; letI := G.ambientManifold
    Diffeomorph SphereTimeModel (𝓡 4)
      (capInteriorParameterOpen x d) (capOriginalEndBand x d G) ∞ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact
    { toEquiv :=
        { toFun := capOriginalBandPoint x d G
          invFun := capOriginalBandParameter x d G
          left_inv := by
            intro p
            apply Subtype.ext
            change (((actualEndDiffeomorph G true).symm
              (actualEndDiffeomorph G true (capShiftedEndParameter x d p))).1,
              ((actualEndDiffeomorph G true).symm
              (actualEndDiffeomorph G true (capShiftedEndParameter x d p))).2.val-2)=p.val
            rw [Diffeomorph.symm_apply_apply]
            apply Prod.ext
            · rfl
            · change 2+p.val.2-2=p.val.2; ring
          right_inv := by
            intro y
            apply Subtype.ext
            change actualEndDiffeomorph G true
              (capShiftedEndParameter x d (capOriginalBandParameter x d G y))=y.val
            rw [capShiftedEndParameter_parameter,Diffeomorph.apply_symm_apply] }
      contMDiff_toFun := capOriginalBandPoint_smooth x d G
      contMDiff_invFun := capOriginalBandParameter_smooth x d G }

/-- No new geometric witness is an input: both maps are generated from
this original completion and the same SOURCE cap. -/
def capOriginalCollarDiffeomorph :
    letI := G.ambientCharts; letI := G.ambientManifold
    Diffeomorph 𝓘(ℝ,E4) (𝓡 4)
      (capInteriorCollarOpen x d) (capOriginalEndBand x d G) ∞ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact (capInteriorCollarDiffeomorph x d).symm.trans (capParameterOriginalDiffeomorph x d G)

theorem capOriginalCollar_at_parameter (p : capInteriorParameterOpen x d) :
    ((capOriginalCollarDiffeomorph x d G (capInteriorCollarDiffeomorph x d p)).val).val=
      ASDGeometry.openEndMap (d := d.disk) true (capShiftedEndParameter x d p) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  change ((capParameterOriginalDiffeomorph x d G
    ((capInteriorCollarDiffeomorph x d).symm (capInteriorCollarDiffeomorph x d p))).val).val=_
  rw [Diffeomorph.symm_apply_apply]
  rfl

theorem capOriginalCollar_time (y : capInteriorCollarOpen x d) :
    actualAttachedTime d.disk ((capOriginalCollarDiffeomorph x d G y).val).val=
      2+SeifertRadialPushIn.ballDefiner y.val := by
  letI := G.ambientCharts; letI := G.ambientManifold
  change actualAttachedTime d.disk (ASDGeometry.openEndMap (d := d.disk) true
    (capShiftedEndParameter x d ((capInteriorCollarDiffeomorph x d).symm y)))=_
  rw [actualAttachedTime_openEnd_all]
  change 2+(((capInteriorCollarDiffeomorph x d).symm y).val).2=_
  rw [capInteriorCollar_time]

theorem capOriginalCollar_divisor_iff (y : capInteriorCollarOpen x d) :
    ((capOriginalCollarDiffeomorph x d G y).val).val∈range (Completion.surfaceMap d.disk) ↔
      y.val∈sourceCapDivisor x d := by
  letI := G.ambientCharts; letI := G.ambientManifold
  change (actualEndDiffeomorph G true
    (capShiftedEndParameter x d ((capInteriorCollarDiffeomorph x d).symm y))).val∈range (Completion.surfaceMap d.disk) ↔ y.val∈sourceCapDivisor x d
  rw [actualEndDiffeomorph_divisor_iff]
  exact (capInteriorCollar_inverse_divisor_iff x d y).symm

#print axioms capOriginalCollarDiffeomorph
#print axioms capOriginalCollar_time
#print axioms capOriginalCollar_divisor_iff
end KnotHolonomy.ContractRevision20261109.SourceActualCapOriginalCollar
