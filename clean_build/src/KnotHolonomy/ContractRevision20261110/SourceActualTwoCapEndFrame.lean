import KnotHolonomy.ContractRevision20261020.NativeProductEndAdjointFrame
import KnotHolonomy.ContractRevision20261020.NativeEndHilbertAlongMap
import KnotHolonomy.ContractRevision20261020.NativeOrbifoldBaseDifferential

/-!
The retained physical end frame and the retained original orbifold frame,
on their actual common off-axis domain. Every equivalence below acts on
the SAME physical fiber. No rank-two frame is selected, and no SU(2) lift
of an arbitrary U(2) transition is introduced.

The small pointwise conjugation and rank-two regularity arguments reuse
the inspected canonical037 SOURCE drafts ActualEndOrbifoldFrameTransition
and ActualEndOrbifoldFrameRegularity. Those drafts carry no proof credit:
these declarations require a fresh kernel check and exact owned audit.
The already qualified NativeProductEndAdjointFrame and
NativeEndHilbertAlongMap provide the underlying original constructions.

This file supplies the actual frame dictionary and punctured rank-two
smoothness only. Full-axis gauge extension and closed-cap assembly are
separate consumers of the original reference-connection PDE.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapEndFrame
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020
open NativeEndFrameRegularity NativeProductEndAdjointFrame
open NativeEndAdjointConnection NativeEndHilbertAlongMap
open NativeProductEndHilbertConnection NativeAdjointModelIdentification
open NativeCurvatureUniqueness NativeEndParameterGeometry PositiveWeightSupply

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

theorem actualEndCoefficient_norm (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) (v : E.Fiber q) :
    ‖ASDReference.endCoefficient E side q v‖ = ‖v‖ := by
  obtain ⟨p,hp⟩ := hq
  have hno : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d) := by
    rw [hp]
    exact q.property
  have hqeq : q = ASDGeometry.endPoint G side p hno := Subtype.ext hp.symm
  subst q
  rw [← nativeProductEndRankTwoEquiv_apply E side p hno v]
  exact nativeProductEndRankTwoEquiv_norm E side p hno v

theorem actualEndCoefficient_inner (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) (v w : E.Fiber q) :
    inner ℂ (ASDReference.endCoefficient E side q v)
      (ASDReference.endCoefficient E side q w) = inner ℂ v w := by
  obtain ⟨p,hp⟩ := hq
  have hno : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d) := by
    rw [hp]
    exact q.property
  have hqeq : q = ASDGeometry.endPoint G side p hno := Subtype.ext hp.symm
  subst q
  rw [← nativeProductEndRankTwoEquiv_apply E side p hno v,
    ← nativeProductEndRankTwoEquiv_apply E side p hno w]
  exact (nativeProductEndUnitaryFrame E side p hno).inner_map_map v w

/-- The retained end trivialization, at the literal physical point.
The end-membership proof does not select a new end parameter or frame. -/
def actualEndUnitaryFrame (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) : E.Fiber q ≃ₗᵢ[ℂ] SU2Model := by
  letI := endTrivialization_memAtlas E side
  exact {
    toLinearEquiv := ((endTrivialization E side).continuousLinearEquivAt ℂ q
      (endOpen_mem_endTrivialization E side q hq)).toLinearEquiv
    norm_map' := fun v => by
      change ‖(endTrivialization E side ⟨q,v⟩).2‖ = ‖v‖
      rw [endTrivialization_apply]
      exact actualEndCoefficient_norm E side q hq v }

theorem actualEndUnitaryFrame_apply (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) (v : E.Fiber q) :
    actualEndUnitaryFrame E side q hq v = ASDReference.endCoefficient E side q v := by
  exact endTrivialization_apply E side q v

def actualEndAdjointFrame (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) : Fiber E q ≃ₗᵢ[ℝ] AdjointModel :=
  nativeUnitaryAdjointIsometry (actualEndUnitaryFrame E side q hq)

def actualEndHilbertFrame (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) : Fiber E q ≃ₗᵢ[ℝ] SU2HilbertTrace.HilbertSU2 :=
  (actualEndAdjointFrame E side q hq).trans nativeHilbertIsometry

theorem nativeEndAdjointValue_eq_actualFrame (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) (A : Fiber E q) (v : SU2Model) :
    nativeEndAdjointValue E side q A v =
      AdjointFiber.toEnd SU2Model (actualEndAdjointFrame E side q hq A) v := by
  let U := actualEndUnitaryFrame E side q hq
  have hv : ASDReference.endCoefficient E side q (U.symm v) = v := by
    rw [← actualEndUnitaryFrame_apply E side q hq]
    exact U.apply_symm_apply v
  calc
    _ = nativeEndAdjointValue E side q A
        (ASDReference.endCoefficient E side q (U.symm v)) := congrArg _ hv.symm
    _ = ASDReference.endCoefficient E side q (AdjointFiber.toEnd _ A (U.symm v)) :=
      nativeEndAdjointValue_action E side q hq A (U.symm v)
    _ = U (AdjointFiber.toEnd _ A (U.symm v)) :=
      (actualEndUnitaryFrame_apply E side q hq _).symm
    _ = _ := rfl

/-- Exact equality with the previously used original physical end readout. -/
theorem actualEndHilbertFrame_readout (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) (A : Fiber E q) :
    nativeEndHilbertCoefficient E side q A = actualEndHilbertFrame E side q hq A := by
  unfold nativeEndHilbertCoefficient
  rw [nativeEndAdjointValue_eq_actualFrame E side q hq,
    nativeEndAdjointValue_eq_actualFrame E side q hq]
  exact nativeEndHilbertReadout_model (actualEndAdjointFrame E side q hq A)

theorem actualEndHilbertFrame_product (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (A : Fiber E (ASDGeometry.endPoint G side p hp)) :
    actualEndHilbertFrame E side (ASDGeometry.endPoint G side p hp) ⟨p,rfl⟩ A =
      nativeProductEndHilbertFrame E side p hp A := by
  rw [← actualEndHilbertFrame_readout]
  exact nativeEndHilbertCoefficient_product E side p hp A

variable {nu : ℕ} {omega : ℝ} (C : OrbifoldChart E nu omega)

abbrev ActualOriginalOffAxis : Type :=
  (⟨OffAxisSource (G := G) nu C.chart,C.offAxis_open⟩ : TopologicalSpace.Opens (Model 4))

theorem actualOriginalFrame_eq_unitaryConjugation
    (z : ActualOriginalOffAxis E C) (T : Fiber E (coverPoint nu C.chart z)) :
    C.fiberIsometry z T = nativeUnitaryAdjointConjugate (C.unitaryFrame z) T := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  change AdjointFiber.toEnd SU2Model (C.fiberIsometry z T) v =
    (C.unitaryFrame z) (AdjointFiber.toEnd _ T ((C.unitaryFrame z).symm v))
  rw [C.frame_conjugation]
  rfl

/-- Read the original regular-cover rank-two vector in the actual end frame. -/
def actualOriginalToEndRankTwo (side : Bool)
    (z : ActualOriginalOffAxis E C) (v : SU2Model) : SU2Model :=
  ASDReference.endCoefficient E side (coverPoint nu C.chart z) ((C.unitaryFrame z).symm v)

theorem actualOriginalToEndRankTwo_norm (side : Bool)
    (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side) (v : SU2Model) :
    ‖actualOriginalToEndRankTwo E C side z v‖ = ‖v‖ := by
  rw [actualOriginalToEndRankTwo,actualEndCoefficient_norm E side _ hz,
    LinearIsometryEquiv.norm_map]

/-- Actual punctured joint smoothness, derived from the original two frames. -/
theorem actualOriginalToEndRankTwo_contMDiffAt (side : Bool)
    (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side) (v : SU2Model) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffAt ((𝓘(ℝ,Model 4)).prod 𝓘(ℝ,SU2Model)) 𝓘(ℝ,SU2Model) ∞
      (fun p : ActualOriginalOffAxis E C × SU2Model =>
        actualOriginalToEndRankTwo E C side p.1 p.2) (z,v) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := originalSmoothBundle E
  letI := endTrivialization_memAtlas E side
  let F : ActualOriginalOffAxis E C × SU2Model → TotalSpace SU2Model E.Fiber :=
    fun p => ⟨coverPoint nu C.chart p.1,(C.unitaryFrame p.1).symm p.2⟩
  have hs : ContMDiff ((𝓘(ℝ,Model 4)).prod 𝓘(ℝ,SU2Model))
      ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞ F := C.frame_inverse_smooth
  have hb : F (z,v) ∈ (endTrivialization E side).source :=
    (endTrivialization E side).mem_source.mpr
      (endOpen_mem_endTrivialization E side (coverPoint nu C.chart z) hz)
  have h := ((endTrivialization E side).contMDiffAt_iff
    (f := F) (x₀ := (z,v)) hb).mp (hs (z,v))
  apply h.2.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun p =>
    (endTrivialization_apply E side (coverPoint nu C.chart p.1)
      ((C.unitaryFrame p.1).symm p.2)).symm)

/-- Same-physical-fiber identification from original end Hilbert coordinates
to the exact original regular-cover coefficients. -/
def actualEndToOriginalFrame (side : Bool) (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side) :
    SU2HilbertTrace.HilbertSU2 ≃ₗᵢ[ℝ] AdjointModel :=
  (actualEndHilbertFrame E side (coverPoint nu C.chart z) hz).symm.trans (C.fiberIsometry z)

theorem actualEndToOriginalFrame_physical (side : Bool) (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side)
    (T : Fiber E (coverPoint nu C.chart z)) :
    actualEndToOriginalFrame E C side z hz
      (nativeEndHilbertCoefficient E side (coverPoint nu C.chart z) T) =
      C.fiberIsometry z T := by
  rw [actualEndHilbertFrame_readout E side _ hz]
  exact congrArg (C.fiberIsometry z)
    ((actualEndHilbertFrame E side (coverPoint nu C.chart z) hz).symm_apply_apply T)

theorem actualEndToOriginalFrame_physical_inverse (side : Bool)
    (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side)
    (T : Fiber E (coverPoint nu C.chart z)) :
    (actualEndToOriginalFrame E C side z hz).symm (C.fiberIsometry z T) =
      nativeEndHilbertCoefficient E side (coverPoint nu C.chart z) T := by
  apply (actualEndToOriginalFrame E C side z hz).injective
  rw [LinearIsometryEquiv.apply_symm_apply,actualEndToOriginalFrame_physical]

theorem actualEndToOriginalFrame_norm (side : Bool) (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side)
    (a : SU2HilbertTrace.HilbertSU2) :
    ‖actualEndToOriginalFrame E C side z hz a‖ = ‖a‖ :=
  (actualEndToOriginalFrame E C side z hz).norm_map a

theorem actualEndToOriginalFrame_inner (side : Bool) (z : ActualOriginalOffAxis E C)
    (hz : (coverPoint nu C.chart z).val ∈ actualEndOpen G side)
    (a b : SU2HilbertTrace.HilbertSU2) :
    inner ℝ (actualEndToOriginalFrame E C side z hz a)
      (actualEndToOriginalFrame E C side z hz b) = inner ℝ a b :=
  (actualEndToOriginalFrame E C side z hz).inner_map_map a b

#print axioms actualEndHilbertFrame_readout
#print axioms actualOriginalToEndRankTwo_contMDiffAt
#print axioms actualEndToOriginalFrame_physical
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapEndFrame
