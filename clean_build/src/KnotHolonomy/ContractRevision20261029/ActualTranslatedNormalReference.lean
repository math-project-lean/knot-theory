import KnotHolonomy.ContractRevision20261029.ActualTranslatedEndReference
import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalConnectionJets
import KnotHolonomy.ContractRevision20261020.NativeEndHilbertAlongMap
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
The baseline normal fiber frame is transported with the literal original
end-frame identification. The construction uses the SAME physical fiber
at each point and the SAME prescribed end Hilbert readout. No translated
atlas, uniform chart-family bound, or smooth axis extension is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalReference
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndParameterGeometry NativeEndReferenceCalculus
open NativeEndTranslation NativeEndTranslationGeometry NativeEndPhysicalInverse
open NativeProductEndAdjointFrame NativeProductEndHilbertConnection NativeEndHilbertAlongMap
open NativeOrbifoldBaseDifferential NativeTranslatedCoverGradient
open NativeOrbifoldLiftRegularity NativeCoverGradientRelation NativeCoverCoefficientCurvature
open NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

private theorem exists_actualPhysicalEndHilbertFrame
    (side : Bool) (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side) :
    ∃ H : Fiber S.bundle q ≃ₗᵢ[ℝ] SU2HilbertTrace.HilbertSU2,
      ∀ A, H A = nativeEndHilbertCoefficient S.bundle side q A := by
  obtain ⟨p, hp⟩ := hq
  have hpc : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d) := by
    rw [hp]
    exact q.property
  let qp := ASDGeometry.endPoint S.completion side p hpc
  let H := nativeProductEndHilbertFrame S.bundle side p hpc
  have hqp : qp = q := Subtype.ext hp
  have htransport (r : ASDGeometry.Complement S.completion) (hr : qp = r) :
      ∃ I : Fiber S.bundle r ≃ₗᵢ[ℝ] SU2HilbertTrace.HilbertSU2,
        ∀ A, I A = nativeEndHilbertCoefficient S.bundle side r A := by
    subst r
    exact ⟨H, fun A => (nativeEndHilbertCoefficient_product S.bundle side p hpc A).symm⟩
  exact htransport q hqp

/-- The isometry is uniquely pinned by the original physical end
coefficient; the existence choice selects no new fiber identification. -/
def actualPhysicalEndHilbertFrame
    (side : Bool) (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side) :
    Fiber S.bundle q ≃ₗᵢ[ℝ] SU2HilbertTrace.HilbertSU2 :=
  Classical.choose (exists_actualPhysicalEndHilbertFrame S side q hq)

theorem actualPhysicalEndHilbertFrame_apply
    (side : Bool) (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side) (A : Fiber S.bundle q) :
    actualPhysicalEndHilbertFrame S side q hq A = nativeEndHilbertCoefficient S.bundle side q A :=
  Classical.choose_spec (exists_actualPhysicalEndHilbertFrame S side q hq) A

theorem actualPhysicalEndHilbertFrame_product
    (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    actualPhysicalEndHilbertFrame S side (ASDGeometry.endPoint S.completion side p hp)
      ⟨p, rfl⟩ = nativeProductEndHilbertFrame S.bundle side p hp := by
  ext A
  rw [actualPhysicalEndHilbertFrame_apply, nativeEndHilbertCoefficient_product]

/-- The actual outward translated point stays on the same original end. -/
theorem actualPhysicalEndTranslation_mem_end
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion) :
    (nativePhysicalEndTranslation S.completion side anchor c hc q).val ∈
      actualEndOpen S.completion side := by
  let p := (nativeEndBaseChart S.completion side anchor).symm q
  exact ⟨nativeEndShift c hc p.val, rfl⟩

/-- Fiber transport from the shifted physical point back to the
baseline point, given by the two retained original end frames. -/
def actualEndFiberTransport
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side) :
    Fiber S.bundle (nativePhysicalEndTranslation S.completion side anchor c hc q) ≃ₗᵢ[ℝ]
      Fiber S.bundle q :=
  (actualPhysicalEndHilbertFrame S side
    (nativePhysicalEndTranslation S.completion side anchor c hc q)
    (actualPhysicalEndTranslation_mem_end S side anchor c hc q)).trans
      (actualPhysicalEndHilbertFrame S side q hq).symm

/-- Literal transport of the baseline normal isometry by the original
end frames. Its physical base is the actual translated point. -/
def actualTranslatedNormalFiberFrame
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side) :
    Fiber S.bundle (nativePhysicalEndTranslation S.completion side anchor c hc
      (coverPoint nu (S.atlas.charts s).chart z)) ≃ₗᵢ[ℝ] AdjointModel :=
  (actualEndFiberTransport S side anchor c hc (coverPoint nu (S.atlas.charts s).chart z) hend).trans
    ((S.atlas.charts s).fiberIsometry z)

/-- The baseline transition from the retained end Hilbert frame to the
given normal frame, totalized by zero outside its genuine source. -/
def actualNormalEndGauge (side : Bool) (s : Completion.Surface d) (y : Model 4) :
    SU2HilbertTrace.HilbertSU2 →L[ℝ] AdjointModel := by
  classical
  exact if hy : y ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart then
    let z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨y, hy⟩
    if he : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side then
      ((actualPhysicalEndHilbertFrame S side (coverPoint nu (S.atlas.charts s).chart z) he).symm.trans
        ((S.atlas.charts s).fiberIsometry z)).toContinuousLinearEquiv.toContinuousLinearMap
    else 0
  else 0

theorem actualNormalEndGauge_apply
    (side : Bool) (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (v : SU2HilbertTrace.HilbertSU2) :
    actualNormalEndGauge S side s z.val v = (S.atlas.charts s).fiberIsometry z
      ((actualPhysicalEndHilbertFrame S side (coverPoint nu (S.atlas.charts s).chart z) hend).symm v) := by
  simp only [actualNormalEndGauge, dif_pos z.property, dif_pos hend]
  rfl

theorem actualNormalEndGauge_original_section
    (side : Bool) (s : Completion.Surface d) (T : Section S.bundle)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side) :
    actualNormalEndGauge S side s z.val
      (nativeEndHilbertCoefficient S.bundle side (coverPoint nu (S.atlas.charts s).chart z)
        (T (coverPoint nu (S.atlas.charts s).chart z))) = localLift S.bundle (S.atlas.charts s) T z.val := by
  rw [actualNormalEndGauge_apply S side s z hend,
    ← actualPhysicalEndHilbertFrame_apply S side _ hend]
  simp only [LinearIsometryEquiv.symm_apply_apply, localLift, dif_pos z.property]

theorem actualTranslatedNormalFiberFrame_apply
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (A : Fiber S.bundle (nativePhysicalEndTranslation S.completion side anchor c hc
      (coverPoint nu (S.atlas.charts s).chart z))) :
    actualTranslatedNormalFiberFrame S side anchor c hc s z hend A =
      actualNormalEndGauge S side s z.val
        (nativeEndHilbertCoefficient S.bundle side
          (nativePhysicalEndTranslation S.completion side anchor c hc
            (coverPoint nu (S.atlas.charts s).chart z)) A) := by
  rw [actualNormalEndGauge_apply S side s z hend,
    ← actualPhysicalEndHilbertFrame_apply S side _
      (actualPhysicalEndTranslation_mem_end S side anchor c hc _)]
  rfl

#print axioms actualPhysicalEndHilbertFrame_apply
#print axioms actualNormalEndGauge_original_section
#print axioms actualTranslatedNormalFiberFrame_apply

end KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalReference
end
