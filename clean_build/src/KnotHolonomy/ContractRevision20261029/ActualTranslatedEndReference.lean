import KnotHolonomy.ContractRevision20261020.NativeProductEndHilbertSpatial

/-!
The SAME original adjoint reference connection after a literal outward
end translation. The retained end-frame coefficient is differentiated by
the actual translated map. Its lower-order term is the original boundary
connection evaluated at the unchanged sphere point and spatial tangent.

The resulting first-derivative norm bound fixes its coefficient before
the section and every outward shift. It is a pointwise reference-law
supplier, not yet a full-axis normal-frame Sobolev estimate or a weighted
curvature tail estimate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualTranslatedEndReference
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeEndTranslation NativeProductEndAdjointFrame NativeProductEndHilbertConnection
open NativeProductEndHilbertSpatial NativeEndReferenceCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The original boundary adjoint action at the unchanged product point
and spatial tangent. There is no translation parameter in this operator. -/
def actualEndReferenceAction (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (X : TangentSpace Completion.ambientEndModel p) :
    SU2HilbertTrace.HilbertSU2 →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
  SU2HilbertTrace.adjoint
    ⟨(S.boundary side).val (ASDGeometry.endBoundaryPoint S.completion side p hp)
        (ASDGeometry.endSpatialVector S.completion side p hp X),
      (S.boundary side).property.1 _ _⟩

/-- Original reference coefficients are invariant under the genuine
translation differential, with the exact original spatial vector. -/
theorem actualEndReferenceAction_shift
    (side : Bool) (c : ℝ) (hc : 0 ≤ c) (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (X : TangentSpace Completion.ambientEndModel p) :
    actualEndReferenceAction S side (nativeEndShift c hc p)
      ((nativeEndShift_offAxis_iff S.completion side c hc p).mpr hp)
      (mfderiv Completion.ambientEndModel Completion.ambientEndModel
        (nativeEndShift c hc) p X) = actualEndReferenceAction S side p hp X := by
  rw [nativeEndShift_mfderiv]
  rfl

include hS in
/-- The SAME physical reference derivative becomes the derivative of
the SAME translated coefficient plus the unchanged original B-action.
Neither a new connection nor a derivative identity is assumed. -/
theorem actualTranslatedEnd_reference_derivative
    (side : Bool) (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (ht : 1 < p.2.val) (X : TangentSpace Completion.ambientEndModel p)
    (c : ℝ) (hc : 0 ≤ c) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    let ps := nativeEndShift c hc p
    let hps := (nativeEndShift_offAxis_iff S.completion side c hc p).mpr hp
    let qs := ASDGeometry.endPoint S.completion side ps hps
    nativeProductEndHilbertFrame S.bundle side ps hps
      (S.nativeAdjoint.val T qs
        (ASDGeometry.endVector S.completion side ps hps
          (mfderiv Completion.ambientEndModel Completion.ambientEndModel
            (nativeEndShift c hc) p X))) =
      mvfderiv Completion.ambientEndModel
        (nativeProductEndHilbertSection S.bundle side T ∘ nativeEndShift c hc) p X +
      actualEndReferenceAction S side p hp X
        (nativeProductEndHilbertSection S.bundle side T ps) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  dsimp only
  have hps := (nativeEndShift_offAxis_iff S.completion side c hc p).mpr hp
  have hf := (nativeProductEndHilbertSection_contMDiffAt S.bundle S.adjoint side T hT
    (nativeEndShift c hc p) hps).mdifferentiableAt (by simp)
  have hs := ((nativeEndShift_contMDiff c hc) p).mdifferentiableAt (by simp)
  rw [mvfderiv_comp p hf hs, ContinuousLinearMap.comp_apply]
  have h := nativeProductEndHilbertConnection_product S.bundle S.adjoint S.reference
    S.nativeAdjoint S.boundary hS.ends side T hT (nativeEndShift c hc p) hps
    (nativeEndShift_tail c hc p ht)
    (mfderiv Completion.ambientEndModel Completion.ambientEndModel (nativeEndShift c hc) p X)
  change _ = _ + actualEndReferenceAction S side (nativeEndShift c hc p) hps
    (mfderiv Completion.ambientEndModel Completion.ambientEndModel (nativeEndShift c hc) p X) _ at h
  rw [actualEndReferenceAction_shift] at h
  rw [nativeProductEndHilbertSection_apply S.bundle side T (nativeEndShift c hc p) hps]
  exact h

set_option backward.isDefEq.respectTransparency true in
private theorem isometric_reference_norm_bound
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : V ≃ₗᵢ[ℝ] SU2HilbertTrace.HilbertSU2)
    (B : SU2HilbertTrace.HilbertSU2 →L[ℝ] SU2HilbertTrace.HilbertSU2)
    (D a : V) (v : SU2HilbertTrace.HilbertSU2)
    (h : H D = v + B (H a)) :
    ‖v‖ ≤ ‖D‖ + ‖B‖ * ‖a‖ := by
  have hv : v = H D - B (H a) := by rw [h]; abel
  have hb : ‖B (H a)‖ ≤ ‖B‖ * ‖H a‖ := B.le_opNorm (H a)
  rw [hv]
  calc
    _ ≤ ‖H D‖ + ‖B (H a)‖ := norm_sub_le _ _
    _ ≤ ‖H D‖ + ‖B‖ * ‖H a‖ := add_le_add le_rfl hb
    _ = _ := by rw [H.norm_map, H.norm_map]

include hS in
/-- A quantitative first-derivative estimate in the retained actual end
frame. The lower-order coefficient is fixed before T and all shifts. -/
theorem actualTranslatedEnd_reference_derivative_norm_bound
    (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (ht : 1 < p.2.val) (X : TangentSpace Completion.ambientEndModel p) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
      (c : ℝ) (hc : 0 ≤ c),
      let ps := nativeEndShift c hc p
      let hps := (nativeEndShift_offAxis_iff S.completion side c hc p).mpr hp
      let qs := ASDGeometry.endPoint S.completion side ps hps
      ‖mvfderiv Completion.ambientEndModel
        (nativeProductEndHilbertSection S.bundle side T ∘ nativeEndShift c hc) p X‖ ≤
      ‖S.nativeAdjoint.val T qs
        (ASDGeometry.endVector S.completion side ps hps
          (mfderiv Completion.ambientEndModel Completion.ambientEndModel
            (nativeEndShift c hc) p X))‖ + C * ‖T qs‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let B := actualEndReferenceAction S side p hp X
  refine ⟨‖B‖, B.opNorm_nonneg, ?_⟩
  intro T hT c hc
  dsimp only
  let ps := nativeEndShift c hc p
  let hps := (nativeEndShift_offAxis_iff S.completion side c hc p).mpr hp
  let qs := ASDGeometry.endPoint S.completion side ps hps
  let D := S.nativeAdjoint.val T qs
    (ASDGeometry.endVector S.completion side ps hps
      (mfderiv Completion.ambientEndModel Completion.ambientEndModel (nativeEndShift c hc) p X))
  let H := nativeProductEndHilbertFrame S.bundle side ps hps
  have h := actualTranslatedEnd_reference_derivative S hS side T hT p hp ht X c hc
  change H D = _ + B (nativeProductEndHilbertSection S.bundle side T ps) at h
  rw [nativeProductEndHilbertSection_apply S.bundle side T ps hps] at h
  exact isometric_reference_norm_bound H B D (T qs) _ h

#print axioms actualEndReferenceAction_shift
#print axioms actualTranslatedEnd_reference_derivative
#print axioms actualTranslatedEnd_reference_derivative_norm_bound

end KnotHolonomy.ContractRevision20261029.ActualTranslatedEndReference
end
