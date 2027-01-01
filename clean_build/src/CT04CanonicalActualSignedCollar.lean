import CT04ActualGP02MarkPatchGlue

set_option maxHeartbeats 8000000

noncomputable section
set_option warningAsError true
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold CategoryTheory DifferentialGeometry.Topology
open scoped ContDiff Manifold InnerProductSpace Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04CanonicalActualCollarDet
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01 SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GP031042Band GP031043Outgoing GP031043OverlapV2 GP031044Record GP031045V2
open _root_.Topology
attribute [local instance] quotientTopology
open KnotHolonomy.ContractRevision20261029.ActualCollarFrameVolume
local notation "I4" => 𝓘(ℝ,V4)
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
variable (P : GP01Data x d G)

open scoped Matrix BigOperators
noncomputable section
abbrev b4 : Module.Basis (Fin 4) ℝ V4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
abbrev Form4 := V4 [⋀^Fin 4]→L[ℝ] ℝ

private theorem b4_vol : physicalFourVolume b4 = 1 := by
  rw [physicalFourVolume_apply]
  have H : (fun i j : Fin 4 => (b4 j).ofLp i) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [b4,EuclideanSpace.basisFun_apply]
    · simp [b4,EuclideanSpace.basisFun_apply,h]
  rw [H,Matrix.det_one]

private theorem form_on_derivative (A : Form4) (L : V4 →L[ℝ] V4) :
    A (fun i => L (b4 i)) = A b4 * LinearMap.det L.toLinearMap := by
  have h := congrArg (fun F : V4 [⋀^Fin 4]→ₗ[ℝ] ℝ => F (fun i => L (b4 i)))
    (A.toAlternatingMap.eq_smul_basis_det b4)
  have hd : b4.det (fun i => L (b4 i)) = LinearMap.det L.toLinearMap := by
    rw [Module.Basis.det_apply, ← LinearMap.det_toMatrix b4]
    apply congrArg Matrix.det
    ext i j
    simp [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
  change A.toAlternatingMap (fun i => L (b4 i)) = A.toAlternatingMap b4 * LinearMap.det L.toLinearMap
  simpa only [AlternatingMap.smul_apply,smul_eq_mul,hd] using h

def retainedCoordinateSign (A : Form4) : ℝ := if 0 < A b4 then 1 else -1

private theorem sign_corrected_det (s : Bool) (A : Form4) (L : V4 →L[ℝ] V4)
    (c : ℝ) (hc : 0 < c)
    (h : physicalCalibratedVolume s b4 = c * A (fun i => L (b4 i))) :
    A b4 ≠ 0 ∧
    0 < retainedCoordinateSign A * (if s then (-1:ℝ) else 1) * LinearMap.det L.toLinearMap := by
  rw [form_on_derivative] at h
  have hsign : physicalCalibratedVolume s b4 = if s then (-1:ℝ) else 1 := by
    change ((if s then (-1:ℝ) else 1) • physicalFourVolume) b4 = _
    rw [ContinuousAlternatingMap.smul_apply,b4_vol,smul_eq_mul,mul_one]
  rw [hsign] at h
  constructor
  · intro z
    rw [z,zero_mul,mul_zero] at h
    cases s <;> norm_num at h
  · by_cases hA : 0 < A b4
    · have hC := mul_pos hc hA
      cases s
      · have e : 0 < (c * A b4) * LinearMap.det L.toLinearMap := by
          rw [mul_assoc,← h]
          norm_num
        have hD := (mul_pos_iff_of_pos_left hC).mp e
        unfold retainedCoordinateSign
        rw [ite_eq_left hA]
        simpa using hD
      · have e : (c * A b4) * LinearMap.det L.toLinearMap < 0 := by
          rw [mul_assoc,← h]
          norm_num
        have hD : LinearMap.det L.toLinearMap < 0 := by
          by_contra! hD
          exact (not_lt_of_ge (mul_nonneg hC.le hD)) e
        unfold retainedCoordinateSign
        rw [ite_eq_left hA]
        simpa using hD
    · have hA' : A b4 < 0 := by
        refine lt_of_le_of_ne (le_of_not_gt hA) ?_
        intro z
        rw [z,zero_mul,mul_zero] at h
        cases s <;> norm_num at h
      have hC := mul_neg_of_pos_of_neg hc hA'
      cases s
      · have e : 0 < (c * A b4) * LinearMap.det L.toLinearMap := by
          rw [mul_assoc,← h]
          norm_num
        have hD : LinearMap.det L.toLinearMap < 0 := by
          by_contra! hD
          exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hC.le hD)) e
        unfold retainedCoordinateSign
        rw [ite_eq_right hA]
        simpa using hD
      · have e : (c * A b4) * LinearMap.det L.toLinearMap < 0 := by
          rw [mul_assoc,← h]
          norm_num
        have hD : 0 < LinearMap.det L.toLinearMap := by
          by_contra! hD
          exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hC.le hD)) e
        unfold retainedCoordinateSign
        rw [ite_eq_right hA]
        simpa using hD

/-- The canonical tangent identification for an actual open submanifold. -/
theorem openInclusion_mfderiv_eq_id {M : Type*} [TopologicalSpace M] [ChartedSpace V4 M]
    (U : TopologicalSpace.Opens M) (p : U) :
    mfderiv I4 I4 (Subtype.val : U → M) p = ContinuousLinearMap.id ℝ V4 := by
  have hD : MDifferentiableAt I4 I4 (Subtype.val : U → M) p :=
    (contMDiff_subtype_val (n := ∞) p).mdifferentiableAt (by simp)
  have he : writtenInExtChartAt I4 I4 p (Subtype.val : U → M) =ᶠ[𝓝 (extChartAt I4 p p)] id := by
    let A := chartAt V4 p.val
    let R := chartAt V4 p
    have hin : R.target ∈ 𝓝 (R p) :=
      R.open_target.mem_nhds (R.map_source (mem_chart_source V4 p))
    change (fun z => A (R.symm z).val) =ᶠ[𝓝 (R p)] id
    filter_upwards [hin] with z hzt
    change R (R.symm z) = z
    exact R.right_inv hzt
  unfold mfderiv
  rw [ite_eq_left hD]
  change (fderivWithin ℝ (writtenInExtChartAt I4 I4 p (Subtype.val : U → M))
    (range (I4 : V4 → V4)) (extChartAt I4 p p)) = _
  rw [show range (I4 : V4 → V4) = univ by simp, fderivWithin_univ, he.fderiv_eq, fderiv_id]

/-- Corrected coordinate determinant of the exact registered GP01 outgoing
collar derivative, in the actual GP02 source and retained chart models. -/
theorem actual_CT04_outgoing_collar_corrected_det (u : GP031043Outgoing.actualOutgoingCapBand x d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let A := G.ambientOrientation.topForm (P.outgoing u).val.val
    A b4 ≠ 0 ∧
      0 < retainedCoordinateSign A * (-1 : ℝ) *
        LinearMap.det (mfderiv I4 I4 P.outgoing u).toLinearMap := by
  let := G.ambientCharts
  let := G.ambientManifold
  let D := P.outgoing
  let A := G.ambientOrientation.topForm (D u).val.val
  obtain ⟨c,hc,h⟩ := P.outgoing_oriented u
  have hp := h b4
  have hA : mfderiv I4 I4 (fun z : GP031043Outgoing.actualOutgoingCapBand x d => z.val.val) u =
      ContinuousLinearMap.id ℝ V4 := by
    change mfderiv I4 I4 ((Subtype.val : capAttachmentBall x d → V4) ∘
      (Subtype.val : GP031043Outgoing.actualOutgoingCapBand x d → capAttachmentBall x d)) u = _
    rw [mfderiv_comp u ((contMDiff_subtype_val (n := ∞) u.val).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) u).mdifferentiableAt (by simp)),
      openInclusion_mfderiv_eq_id,openInclusion_mfderiv_eq_id]
    rfl
  have hB : mfderiv I4 I4 (fun z => (D z).val.val) u = mfderiv I4 I4 D u := by
    change mfderiv I4 I4 ((Subtype.val : capAttachmentOriginalPiece x d G → Completion.Ambient d.disk)
      ∘ (Subtype.val : actualOriginalSideBand x d G true → capAttachmentOriginalPiece x d G) ∘ D) u = _
    have hs : ContMDiff I4 I4 ∞ ((Subtype.val : actualOriginalSideBand x d G true → capAttachmentOriginalPiece x d G) ∘ D) :=
      contMDiff_subtype_val.comp D.contMDiff
    rw [mfderiv_comp u ((contMDiff_subtype_val (n := ∞) (D u).val).mdifferentiableAt (by simp))
      ((hs u).mdifferentiableAt (by simp)),
      mfderiv_comp u ((contMDiff_subtype_val (n := ∞) (D u)).mdifferentiableAt (by simp))
        ((D.contMDiff u).mdifferentiableAt (by simp)),
      openInclusion_mfderiv_eq_id,openInclusion_mfderiv_eq_id]
    rfl
  change physicalCalibratedVolume true (fun i => mfderiv I4 I4
      (fun z : GP031043Outgoing.actualOutgoingCapBand x d => z.val.val) u (b4 i)) =
    c * A (fun i => mfderiv I4 I4 (fun z => (D z).val.val) u (b4 i)) at hp
  rw [hA,hB] at hp
  exact sign_corrected_det true A (mfderiv I4 I4 D u) c hc hp

/-- Corrected coordinate determinant of the exact registered GP01 incoming
collar derivative, in the actual GP02 source and retained chart models. -/
theorem actual_CT04_incoming_collar_corrected_det (u : GP031042Band.actualIncomingCapBand x d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let A := G.ambientOrientation.topForm (P.incoming u).val.val
    A b4 ≠ 0 ∧
      0 < retainedCoordinateSign A * (1 : ℝ) *
        LinearMap.det (mfderiv I4 I4 P.incoming u).toLinearMap := by
  let := G.ambientCharts
  let := G.ambientManifold
  let D := P.incoming
  let A := G.ambientOrientation.topForm (D u).val.val
  obtain ⟨c,hc,h⟩ := P.incoming_oriented u
  have hp := h b4
  have hA : mfderiv I4 I4 (fun z : GP031042Band.actualIncomingCapBand x d => z.val.val) u =
      ContinuousLinearMap.id ℝ V4 := by
    change mfderiv I4 I4 ((Subtype.val : incomingCapBall → V4) ∘
      (Subtype.val : GP031042Band.actualIncomingCapBand x d → incomingCapBall)) u = _
    rw [mfderiv_comp u ((contMDiff_subtype_val (n := ∞) u.val).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) u).mdifferentiableAt (by simp)),
      openInclusion_mfderiv_eq_id,openInclusion_mfderiv_eq_id]
    rfl
  have hB : mfderiv I4 I4 (fun z => (D z).val.val) u = mfderiv I4 I4 D u := by
    change mfderiv I4 I4 ((Subtype.val : capAttachmentOriginalPiece x d G → Completion.Ambient d.disk)
      ∘ (Subtype.val : actualOriginalSideBand x d G false → capAttachmentOriginalPiece x d G) ∘ D) u = _
    have hs : ContMDiff I4 I4 ∞ ((Subtype.val : actualOriginalSideBand x d G false → capAttachmentOriginalPiece x d G) ∘ D) :=
      contMDiff_subtype_val.comp D.contMDiff
    rw [mfderiv_comp u ((contMDiff_subtype_val (n := ∞) (D u).val).mdifferentiableAt (by simp))
      ((hs u).mdifferentiableAt (by simp)),
      mfderiv_comp u ((contMDiff_subtype_val (n := ∞) (D u)).mdifferentiableAt (by simp))
        ((D.contMDiff u).mdifferentiableAt (by simp)),
      openInclusion_mfderiv_eq_id,openInclusion_mfderiv_eq_id]
    rfl
  change physicalCalibratedVolume false (fun i => mfderiv I4 I4
      (fun z : GP031042Band.actualIncomingCapBand x d => z.val.val) u (b4 i)) =
    c * A (fun i => mfderiv I4 I4 (fun z => (D z).val.val) u (b4 i)) at hp
  rw [hA,hB] at hp
  exact sign_corrected_det false A (mfderiv I4 I4 D u) c hc hp

#print axioms actual_CT04_outgoing_collar_corrected_det
#print axioms actual_CT04_incoming_collar_corrected_det
end
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04CanonicalActualCollarDet

noncomputable section
set_option warningAsError true
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold CategoryTheory DifferentialGeometry.Topology
open scoped ContDiff Manifold InnerProductSpace Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04CanonicalActualReflectedCollar
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01 SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GP031042Band GP031043Outgoing GP031043OverlapV2 GP031044Record GP031045V2
open _root_.Topology
attribute [local instance] quotientTopology
open KnotHolonomy.ContractRevision20261029.ActualCollarFrameVolume
local notation "I4" => 𝓘(ℝ,V4)
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
variable (P : GP01Data x d G)

open CT04CanonicalActualCollarDet CT01IntegralPositiveNativeChartGerm
open scoped Matrix BigOperators

section Coordinates

def reverseFirst : V4 →ₗ[ℝ] V4 where
  toFun z := WithLp.toLp 2 (fun i : Fin 4 => if i = 0 then -z.ofLp i else z.ofLp i)
  map_add' z w := by
    ext i
    change (if i = 0 then -(z.ofLp i + w.ofLp i) else z.ofLp i + w.ofLp i) =
      (if i = 0 then -z.ofLp i else z.ofLp i) + (if i = 0 then -w.ofLp i else w.ofLp i)
    by_cases hi : i = 0 <;> simp [hi,add_comm]
  map_smul' c z := by
    ext i
    change (if i = 0 then -(c * z.ofLp i) else c * z.ofLp i) =
      c * (if i = 0 then -z.ofLp i else z.ofLp i)
    by_cases hi : i = 0 <;> simp [hi]

theorem reverseFirst_twice (z : V4) : reverseFirst (reverseFirst z) = z := by
  ext i
  change (if i = 0 then -(if i = 0 then -z.ofLp i else z.ofLp i)
    else (if i = 0 then -z.ofLp i else z.ofLp i)) = z.ofLp i
  by_cases hi : i = 0 <;> simp [hi]

theorem reverseFirst_det : LinearMap.det reverseFirst = -1 := by
  rw [← LinearMap.det_toMatrix b4]
  have he : LinearMap.toMatrix b4 b4 reverseFirst =
      Matrix.diagonal (fun i : Fin 4 => if i = 0 then (-1:ℝ) else 1) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (if i = 0 then -(b4 j).ofLp i else (b4 j).ofLp i) = _
    by_cases hi : i = 0
    · subst i
      by_cases hj : (0 : Fin 4) = j <;>
        simp [b4,EuclideanSpace.basisFun_apply,hj]
    · by_cases hij : i = j <;>
        simp [b4,EuclideanSpace.basisFun_apply,hi,hij]
  rw [he, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp

def correction (reflect : Bool) : V4 →L[ℝ] V4 :=
  if reflect then reverseFirst.toContinuousLinearMap else ContinuousLinearMap.id ℝ V4

theorem correction_det (r : Bool) :
    LinearMap.det (correction r).toLinearMap = if r then (-1:ℝ) else 1 := by
  cases r
  · simp [correction]
  · exact reverseFirst_det

theorem correction_twice (r : Bool) (z : V4) : correction r (correction r z) = z := by
  cases r
  · rfl
  · exact reverseFirst_twice z

def correctionHomeo (r : Bool) : V4 ≃ₜ V4 where
  toFun := correction r
  invFun := correction r
  left_inv := correction_twice r
  right_inv := correction_twice r
  continuous_toFun := (correction r).continuous
  continuous_invFun := (correction r).continuous

def fromSignedCenter (r : Bool) (p : V4) : V4 ≃ₜ V4 :=
  (correctionHomeo r).trans (Homeomorph.addRight p)
def toSignedCenter (r : Bool) (p : V4) : V4 ≃ₜ V4 :=
  (Homeomorph.subRight p).trans (correctionHomeo r)

def signedCenteredTransition (e : OpenPartialHomeomorph V4 V4)
    (p : V4) (r s : Bool) : OpenPartialHomeomorph V4 V4 :=
  ((fromSignedCenter r p).toOpenPartialHomeomorph.trans e).trans
    (toSignedCenter s (e p)).toOpenPartialHomeomorph

theorem signedCentered_apply (e : OpenPartialHomeomorph V4 V4) (p : V4)
    (r s : Bool) (z : V4) :
    signedCenteredTransition e p r s z = correction s (e (correction r z + p) - e p) := rfl

theorem signedCentered_zero (e : OpenPartialHomeomorph V4 V4) (p : V4) (r s : Bool) :
    signedCenteredTransition e p r s 0 = 0 := by
  rw [signedCentered_apply,map_zero,zero_add,sub_self,map_zero]

theorem signedCentered_source (e : OpenPartialHomeomorph V4 V4) (p : V4)
    (r s : Bool) (hp : p ∈ e.source) : 0 ∈ (signedCenteredTransition e p r s).source := by
  change ((True ∧ correction r 0 + p ∈ e.source) ∧ True)
  simp [hp]

theorem signedCentered_derivative (e : OpenPartialHomeomorph V4 V4) (p : V4)
    (r s : Bool) {L : V4 →L[ℝ] V4} (h : HasFDerivAt e L p) :
    HasFDerivAt (signedCenteredTransition e p r s) ((correction s).comp (L.comp (correction r))) 0 := by
  have h₁ : HasFDerivAt (fun z => correction r z + p) (correction r) (0:V4) :=
    (correction r).hasFDerivAt.add_const p
  have h₂ := (show HasFDerivAt e L (correction r 0 + p) by simpa using h).comp 0 h₁
  have h₃ := h₂.sub_const (e p)
  have h₄ := (correction s).hasFDerivAt.comp 0 h₃
  exact h₄

end Coordinates

section ActualChart
variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace V4 M] [ChartedSpace V4 N]

def rawCollarTransition (D : Diffeomorph I4 I4 M N ∞) (q : M) :
    OpenPartialHomeomorph V4 V4 :=
  (((chartAt V4 q).symm.trans D.toHomeomorph.toOpenPartialHomeomorph).trans (chartAt V4 (D q)))

theorem rawCollar_source (D : Diffeomorph I4 I4 M N ∞) (q : M) :
    chartAt V4 q q ∈ (rawCollarTransition D q).source := by
  have hq := mem_chart_source V4 q
  change ((chartAt V4 q q ∈ (chartAt V4 q).target ∧ True) ∧
    D ((chartAt V4 q).symm (chartAt V4 q q)) ∈ (chartAt V4 (D q)).source)
  rw [(chartAt V4 q).left_inv hq]
  exact ⟨⟨(chartAt V4 q).map_source hq,trivial⟩,mem_chart_source V4 (D q)⟩

theorem rawCollar_derivative (D : Diffeomorph I4 I4 M N ∞) (q : M) :
    HasFDerivAt (rawCollarTransition D q) (mfderiv I4 I4 D q) (chartAt V4 q q) := by
  have h := ((D.contMDiff q).mdifferentiableAt (by simp)).hasMFDerivAt.2
  have hu : Set.range I4 = (univ : Set V4) := by simp
  rw [hu, hasFDerivWithinAt_univ] at h
  exact h

/-- The actual reflected and centered overlap given by the same
original GP01 collar diffeomorphism, not a local class replacement. -/
def signedCollar (D : Diffeomorph I4 I4 M N ∞) (q : M) (r s : Bool) :=
  signedCenteredTransition (rawCollarTransition D q) (chartAt V4 q q) r s

theorem signedCollar_local_four_identity (D : Diffeomorph I4 I4 M N ∞) (q : M) (r s : Bool)
    (h : 0 < (if s then (-1:ℝ) else 1) * (if r then (-1:ℝ) else 1) *
      LinearMap.det (mfderiv I4 I4 D q).toLinearMap) :
    ∃ h0 : 0 ∈ (signedCollar D q r s).source,
    ∃ hz : signedCollar D q r s 0 = 0,
      (eqToHom (congrArg (integralLocalHomology 4) hz)).hom.comp
        (integralLocalHomologyOpenPartialHomeomorphIso 4 (signedCollar D q r s) 0 h0).hom.hom =
        LinearMap.id := by
  let e := signedCollar D q r s
  let L : V4 →L[ℝ] V4 := mfderiv I4 I4 D q
  let A := (correction s).comp (L.comp (correction r))
  have der : HasFDerivAt e A 0 :=
    signedCentered_derivative _ _ r s (rawCollar_derivative D q)
  have det : 0 < LinearMap.det A.toLinearMap := by
    change 0 < LinearMap.det ((correction s).toLinearMap.comp
      (L.toLinearMap.comp (correction r).toLinearMap))
    rw [LinearMap.det_comp,LinearMap.det_comp,correction_det,correction_det]
    have hv : (if s then (-1 : ℝ) else 1) *
        (LinearMap.det L.toLinearMap * (if r then (-1 : ℝ) else 1)) =
        (if s then (-1 : ℝ) else 1) * (if r then (-1 : ℝ) else 1) *
          LinearMap.det L.toLinearMap := by ring
    rw [hv]
    exact h
  let E := A.toContinuousLinearEquivOfDetNeZero det.ne'
  have h0 : 0 ∈ e.source := signedCentered_source _ _ _ _ (rawCollar_source D q)
  have hz : e 0 = 0 := signedCentered_zero _ _ _ _
  exact ⟨h0,hz,centered_positive_chart_local_degree e h0 hz E der det 3 (by simp)⟩

end ActualChart

private theorem reflectedSign_eq (t : ℝ) :
    (if decide (¬ 0 < t) then (-1 : ℝ) else 1) = if 0 < t then 1 else -1 := by
  rw [decide_not]
  by_cases h : 0 < t
  · rw [decide_eq_true h,ite_eq_left h]
    rfl
  · rw [decide_eq_false h,ite_eq_right h]
    rfl

/-- The indicated point is the exact registered outgoing band label. The
retained chart's correction uses its original ambient top form. -/
theorem actual_CT04_outgoing_signed_collar_H4_identity (u : GP031043Outgoing.actualOutgoingCapBand x d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let A := G.ambientOrientation.topForm (P.outgoing u).val.val
    let e := signedCollar P.outgoing u true (decide (¬ 0 < A b4))
    ∃ h0 : 0 ∈ e.source, ∃ hz : e 0 = 0,
      (eqToHom (congrArg (integralLocalHomology 4) hz)).hom.comp
        (integralLocalHomologyOpenPartialHomeomorphIso 4 e 0 h0).hom.hom =
        LinearMap.id := by
  let := G.ambientCharts
  let := G.ambientManifold
  let A := G.ambientOrientation.topForm (P.outgoing u).val.val
  have hv : (if decide (¬ 0 < A b4) then (-1:ℝ) else 1) = retainedCoordinateSign A :=
    reflectedSign_eq (A b4)
  apply signedCollar_local_four_identity
  rw [hv]
  exact (actual_CT04_outgoing_collar_corrected_det x d G P u).2

/-- The indicated point is the exact registered incoming band label. The
retained chart's correction uses its original ambient top form. -/
theorem actual_CT04_incoming_signed_collar_H4_identity (u : GP031042Band.actualIncomingCapBand x d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let A := G.ambientOrientation.topForm (P.incoming u).val.val
    let e := signedCollar P.incoming u false (decide (¬ 0 < A b4))
    ∃ h0 : 0 ∈ e.source, ∃ hz : e 0 = 0,
      (eqToHom (congrArg (integralLocalHomology 4) hz)).hom.comp
        (integralLocalHomologyOpenPartialHomeomorphIso 4 e 0 h0).hom.hom =
        LinearMap.id := by
  let := G.ambientCharts
  let := G.ambientManifold
  let A := G.ambientOrientation.topForm (P.incoming u).val.val
  have hv : (if decide (¬ 0 < A b4) then (-1:ℝ) else 1) = retainedCoordinateSign A :=
    reflectedSign_eq (A b4)
  apply signedCollar_local_four_identity
  rw [hv]
  exact (actual_CT04_incoming_collar_corrected_det x d G P u).2


/-- The same literal first-coordinate reflection, supplied as a continuous
linear equivalence for the canonically owned ambient orientation chart. -/
def actualCollarCorrectionLinearEquiv (b : Bool) : V4 ≃L[ℝ] V4 :=
  (correction b).toContinuousLinearEquivOfDetNeZero (by
    change LinearMap.det (correction b).toLinearMap ≠ 0
    rw [correction_det]
    cases b <;> norm_num)

theorem actualCollarCorrectionLinearEquiv_readback (b : Bool) :
    (actualCollarCorrectionLinearEquiv b).toContinuousLinearMap = correction b := rfl

theorem actualCollarCorrectionLinearEquiv_det (b : Bool) :
    (actualCollarCorrectionLinearEquiv b).toContinuousLinearMap.det =
      if b then (-1:ℝ) else 1 :=
  correction_det b


/-- The literal outgoing reflection reverses the native integral origin
class; the coefficient is the actual determinant sign, not a rank choice. -/
theorem actualCollarReflection_local_four_neg (z : integralLocalHomology 4 (0:V4)) :
    integralRelativeHomologyMap 4 (actualCollarCorrectionLinearEquiv true : C(V4,V4))
      (linearPreservesPuncture (actualCollarCorrectionLinearEquiv true)) z = -z := by
  have hd : LinearMap.det (actualCollarCorrectionLinearEquiv true).toLinearMap < 0 := by
    change (actualCollarCorrectionLinearEquiv true).toContinuousLinearMap.det < 0
    rw [actualCollarCorrectionLinearEquiv_det]
    norm_num
  have h := integralRelativeHomologyMap_linearEquiv_eq_det_sign (actualCollarCorrectionLinearEquiv true)
  rw [show Module.finrank ℝ V4 = 4 by simp,sign_neg hd] at h
  simpa using LinearMap.congr_fun h z

#print axioms actualCollarCorrectionLinearEquiv_det
#print axioms actualCollarReflection_local_four_neg
#print axioms signedCentered_derivative
#print axioms rawCollar_derivative
#print axioms actual_CT04_outgoing_signed_collar_H4_identity
#print axioms actual_CT04_incoming_signed_collar_H4_identity
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04CanonicalActualReflectedCollar
