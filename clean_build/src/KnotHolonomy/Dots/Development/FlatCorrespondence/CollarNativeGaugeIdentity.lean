import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarNativeScalarForm

/-! Native source identities for the constructed diagonal collar gauge. The
actual cover differential and its proved surjectivity transfer the ordinary
relative primitive calculation to genuine source tangent vectors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K))

/-- The previously constructed real function restricted to its true open source. -/
def collarNativeNormalizingFunction (q : ℝ) (x : collarSourceOpen (innerRadius K)) : ℝ :=
  collarNormalizingFunction K B q x.val

include b p in
theorem collarNativeNormalizingFunction_contMDiff (q : ℝ)
    (hperiod : collarCoverPrimitive K B q collarMeridianDeck = 0) :
    ContMDiff sourceModel 𝓘(ℝ, ℝ) ∞ (collarNativeNormalizingFunction K B q) := by
  intro x
  exact (((collarNormalizingFunction_contMDiffOn K b p B q hperiod) x.val x.property).contMDiffAt
    ((collarSourceDomain_isOpen (innerRadius K)).mem_nhds x.property)).comp x
      contMDiff_subtype_val.contMDiffAt

include b p in
theorem collarNativeNormalizingFunction_cover_derivative (q : ℝ)
    (hperiod : collarCoverPrimitive K B q collarMeridianDeck = 0) (w u : CollarLogCoordinates) :
    mvfderiv sourceModel (collarNativeNormalizingFunction K B q)
      (collarOpenCover (innerRadius K) (innerRadius_pos K) w)
      (mfderiv 𝓘(ℝ, CollarLogCoordinates) sourceModel
        (collarOpenCover (innerRadius K) (innerRadius_pos K)) w
        ((NormedSpace.fromTangentSpace w).symm u)) =
      fderiv ℝ (actualCollarRelativePrimitive K B q) w u := by
  have he : collarNativeNormalizingFunction K B q ∘
      collarOpenCover (innerRadius K) (innerRadius_pos K) = actualCollarRelativePrimitive K B q :=
    funext (collarNormalizingFunction_lift K b p B q hperiod)
  have hd := mvfderiv_comp w
    ((collarNativeNormalizingFunction_contMDiff K b p B q hperiod _).mdifferentiableAt (by simp))
    ((collarOpenCover_contMDiff (innerRadius K) (innerRadius_pos K) w).mdifferentiableAt (by simp))
  rw [he, mvfderiv_eq_fderiv] at hd
  have hv := DFunLike.congr_fun hd ((NormedSpace.fromTangentSpace w).symm u)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using hv.symm

/-- The existing angular form restricted through the actual open-source inclusion. -/
def collarNativeAngularForm (x : collarSourceOpen (innerRadius K)) : TangentSpace sourceModel x →L[ℝ] ℝ :=
  (sourceAngularForm x.val).comp
    (mfderiv sourceModel sourceModel (fun y : collarSourceOpen (innerRadius K) => y.val) x)

theorem collarNativeAngularForm_cover (w u : CollarLogCoordinates) :
    collarNativeAngularForm K (collarOpenCover (innerRadius K) (innerRadius_pos K) w)
      (mfderiv 𝓘(ℝ, CollarLogCoordinates) sourceModel
        (collarOpenCover (innerRadius K) (innerRadius_pos K)) w
        ((NormedSpace.fromTangentSpace w).symm u)) = u.2.2 := by
  have hV : ContMDiff sourceModel sourceModel ∞
      (fun y : collarSourceOpen (innerRadius K) => y.val) := contMDiff_subtype_val
  have hd := mfderiv_comp w
    ((hV _).mdifferentiableAt (by simp))
    ((collarOpenCover_contMDiff (innerRadius K) (innerRadius_pos K) w).mdifferentiableAt (by simp))
  have he : (fun y : collarSourceOpen (innerRadius K) => y.val) ∘
      collarOpenCover (innerRadius K) (innerRadius_pos K) = collarInnerPolar (innerRadius K) := rfl
  rw [he] at hd
  change sourceAngularForm (collarInnerPolar (innerRadius K) w)
    (((mfderiv sourceModel sourceModel (fun y : collarSourceOpen (innerRadius K) => y.val)
      (collarOpenCover (innerRadius K) (innerRadius_pos K) w)).comp
      (mfderiv 𝓘(ℝ, CollarLogCoordinates) sourceModel
        (collarOpenCover (innerRadius K) (innerRadius_pos K)) w))
      ((NormedSpace.fromTangentSpace w).symm u)) = _
  rw [← hd]
  exact sourceAngularForm_collarInnerPolar _ w u

set_option maxHeartbeats 800000 in
/-- The retained actual base-circle form pulls back to the longitudinal
coefficient at the fixed normal point, including the true native chain rule. -/
theorem collarLongitudinalForm_cover (w u : CollarLogCoordinates) :
    collarLongitudinalForm K B.val
      (collarClock (innerRadius K) (collarOpenCover (innerRadius K) (innerRadius_pos K) w))
      (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius K))
        (collarOpenCover (innerRadius K) (innerRadius_pos K) w)
        (mfderiv 𝓘(ℝ, CollarLogCoordinates) sourceModel
          (collarOpenCover (innerRadius K) (innerRadius_pos K)) w
          ((NormedSpace.fromTangentSpace w).symm u))) =
      zeroClosedScalarPullback K B (collarComplementCover K) (w.1, (0, 0)) (u.1, 0) := by
  let R := innerRadius K
  let hR := innerRadius_pos K
  let x := collarOpenCover R hR w
  let r : CollarLogCoordinates →L[ℝ] CollarLogCoordinates := normalBaseDerivative
  have hret := mfderiv_comp x
    ((collarBaseSection_contMDiff R hR _).mdifferentiableAt (by simp))
    ((collarClock_contMDiff R x).mdifferentiableAt (by simp))
  have hrc := mfderiv_comp w
    ((collarBaseRetraction_contMDiff R hR x).mdifferentiableAt (by simp))
    ((collarOpenCover_contMDiff R hR w).mdifferentiableAt (by simp))
  have he : collarBaseRetraction R hR ∘ collarOpenCover R hR = collarOpenCover R hR ∘ r :=
    funext (collarBaseRetraction_cover R hR)
  rw [he] at hrc
  have hcr := mfderiv_comp w
    ((collarOpenCover_contMDiff R hR (r w)).mdifferentiableAt (by simp))
    r.differentiableAt.mdifferentiableAt
  have hv := DFunLike.congr_fun (hrc.symm.trans hcr) ((NormedSpace.fromTangentSpace w).symm u)
  change collarNativeScalarForm K B.val (collarBaseRetraction R hR x)
    (((mfderiv (𝓡 1) sourceModel (collarBaseSection R hR) (collarClock R x)).comp
      (mfderiv sourceModel (𝓡 1) (collarClock R) x))
      (mfderiv 𝓘(ℝ, CollarLogCoordinates) sourceModel (collarOpenCover R hR) w
        ((NormedSpace.fromTangentSpace w).symm u))) = _
  rw [← hret]
  change collarNativeScalarForm K B.val (collarBaseRetraction R hR x)
    (((mfderiv sourceModel sourceModel (collarBaseRetraction R hR) x).comp
      (mfderiv 𝓘(ℝ, CollarLogCoordinates) sourceModel (collarOpenCover R hR) w))
      ((NormedSpace.fromTangentSpace w).symm u)) = _
  dsimp only [x]
  have hval := congrArg (collarNativeScalarForm K B.val
    (collarBaseRetraction R hR (collarOpenCover R hR w))) hv
  apply hval.trans
  simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv, r.fderiv,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  exact collarNativeScalarForm_cover K B (r w) (r u)

include b p in
/-- The ordinary cover calculation yields a literal identity on every actual
native collar tangent, by the constructed surjective covering derivative. -/
theorem collarNativeScalarForm_normalized (q : ℝ)
    (hperiod : collarCoverPrimitive K B q collarMeridianDeck = 0)
    (x : collarSourceOpen (innerRadius K)) (u : TangentSpace sourceModel x) :
    collarNativeScalarForm K B.val x u - mvfderiv sourceModel (collarNativeNormalizingFunction K B q) x u =
      -q * collarNativeAngularForm K x u +
        collarLongitudinalForm K B.val (collarClock (innerRadius K) x)
          (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius K)) x u) := by
  obtain ⟨w, rfl⟩ := collarOpenCover_surjective (innerRadius K) (innerRadius_pos K) x
  obtain ⟨v, rfl⟩ := collarOpenCover_mfderiv_surjective (innerRadius K) (innerRadius_pos K) w u
  have hv : (NormedSpace.fromTangentSpace w).symm (NormedSpace.fromTangentSpace w v) = v :=
    ContinuousLinearEquiv.symm_apply_apply _ v
  rw [← hv, collarNativeScalarForm_cover,
    collarNativeNormalizingFunction_cover_derivative K b p B q hperiod,
    collarNativeAngularForm_cover, collarLongitudinalForm_cover]
  exact actualCollarRelativePrimitive_original_remainder K b p B q w
    (NormedSpace.fromTangentSpace w v).1 (NormedSpace.fromTangentSpace w v).2

include b p in
/-- The constructed full SU2 gauge has the genuine native normal form on the
actual open collar. The remaining covector is pulled back from the base circle. -/
theorem collarNativeGauge_normalForm
    (hB : ∀ x v, SU2Coordinates.rootProjection (B.val x v) = 0) (q : ℝ)
    (hperiod : collarCoverPrimitive K B q collarMeridianDeck = 0)
    (x : collarSourceOpen (innerRadius K)) (u : TangentSpace sourceModel x) :
    manifoldGaugeTransform sourceModel
      (manifoldPullback sourceModel (𝓡 3) (su2FormToMatrix (𝓡 3) B.val) (collarTubeMap K))
      (fun y : collarSourceOpen (innerRadius K) => collarNormalizingGauge K B q y.val) x u =
      (-q * collarNativeAngularForm K x u +
        collarLongitudinalForm K B.val (collarClock (innerRadius K) x)
          (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius K)) x u)) • H := by
  rw [collarNativeMatrixForm_eq_diagonal K B.val hB]
  change manifoldGaugeTransform sourceModel (fun y => (collarNativeScalarForm K B.val y).smulRight H)
    (fun y => Family.SU2Characters.meridian (collarNativeNormalizingFunction K B q y)) x u = _
  rw [manifoldGaugeTransform_diagonal_exponential sourceModel _ _
    ((collarNativeNormalizingFunction_contMDiff K b p B q hperiod x).mdifferentiableAt (by simp)),
    collarNativeScalarForm_normalized K b p B q hperiod]

/-- The existing cutoff reference is literally in its normal model throughout
the actual open inner source, with the same inclusion tangent map. -/
theorem collarReferencePullback_eq (q : ℝ) (x : collarSourceOpen (innerRadius K))
    (u : TangentSpace sourceModel x) :
    manifoldPullback sourceModel sourceModel (sourceReferenceForm K q)
      (fun y : collarSourceOpen (innerRadius K) => y.val) x u =
      (-q * collarNativeAngularForm K x u) • H := by
  rw [manifoldPullback_apply, sourceReferenceForm_near K q x.val x.property.2.le]
  simp only [ContinuousLinearMap.smulRight_apply, collarNativeAngularForm,
    ContinuousLinearMap.comp_apply, smul_smul]
  congr 1
  ring

include b p in
/-- Exact native reference-plus-longitudinal identity for the actual constructed
abelian collar gauge. No zero longitudinal period or singular-domain claim. -/
theorem collarNativeGauge_reference_plus_longitude
    (hB : ∀ x v, SU2Coordinates.rootProjection (B.val x v) = 0) (q : ℝ)
    (hperiod : collarCoverPrimitive K B q collarMeridianDeck = 0)
    (x : collarSourceOpen (innerRadius K)) (u : TangentSpace sourceModel x) :
    manifoldGaugeTransform sourceModel
      (manifoldPullback sourceModel (𝓡 3) (su2FormToMatrix (𝓡 3) B.val) (collarTubeMap K))
      (fun y : collarSourceOpen (innerRadius K) => collarNormalizingGauge K B q y.val) x u =
      manifoldPullback sourceModel sourceModel (sourceReferenceForm K q)
        (fun y : collarSourceOpen (innerRadius K) => y.val) x u +
      collarLongitudinalForm K B.val (collarClock (innerRadius K) x)
        (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius K)) x u) • H := by
  rw [collarNativeGauge_normalForm K b p B hB q hperiod, collarReferencePullback_eq, add_smul]

end KnotHolonomy.Dots.Development.FlatCorrespondence
