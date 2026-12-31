import KnotHolonomy.ProofExecution20261021.SourceMovieOrientationTransport
import KnotHolonomy.Family.KnotTubeInverseNormalDifferential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact

/-! Actual DS0/R1 fixed native-tube transition, full finite-unit draft.
All-circle normal determinant, actual complex coefficients, compact uniform
C1 remainder and principal half-plane are proved below from the SAME actual F.
No generic Taylor certificate, new axiom or assumed supplier is inserted.
This unregistered source is not yet a kernel-validated result.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.SourceNativeTubeTransition
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011 TargetConvention
open TargetActualMeridian
open KnotNormalOrientation
open KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization
open KnotHolonomy.ProofExecution20261021.SourceAnalyticTransport

local instance sourceSphereDimension : Fact (Module.finrank ℝ SphereChart.E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
open KnotHolonomy.ProofExecution20261021.SourceMarkedFamilyAlignment

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceNativeTubeTransition.LAST.txt" "SOURCE_TUBE_START_ACTUAL_NOT_PASS")
  Lean.logInfo "SOURCE_TUBE_START_ACTUAL_NOT_PASS"

/-- Same chosen whole movie followed by the literal sphere reflection. -/
def actualAmbient (m : ℕ) (hm : 2 ≤ m) : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3 :=
  (actualEndpointSphereDiffeomorph m hm).trans TwoTermRationalNumerator.spherePlaneMirror

@[simp] theorem actualAmbient_apply (m : ℕ) (hm : 2 ≤ m) (q : S3) :
    actualAmbient m hm q =
      TwoTermRationalNumerator.spherePlaneMirror (actualEndpointSphereDiffeomorph m hm q) := rfl

/-- Exact whole-function agreement with the already accepted complement F. -/
theorem actualAmbient_sameF (m : ℕ) (hm : 2 ≤ m)
    (p : KnotComplement.Complement (sourceRepresentative m)) :
    actualAmbient m hm (p : S3) = (fixedComplementDiffeomorph m hm p : S3) :=
  (fixedComplementDiffeomorph_apply_coe m hm p).symm

/-- The original positive source clock is retained on every axis point. -/
theorem actualAmbient_axis (m : ℕ) (hm : 2 ≤ m) (s : Circle) :
    actualAmbient m hm (sourceRepresentative m s) =
      targetRepresentative m (TwoBoxSourceClock.sourceDiffeomorph m s) := by
  rw [actualAmbient_apply, actualEndpointSphereDiffeomorph_pointwise]
  exact (targetRepresentative_literal_mirror m _).symm

/-- Literal original tube inverse, including its actual off-target total values. -/
def transition (m : ℕ) (hm : 2 ≤ m) : Source → Source :=
  InverseDerivative.fullMappedCoordinates (sourceRepresentative m)
    (targetRepresentative m) (actualAmbient m hm)

/-- Smoothness is asserted only on the actual open preimage of the target tube. -/
def transitionRegion (m : ℕ) (hm : 2 ≤ m) : Set Source :=
  (actualAmbient m hm ∘ tubeMap (sourceRepresentative m)) ⁻¹'
    (tubeImageOpen (targetRepresentative m) : Set S3)

theorem transitionRegion_isOpen (m : ℕ) (hm : 2 ≤ m) :
    IsOpen (transitionRegion m hm) :=
  (tubeImageOpen (targetRepresentative m)).isOpen.preimage
    ((actualAmbient m hm).continuous.comp (tubeMap_contMDiff (sourceRepresentative m)).continuous)

theorem transition_axis (m : ℕ) (hm : 2 ≤ m) (s : Circle) :
    transition m hm (s, 0) = (TwoBoxSourceClock.sourceDiffeomorph m s, 0) :=
  mappedFiberCoordinates_zero (sourceRepresentative m) (targetRepresentative m)
    (actualAmbient m hm) s _ (actualAmbient_axis m hm s)

theorem zeroSection_subset_transitionRegion (m : ℕ) (hm : 2 ≤ m) :
    zeroSection ⊆ transitionRegion m hm := by
  rintro _ ⟨s, rfl⟩
  change actualAmbient m hm (tubeMap (sourceRepresentative m) (s, 0)) ∈
    (tubeImageOpen (targetRepresentative m) : Set S3)
  rw [tubeMap_zero, actualAmbient_axis]
  exact knotImage_subset_tubeImage (targetRepresentative m)
    ⟨TwoBoxSourceClock.sourceDiffeomorph m s, rfl⟩

theorem transition_contMDiffOn (m : ℕ) (hm : 2 ≤ m) :
    ContMDiffOn sourceModel sourceModel ∞ (transition m hm) (transitionRegion m hm) := by
  intro p hp
  have hi : ContMDiffAt (𝓡 3) sourceModel ∞
      (tubularHomeomorph (targetRepresentative m)).symm
      (actualAmbient m hm (tubeMap (sourceRepresentative m) p)) :=
    (tubularHomeomorph_contMDiffOn_symm (targetRepresentative m) _ hp).contMDiffAt
      ((tubularHomeomorph (targetRepresentative m)).open_target.mem_nhds hp)
  exact (hi.comp p ((actualAmbient m hm).contMDiff.contMDiffAt.comp p
    (tubeMap_contMDiff (sourceRepresentative m)).contMDiffAt)).contMDiffWithinAt

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceNativeTubeTransition.LAST.txt" "SOURCE_TUBE_ACTUAL_AXIS_SMOOTH_NOT_PASS")
  Lean.logInfo "SOURCE_TUBE_ACTUAL_AXIS_SMOOTH_NOT_PASS"

/-- Compactness of the actual entire axis supplies one closed-radius margin. -/
theorem exists_uniform_transition_radius (m : ℕ) (hm : 2 ≤ m) :
    ∃ r : ℝ, 0 < r ∧ r ≤ tubeRadius (sourceRepresentative m) ∧
      ∀ p : Source, ‖p.2‖ ≤ r → p ∈ transitionRegion m hm := by
  obtain ⟨ε, hε, hsubset⟩ := zeroSection_isCompact.exists_thickening_subset_open
    (transitionRegion_isOpen m hm) (zeroSection_subset_transitionRegion m hm)
  refine ⟨min (ε / 2) (tubeRadius (sourceRepresentative m)),
    lt_min (half_pos hε) (tubeRadius_pos _), min_le_right _ _, ?_⟩
  intro p hp
  exact hsubset (mem_zeroSection_thickening p ε
    (lt_of_le_of_lt (hp.trans (min_le_left _ _)) (half_lt_self hε)))

/-- Actual normal map in the original real/imaginary E2 coordinates. -/
def normal (m : ℕ) (hm : 2 ≤ m) (s : Circle) : E2 → E2 :=
  mappedTransverseCoordinates (sourceRepresentative m) (targetRepresentative m)
    (actualAmbient m hm) s

def normalDerivative (m : ℕ) (hm : 2 ≤ m) (s : Circle) : E2 →L[ℝ] E2 :=
  mappedTransverseDerivative (sourceRepresentative m) (targetRepresentative m)
    (actualAmbient m hm) s

def normalDerivativeEquiv (m : ℕ) (hm : 2 ≤ m) (s : Circle) : E2 ≃L[ℝ] E2 :=
  InverseDerivative.mappedTransverseDerivativeEquiv
    (sourceRepresentative m) (targetRepresentative m) (actualAmbient m hm)
    (TwoBoxSourceClock.sourceDiffeomorph m) (actualAmbient_axis m hm) s

theorem normal_zero (m : ℕ) (hm : 2 ≤ m) (s : Circle) : normal m hm s 0 = 0 :=
  mappedTransverseCoordinates_zero (sourceRepresentative m) (targetRepresentative m)
    (actualAmbient m hm) s _ (actualAmbient_axis m hm s)

theorem normalDerivativeEquiv_readback (m : ℕ) (hm : 2 ≤ m) (s : Circle) :
    (normalDerivativeEquiv m hm s).toContinuousLinearMap = normalDerivative m hm s :=
  InverseDerivative.mappedTransverseDerivativeEquiv_toContinuousLinearMap
    (sourceRepresentative m) (targetRepresentative m) (actualAmbient m hm)
    (TwoBoxSourceClock.sourceDiffeomorph m) (actualAmbient_axis m hm) s

/-- Actual partial derivatives vary jointly in the original flat E2 carriers.
The parameterized manifold theorem is reduced using its model-space readback. -/
theorem partialNormalDerivative_contMDiffOn (m : ℕ) (hm : 2 ≤ m) :
    ContMDiffOn sourceModel 𝓘(ℝ, E2 →L[ℝ] E2) ∞
      (fun p : Source => fderiv ℝ (normal m hm p.1) p.2) (transitionRegion m hm) := by
  intro p hp
  have htransition : ContMDiffAt sourceModel sourceModel ∞ (transition m hm) p :=
    (transition_contMDiffOn m hm).contMDiffAt ((transitionRegion_isOpen m hm).mem_nhds hp)
  have hnormal : ContMDiffAt sourceModel 𝓘(ℝ, E2) ∞
      (fun q : Source => normal m hm q.1 q.2) p :=
    contMDiffAt_snd.comp p htransition
  let f : Source → E2 → E2 := fun q w => normal m hm q.1 w
  let g : Source → E2 := Prod.snd
  have hproj : ContMDiffAt (sourceModel.prod 𝓘(ℝ, E2)) sourceModel ∞
      (fun q : Source × E2 => (q.1.1, q.2)) (p, g p) :=
    contMDiffAt_fst.fst.prodMk contMDiffAt_snd
  have hf : ContMDiffAt (sourceModel.prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (Function.uncurry f) (p, g p) :=
    hnormal.comp (p, g p) hproj
  have hg : ContMDiffAt sourceModel 𝓘(ℝ, E2) ∞ g p := contMDiffAt_snd
  have h := hf.mfderiv f g hg (m := ∞) (by simp)
  rw [inTangentCoordinates_model_space] at h
  have heq : (fun x : Source => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f x) (g x)) =
      (fun x : Source => fderiv ℝ (normal m hm x.1) x.2) := by
    funext x
    rw [mfderiv_eq_fderiv]
    ext v
    rfl
  rw [heq] at h
  exact h.contMDiffWithinAt

/-- Differentiate the literal whole ambient reflection after the exact movie. -/
private theorem actualAmbient_mvfderiv (m : ℕ) (hm : 2 ≤ m) (q : S3)
    (v : TangentSpace (𝓡 3) q) :
    mvfderiv (𝓡 3) (fun x : S3 => (actualAmbient m hm x : SphereChart.E4)) q v =
      TwoTermRationalNumerator.ambientPlaneMirror
        (KnotHolonomy.Dots.Development.SphereIntegration.sphereAmbientTangent (actualEndpointSphereDiffeomorph m hm q)
          (mfderiv (𝓡 3) (𝓡 3) (actualEndpointSphereDiffeomorph m hm) q v)) := by
  let E := actualEndpointSphereDiffeomorph m hm
  let M : SphereChart.E4 →L[ℝ] SphereChart.E4 :=
    TwoTermRationalNumerator.ambientPlaneMirror.toContinuousLinearEquiv.toContinuousLinearMap
  have hfun : (fun x : S3 => (actualAmbient m hm x : SphereChart.E4)) =
      M ∘ ((Subtype.val : S3 → SphereChart.E4) ∘ E) := rfl
  have he := E.mdifferentiable (by simp) q
  have hc := ((contMDiff_coe_sphere (m := ∞) (n := 3)).mdifferentiable
    (by simp) (E q))
  have hM : MDifferentiableAt 𝓘(ℝ, SphereChart.E4) 𝓘(ℝ, SphereChart.E4)
      M (E q : SphereChart.E4) :=
    (M.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
  let H : S3 → SphereChart.E4 := (Subtype.val : S3 → SphereChart.E4) ∘ E
  have hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, SphereChart.E4) H q := hc.comp q he
  have hlin : mvfderiv (𝓡 3) (M ∘ H) q = M.comp (mvfderiv (𝓡 3) H q) := by
    rw [mvfderiv_comp q hM hh, mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    ext w
    rfl
  have hH : mvfderiv (𝓡 3) H q =
      (KnotHolonomy.Dots.Development.SphereIntegration.sphereAmbientTangent (E q)).comp
        (mfderiv (𝓡 3) (𝓡 3) E q) := by
    dsimp only [H]
    rw [mvfderiv_comp q hc he]
    rfl
  rw [hfun]
  change mvfderiv (𝓡 3) (M ∘ H) q v = _
  rw [hlin, hH]
  rfl

/-- Pushed original normal-normal-angular frame at each actual source point. -/
def actualPushedFrame (m : ℕ) (hm : 2 ≤ m) (s : Circle) : Matrix (Fin 4) (Fin 4) ℝ :=
  rowFrame (ambientPosition (targetRepresentative m) (TwoBoxSourceClock.sourceDiffeomorph m s))
    (InverseDerivative.actualAmbientPushforward (sourceRepresentative m) (actualAmbient m hm) s
      (0, LinearCircle.eZero))
    (InverseDerivative.actualAmbientPushforward (sourceRepresentative m) (actualAmbient m hm) s
      (0, LinearCircle.eOne))
    (InverseDerivative.actualAmbientPushforward (sourceRepresentative m) (actualAmbient m hm) s
      (angularDirection s, 0))

/-- No complement-only orientation theorem is applied at an axis point. -/
theorem actualPushedFrame_det_neg (m : ℕ) (hm : 2 ≤ m) (s : Circle) :
    (actualPushedFrame m hm s).det < 0 := by
  let K := sourceRepresentative m
  let E := actualEndpointSphereDiffeomorph m hm
  let v : Fin 3 → TangentSpace (𝓡 3) (K s) :=
    ![zeroDifferentialEquiv K s (0, LinearCircle.eZero),
      zeroDifferentialEquiv K s (0, LinearCircle.eOne),
      zeroDifferentialEquiv K s (angularDirection s, 0)]
  have hsource : 0 < (rowFrame (K s : SphereChart.E4)
      (KnotHolonomy.Dots.Development.SphereIntegration.sphereAmbientTangent (K s) (v 0))
      (KnotHolonomy.Dots.Development.SphereIntegration.sphereAmbientTangent (K s) (v 1))
      (KnotHolonomy.Dots.Development.SphereIntegration.sphereAmbientTangent (K s) (v 2))).det := by
    change 0 < (rowFrame (ambientPosition K s)
      (mvfderiv (𝓡 3) (Subtype.val : S3 → SphereChart.E4) (K s)
        (zeroDifferentialEquiv K s (0, LinearCircle.eZero)))
      (mvfderiv (𝓡 3) (Subtype.val : S3 → SphereChart.E4) (K s)
        (zeroDifferentialEquiv K s (0, LinearCircle.eOne)))
      (mvfderiv (𝓡 3) (Subtype.val : S3 → SphereChart.E4) (K s)
        (zeroDifferentialEquiv K s (angularDirection s, 0)))).det
    rw [InverseDerivative.sourceZeroDifferential_normal_ambient_corePoint,
      InverseDerivative.sourceZeroDifferential_normal_ambient_corePoint,
      InverseDerivative.sourceZeroDifferential_angular_ambient_corePoint,
      normalDirections_apply, normalDirections_apply]
    have hcycle : 0 < (rowFrame (ambientPosition K s) (unitNormal K s)
        (secondNormal K s) (angularTangent K s)).det := by
      rw [Shear.rowFrame_tangent_cycle_det]
      exact tangentFrame_det_pos K s
    simpa [LinearCircle.eZero, LinearCircle.eOne] using hcycle
  have hpos := SourceMovieOrientationTransport.actual_endpoint_outward_pos m hm (K s) v hsource
  have hmirror := TargetPeripheralTransport.mirror_rowFrame_det (E (K s) : SphereChart.E4)
    (KnotHolonomy.Dots.Development.SphereIntegration.sphereAmbientTangent (E (K s)) (mfderiv (𝓡 3) (𝓡 3) E (K s) (v 0)))
    (KnotHolonomy.Dots.Development.SphereIntegration.sphereAmbientTangent (E (K s)) (mfderiv (𝓡 3) (𝓡 3) E (K s) (v 1)))
    (KnotHolonomy.Dots.Development.SphereIntegration.sphereAmbientTangent (E (K s)) (mfderiv (𝓡 3) (𝓡 3) E (K s) (v 2)))
  have hneg : (rowFrame (actualAmbient m hm (K s) : SphereChart.E4)
      (mvfderiv (𝓡 3) (fun q : S3 => (actualAmbient m hm q : SphereChart.E4)) (K s) (v 0))
      (mvfderiv (𝓡 3) (fun q : S3 => (actualAmbient m hm q : SphereChart.E4)) (K s) (v 1))
      (mvfderiv (𝓡 3) (fun q : S3 => (actualAmbient m hm q : SphereChart.E4)) (K s) (v 2))).det < 0 := by
    rw [actualAmbient_mvfderiv, actualAmbient_mvfderiv, actualAmbient_mvfderiv]
    change (rowFrame (TwoTermRationalNumerator.ambientPlaneMirror (E (K s) : SphereChart.E4))
      _ _ _).det < 0
    rw [hmirror]
    linarith
  rw [show K = sourceRepresentative m from rfl, actualAmbient_axis] at hneg
  have hv0 : v 0 = zeroDifferentialEquiv (sourceRepresentative m) s (0, LinearCircle.eZero) := rfl
  have hv1 : v 1 = zeroDifferentialEquiv (sourceRepresentative m) s (0, LinearCircle.eOne) := rfl
  have hv2 : v 2 = zeroDifferentialEquiv (sourceRepresentative m) s (angularDirection s, 0) := rfl
  rw [hv0, hv1, hv2] at hneg
  unfold actualPushedFrame InverseDerivative.actualAmbientPushforward
  erw [tubeMap_zero]
  exact hneg

/-- Isolate the literal all-circle normal determinant with positive clock factors. -/
theorem actualPushedFrame_det (m : ℕ) (hm : 2 ≤ m) (s : Circle) :
    (actualPushedFrame m hm s).det =
      (angularScale (TwoBoxSourceClock.sourceDiffeomorph m) s *
        ‖angularTangent (targetRepresentative m) (TwoBoxSourceClock.sourceDiffeomorph m s)‖) *
          LinearCircle.det2 (normalDerivative m hm s) := by
  let K := sourceRepresentative m
  let L := targetRepresentative m
  let e := actualAmbient m hm
  let clock := TwoBoxSourceClock.sourceDiffeomorph m
  let hpoint := actualAmbient_axis m hm
  unfold actualPushedFrame
  rw [InverseDerivative.actualAmbientPushforward_normal_shear K L e clock hpoint s,
    InverseDerivative.actualAmbientPushforward_normal_shear K L e clock hpoint s,
    InverseDerivative.actualAmbientPushforward_angular_scale K L e clock hpoint s,
    normalDirections_apply, normalDirections_apply]
  conv_lhs => rw [angularTangent_eq_norm_smul_unitTangent]
  simp only [smul_smul]
  rw [add_comm ((InverseDerivative.normalTangentShearCoefficient K L e clock hpoint s
      LinearCircle.eZero * ‖angularTangent L (clock s)‖) • unitTangent L (clock s)),
    add_comm ((InverseDerivative.normalTangentShearCoefficient K L e clock hpoint s
      LinearCircle.eOne * ‖angularTangent L (clock s)‖) • unitTangent L (clock s)),
    Shear.rowFrame_normal_shear_det, Shear.rowFrame_tangent_cycle_det, unitFrame_det]
  simp only [mul_one, LinearCircle.det2]
  all_goals rfl

theorem normalDerivative_det_neg (m : ℕ) (hm : 2 ≤ m) (s : Circle) :
    LinearCircle.det2 (normalDerivative m hm s) < 0 := by
  have hp := actualPushedFrame_det_neg m hm s
  rw [actualPushedFrame_det] at hp
  have hfactor : 0 < angularScale (TwoBoxSourceClock.sourceDiffeomorph m) s *
      ‖angularTangent (targetRepresentative m) (TwoBoxSourceClock.sourceDiffeomorph m s)‖ :=
    mul_pos (Clock.sourceDiffeomorph_angularScale_pos m s)
      (norm_pos_iff.mpr (angularTangent_ne_zero _ _))
  by_contra hd
  have hh := mul_nonneg hfactor.le (le_of_not_gt hd)
  linarith

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceNativeTubeTransition.LAST.txt" "SOURCE_TUBE_ACTUAL_NORMAL_DET_NEG_NOT_PASS")
  Lean.logInfo "SOURCE_TUBE_ACTUAL_NORMAL_DET_NEG_NOT_PASS"

/-- Fixed real-coordinate identification of the ORIGINAL normal plane. -/
def normalComplex : E2 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 => ℝ) 0) +
    (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 => ℝ) 1).smulRight Complex.I

@[simp] theorem normalComplex_apply (v : E2) :
    normalComplex v = ⟨v 0, v 1⟩ := by
  apply Complex.ext <;> simp [normalComplex]

theorem normalComplex_norm (v : E2) : ‖normalComplex v‖ = ‖v‖ := by
  have h : ‖normalComplex v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, normalComplex_apply]
    simpa [Complex.normSq_apply, pow_two] using (LinearCircle.norm_sq_coordinates v).symm
  nlinarith [norm_nonneg (normalComplex v), norm_nonneg v]

/-- Actual coordinate coefficients, never independent data or inputs. -/
def coefficientA (m : ℕ) (hm : 2 ≤ m) (s : Circle) : ℂ :=
  ⟨((normalDerivative m hm s LinearCircle.eZero) 0 +
      (normalDerivative m hm s LinearCircle.eOne) 1) / 2,
   ((normalDerivative m hm s LinearCircle.eZero) 1 -
      (normalDerivative m hm s LinearCircle.eOne) 0) / 2⟩

def coefficientB (m : ℕ) (hm : 2 ≤ m) (s : Circle) : ℂ :=
  ⟨((normalDerivative m hm s LinearCircle.eZero) 0 -
      (normalDerivative m hm s LinearCircle.eOne) 1) / 2,
   ((normalDerivative m hm s LinearCircle.eZero) 1 +
      (normalDerivative m hm s LinearCircle.eOne) 0) / 2⟩

theorem normalDerivative_complex (m : ℕ) (hm : 2 ≤ m) (s : Circle) (z : E2) :
    normalComplex (normalDerivative m hm s z) =
      coefficientA m hm s * normalComplex z +
        coefficientB m hm s * star (normalComplex z) := by
  have h0 := LinearCircle.linear_apply_zero (normalDerivative m hm s) z
  have h1 := LinearCircle.linear_apply_one (normalDerivative m hm s) z
  apply Complex.ext
  · simp only [coefficientA, coefficientB, normalComplex_apply, Complex.add_re,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    rw [h0]
    ring
  · simp only [coefficientA, coefficientB, normalComplex_apply, Complex.add_im,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    rw [h1]
    ring

theorem coefficient_norm_difference (m : ℕ) (hm : 2 ≤ m) (s : Circle) :
    ‖coefficientA m hm s‖ ^ 2 - ‖coefficientB m hm s‖ ^ 2 =
      LinearCircle.det2 (normalDerivative m hm s) := by
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [coefficientA, coefficientB, Complex.normSq_apply, LinearCircle.det2]
  ring

theorem coefficient_gap_pos (m : ℕ) (hm : 2 ≤ m) (s : Circle) :
    0 < ‖coefficientB m hm s‖ - ‖coefficientA m hm s‖ := by
  have hd := normalDerivative_det_neg m hm s
  rw [← coefficient_norm_difference] at hd
  nlinarith [norm_nonneg (coefficientA m hm s), norm_nonneg (coefficientB m hm s)]

theorem coefficientB_ne_zero (m : ℕ) (hm : 2 ≤ m) (s : Circle) :
    coefficientB m hm s ≠ 0 := by
  intro h
  have := coefficient_gap_pos m hm s
  rw [h, norm_zero] at this
  linarith [norm_nonneg (coefficientA m hm s)]

theorem normalDerivative_contMDiff (m : ℕ) (hm : 2 ≤ m) :
    ContMDiff (𝓡 1) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (normalDerivative m hm) := by
  intro s
  have hs : (s, (0 : E2)) ∈ transitionRegion m hm :=
    zeroSection_subset_transitionRegion m hm ⟨s, rfl⟩
  have h : ContMDiffAt sourceModel 𝓘(ℝ, E2 →L[ℝ] E2) ∞
      (fun p : Source => fderiv ℝ (normal m hm p.1) p.2) (s, (0 : E2)) :=
    (partialNormalDerivative_contMDiffOn m hm).contMDiffAt
      ((transitionRegion_isOpen m hm).mem_nhds hs)
  have hc : ContMDiffAt (𝓡 1) sourceModel ∞ (fun t : Circle => (t, (0 : E2))) s :=
    contMDiffAt_id.prodMk contMDiffAt_const
  change ContMDiffAt (𝓡 1) 𝓘(ℝ, E2 →L[ℝ] E2) ∞
    (fun t : Circle => fderiv ℝ (normal m hm t) 0) s
  exact h.comp s hc

private theorem derivative_coordinate_contMDiff (m : ℕ) (hm : 2 ≤ m)
    (v : E2) (i : Fin 2) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun s => normalDerivative m hm s v i) := by
  have h := (normalDerivative_contMDiff m hm).clm_apply
    (contMDiff_const : ContMDiff (𝓡 1) 𝓘(ℝ, E2) ∞ (fun _ : Circle => v))
  exact ((PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 => ℝ) i).contDiff (n := ∞)).contMDiff.comp h

theorem coefficientA_contMDiff (m : ℕ) (hm : 2 ≤ m) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (coefficientA m hm) := by
  have h00 := derivative_coordinate_contMDiff m hm LinearCircle.eZero 0
  have h10 := derivative_coordinate_contMDiff m hm LinearCircle.eZero 1
  have h01 := derivative_coordinate_contMDiff m hm LinearCircle.eOne 0
  have h11 := derivative_coordinate_contMDiff m hm LinearCircle.eOne 1
  have hr := ((h00.add h11).div₀
    (contMDiff_const : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun _ : Circle => (2 : ℝ)))
    (fun _ => by norm_num))
  have hi := ((h10.sub h01).div₀
    (contMDiff_const : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun _ : Circle => (2 : ℝ)))
    (fun _ => by norm_num))
  have hrc := (Complex.ofRealCLM.contDiff (n := ∞)).contMDiff.comp hr
  have hic := hi.smul
    (contMDiff_const : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun _ : Circle => Complex.I))
  convert hrc.add hic using 1
  funext s
  apply Complex.ext <;> simp [coefficientA]

theorem coefficientB_contMDiff (m : ℕ) (hm : 2 ≤ m) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (coefficientB m hm) := by
  have h00 := derivative_coordinate_contMDiff m hm LinearCircle.eZero 0
  have h10 := derivative_coordinate_contMDiff m hm LinearCircle.eZero 1
  have h01 := derivative_coordinate_contMDiff m hm LinearCircle.eOne 0
  have h11 := derivative_coordinate_contMDiff m hm LinearCircle.eOne 1
  have hr := ((h00.sub h11).div₀
    (contMDiff_const : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun _ : Circle => (2 : ℝ)))
    (fun _ => by norm_num))
  have hi := ((h10.add h01).div₀
    (contMDiff_const : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun _ : Circle => (2 : ℝ)))
    (fun _ => by norm_num))
  have hrc := (Complex.ofRealCLM.contDiff (n := ∞)).contMDiff.comp hr
  have hic := hi.smul
    (contMDiff_const : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun _ : Circle => Complex.I))
  convert hrc.add hic using 1
  funext s
  apply Complex.ext <;> simp [coefficientB]

def phase (m : ℕ) (hm : 2 ≤ m) (s : Circle) : ℂ :=
  coefficientB m hm s / (‖coefficientB m hm s‖ : ℂ)

theorem phase_norm (m : ℕ) (hm : 2 ≤ m) (s : Circle) : ‖phase m hm s‖ = 1 := by
  rw [phase, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (coefficientB_ne_zero m hm s))]

theorem phase_contMDiff (m : ℕ) (hm : 2 ≤ m) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (phase m hm) := by
  have hn : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun s => ‖coefficientB m hm s‖) := by
    intro s
    exact (contDiffAt_norm ℝ (coefficientB_ne_zero m hm s)).comp_contMDiffAt
      (coefficientB_contMDiff m hm s)
  have heq : phase m hm = (fun s : Circle => (‖coefficientB m hm s‖)⁻¹ • coefficientB m hm s) := by
    funext s
    rw [phase, div_eq_mul_inv, Complex.real_smul, Complex.ofReal_inv, mul_comm]
  rw [heq]
  exact (hn.inv₀ (fun s => norm_ne_zero_iff.mpr (coefficientB_ne_zero m hm s))).smul
    (coefficientB_contMDiff m hm)

/-- The gap is chosen from the entire actual compact source circle. -/
theorem exists_uniform_coefficient_gap (m : ℕ) (hm : 2 ≤ m) :
    ∃ η : ℝ, 0 < η ∧ ∀ s : Circle,
      η ≤ ‖coefficientB m hm s‖ - ‖coefficientA m hm s‖ := by
  have hc : Continuous (fun s => ‖coefficientB m hm s‖ - ‖coefficientA m hm s‖) :=
    (coefficientB_contMDiff m hm).continuous.norm.sub
      (coefficientA_contMDiff m hm).continuous.norm
  obtain ⟨η, hη, hgap⟩ := isCompact_univ.exists_forall_le' hc.continuousOn
    (fun s _ => coefficient_gap_pos m hm s)
  exact ⟨η, hη, fun s => hgap s (mem_univ s)⟩

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceNativeTubeTransition.LAST.txt" "SOURCE_TUBE_ACTUAL_COEFFICIENT_PHASE_GAP_NOT_PASS")
  Lean.logInfo "SOURCE_TUBE_ACTUAL_COEFFICIENT_PHASE_GAP_NOT_PASS"

/-- Actual C1 remainder, uniform over the complete source circle.
The tolerance is arbitrary; the derivative bound is proved from the actual map. -/
theorem exists_uniform_first_order_radius (m : ℕ) (hm : 2 ≤ m)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ tubeRadius (sourceRepresentative m) ∧
      ∀ (s : Circle) (z : E2), ‖z‖ ≤ r →
        (s,z) ∈ transitionRegion m hm ∧
        ‖normal m hm s z - normalDerivative m hm s z‖ ≤ ε * ‖z‖ := by
  let A : Source → E2 →L[ℝ] E2 := fun p => fderiv ℝ (normal m hm p.1) p.2
  let V : Set Source := {p | p ∈ transitionRegion m hm ∧
    ‖A p - normalDerivative m hm p.1‖ < ε}
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hA : ContinuousAt A p :=
      ((partialNormalDerivative_contMDiffOn m hm).continuousOn p hp.1).continuousAt
        ((transitionRegion_isOpen m hm).mem_nhds hp.1)
    have hD : ContinuousAt (fun p : Source => normalDerivative m hm p.1) p :=
      (normalDerivative_contMDiff m hm).continuous.continuousAt.comp continuousAt_fst
    have hnorm := (hA.sub hD).norm
    exact Filter.inter_mem ((transitionRegion_isOpen m hm).mem_nhds hp.1)
      (hnorm.eventually (isOpen_Iio.mem_nhds hp.2))
  have haxis : zeroSection ⊆ V := by
    rintro _ ⟨s, rfl⟩
    refine ⟨zeroSection_subset_transitionRegion m hm ⟨s, rfl⟩, ?_⟩
    change ‖fderiv ℝ (normal m hm s) 0 - normalDerivative m hm s‖ < ε
    simpa only [normalDerivative, mappedTransverseDerivative, normal, sub_self, norm_zero] using hε
  obtain ⟨δ, hδ, hsubset⟩ := zeroSection_isCompact.exists_thickening_subset_open hV haxis
  let r := min (δ / 2) (tubeRadius (sourceRepresentative m))
  have hr : 0 < r := lt_min (half_pos hδ) (tubeRadius_pos _)
  have hgood : ∀ p : Source, ‖p.2‖ ≤ r → p ∈ V := by
    intro p hp
    exact hsubset (mem_zeroSection_thickening p δ
      (lt_of_le_of_lt (hp.trans (min_le_left _ _)) (half_lt_self hδ)))
  refine ⟨r, hr, min_le_right _ _, ?_⟩
  intro s z hz
  refine ⟨(hgood (s,z) hz).1, ?_⟩
  let E : E2 → E2 := fun w => normal m hm s w - normalDerivative m hm s w
  let dE : E2 → E2 →L[ℝ] E2 := fun w => A (s,w) - normalDerivative m hm s
  have hder : ∀ w ∈ Metric.closedBall (0 : E2) r,
      HasFDerivWithinAt E (dE w) (Metric.closedBall (0 : E2) r) w := by
    intro w hw
    have hw' : ‖w‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have ht := mappedFiberCoordinates_contMDiffAt_of_mem (sourceRepresentative m)
      (targetRepresentative m) (actualAmbient m hm) s w (hgood (s,w) hw').1
    have hN : ContDiffAt ℝ ∞ (normal m hm s) w :=
      (contMDiffAt_snd.comp w ht).contDiffAt
    exact ((hN.differentiableAt (by simp)).hasFDerivAt.sub
      (normalDerivative m hm s).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ w ∈ Metric.closedBall (0 : E2) r, ‖dE w‖ ≤ ε := by
    intro w hw
    have hw' : ‖w‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    exact (hgood (s,w) hw').2.le
  have hmv := (convex_closedBall (0 : E2) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hder hbound (Metric.mem_closedBall_self hr.le)
      (show z ∈ Metric.closedBall (0 : E2) r by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  simpa [E, normal_zero] using hmv

private theorem phase_ne_zero (m : ℕ) (hm : 2 ≤ m) (s : Circle) : phase m hm s ≠ 0 := by
  intro h
  have := phase_norm m hm s
  simpa only [h, norm_zero, zero_ne_one] using this

private theorem coefficientB_div_phase (m : ℕ) (hm : 2 ≤ m) (s : Circle) :
    coefficientB m hm s / phase m hm s = (‖coefficientB m hm s‖ : ℂ) := by
  unfold phase
  field_simp [coefficientB_ne_zero m hm s,
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (coefficientB_ne_zero m hm s))] <;> ring

private theorem principal_half_plane_of_remainder (m : ℕ) (hm : 2 ≤ m)
    (η : ℝ) (s : Circle) (z : E2) (hz : z ≠ 0)
    (hgap : η ≤ ‖coefficientB m hm s‖ - ‖coefficientA m hm s‖)
    (herr : ‖normal m hm s z - normalDerivative m hm s z‖ ≤ (η / 2) * ‖z‖) :
    η / 2 ≤ (normalComplex (normal m hm s z) /
      (phase m hm s * star (normalComplex z))).re := by
  let ζ := normalComplex z
  let e := normalComplex (normal m hm s z - normalDerivative m hm s z)
  let d := phase m hm s * star ζ
  let x := coefficientA m hm s * ζ / d
  let y := e / d
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hζnorm : ‖ζ‖ = ‖z‖ := normalComplex_norm z
  have hζ : ζ ≠ 0 := by
    intro h
    have : ‖z‖ = 0 := by simpa only [h, norm_zero] using hζnorm.symm
    exact hz (norm_eq_zero.mp this)
  have hdnorm : ‖d‖ = ‖z‖ := by
    dsimp only [d]
    rw [norm_mul, phase_norm, norm_star, one_mul, hζnorm]
  have hd : d ≠ 0 := mul_ne_zero (phase_ne_zero m hm s) (star_ne_zero.mpr hζ)
  have hxnorm : ‖x‖ = ‖coefficientA m hm s‖ := by
    dsimp only [x]
    rw [norm_div, norm_mul, hζnorm, hdnorm,
      mul_div_cancel_right₀ _ (ne_of_gt hnz)]
  have hynorm : ‖y‖ ≤ η / 2 := by
    dsimp only [y]
    rw [norm_div, hdnorm]
    apply (div_le_iff₀ hnz).mpr
    simpa only [e, normalComplex_norm] using herr
  have heq : normalComplex (normal m hm s z) =
      coefficientA m hm s * ζ + coefficientB m hm s * star ζ + e := by
    dsimp only [e, ζ]
    rw [map_sub, normalDerivative_complex]
    ring
  have hb : coefficientB m hm s = (‖coefficientB m hm s‖ : ℂ) * phase m hm s :=
    (div_eq_iff (phase_ne_zero m hm s)).mp (coefficientB_div_phase m hm s)
  have hbterm : coefficientB m hm s * star ζ / d = (‖coefficientB m hm s‖ : ℂ) := by
    apply (div_eq_iff hd).mpr
    conv_lhs => rw [hb]
    dsimp only [d]
    ring
  have hratio : normalComplex (normal m hm s z) / d =
      (‖coefficientB m hm s‖ : ℂ) + x + y := by
    rw [heq, add_div, add_div, hbterm]
    dsimp only [x, y]
    ring
  have hxre : -‖coefficientA m hm s‖ ≤ x.re := by
    have h := Complex.abs_re_le_norm x
    rw [hxnorm] at h
    linarith [neg_abs_le x.re]
  have hyre : -(η / 2) ≤ y.re := by
    have h := (Complex.abs_re_le_norm y).trans hynorm
    linarith [neg_abs_le y.re]
  change η / 2 ≤ (normalComplex (normal m hm s z) / d).re
  rw [hratio, Complex.add_re, Complex.add_re, Complex.ofReal_re]
  linarith

/-- Actual finite R1 endpoint. Every coefficient, gap and radius is supplied
from the SAME movie/reflection and original native tube, without a Taylor input. -/
theorem actual_uniform_principal_half_plane (m : ℕ) (hm : 2 ≤ m) :
    ∃ r η : ℝ, 0 < r ∧ r ≤ tubeRadius (sourceRepresentative m) ∧ 0 < η ∧
      (∀ s : Circle, LinearCircle.det2 (normalDerivative m hm s) < 0 ∧
        η ≤ ‖coefficientB m hm s‖ - ‖coefficientA m hm s‖ ∧ ‖phase m hm s‖ = 1) ∧
      (∀ (s : Circle) (z : E2),
        normalComplex (normalDerivative m hm s z) =
          coefficientA m hm s * normalComplex z + coefficientB m hm s * star (normalComplex z)) ∧
      (∀ (s : Circle) (z : E2), ‖z‖ ≤ r →
        (s,z) ∈ transitionRegion m hm ∧
        ‖normal m hm s z - normalDerivative m hm s z‖ ≤ (η / 2) * ‖z‖) ∧
      (∀ (s : Circle) (z : E2), z ≠ 0 → ‖z‖ ≤ r →
        η / 2 ≤ (normalComplex (normal m hm s z) /
          (phase m hm s * star (normalComplex z))).re) := by
  obtain ⟨η, hη, hgap⟩ := exists_uniform_coefficient_gap m hm
  obtain ⟨r, hr, hR, herr⟩ := exists_uniform_first_order_radius m hm (η / 2) (half_pos hη)
  refine ⟨r, η, hr, hR, hη, ?_, normalDerivative_complex m hm, herr, ?_⟩
  · intro s
    exact ⟨normalDerivative_det_neg m hm s, hgap s, phase_norm m hm s⟩
  · intro s z hz hzr
    exact principal_half_plane_of_remainder m hm η s z hz (hgap s) (herr s z hzr).2

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceNativeTubeTransition.LAST.txt" "SOURCE_TUBE_ACTUAL_FULL_R1_BODY_EOF_NOT_KERNEL_PASS")
  Lean.logInfo "SOURCE_TUBE_ACTUAL_FULL_R1_BODY_EOF_NOT_KERNEL_PASS"

/- Compile-time Data ascriptions: actual values, not Prop expectations. -/
#check (@KnotHolonomy.ProofExecution20261021.SourceNativeTubeTransition.actualAmbient :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3)

#check (@KnotHolonomy.ProofExecution20261021.SourceNativeTubeTransition.transition :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    Source → Source)

#check (@KnotHolonomy.ProofExecution20261021.SourceNativeTubeTransition.transitionRegion :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    Set Source)

#check (@KnotHolonomy.ProofExecution20261021.SourceNativeTubeTransition.normal :
  ∀ (m : ℕ) (hm : 2 ≤ m) (s : Circle),
    E2 → E2)

#check (@KnotHolonomy.ProofExecution20261021.SourceNativeTubeTransition.normalDerivative :
  ∀ (m : ℕ) (hm : 2 ≤ m) (s : Circle),
    E2 →L[ℝ] E2)

#check (@KnotHolonomy.ProofExecution20261021.SourceNativeTubeTransition.normalDerivativeEquiv :
  ∀ (m : ℕ) (hm : 2 ≤ m) (s : Circle),
    E2 ≃L[ℝ] E2)

#check (@KnotHolonomy.ProofExecution20261021.SourceNativeTubeTransition.actualPushedFrame :
  ∀ (m : ℕ) (hm : 2 ≤ m) (s : Circle),
    Matrix (Fin 4) (Fin 4) ℝ)

#check (@KnotHolonomy.ProofExecution20261021.SourceNativeTubeTransition.normalComplex :
  E2 →L[ℝ] ℂ)

#check (@KnotHolonomy.ProofExecution20261021.SourceNativeTubeTransition.coefficientA :
  ∀ (m : ℕ) (hm : 2 ≤ m) (s : Circle),
    ℂ)

#check (@KnotHolonomy.ProofExecution20261021.SourceNativeTubeTransition.coefficientB :
  ∀ (m : ℕ) (hm : 2 ≤ m) (s : Circle),
    ℂ)

#check (@KnotHolonomy.ProofExecution20261021.SourceNativeTubeTransition.phase :
  ∀ (m : ℕ) (hm : 2 ≤ m) (s : Circle),
    ℂ)

run_cmd Lean.logInfo "SOURCE_TUBE_SOURCE_EOF_NOT_KERNEL_PASS"
end KnotHolonomy.ProofExecution20261021.SourceNativeTubeTransition

/- Keep the same proved dimension instance for appended whole-type checks. -/
attribute [local instance] KnotHolonomy.ProofExecution20261021.SourceNativeTubeTransition.sourceSphereDimension
