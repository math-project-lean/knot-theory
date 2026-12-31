import KnotHolonomy.ProofExecution20261113.OriginalIncomingUnknotComplementHasItsLiteralDiskAndPositiveCircle
import KnotHolonomy.ProofExecution20261113.OriginalGenericBoundaryReferenceExistsOnEveryKnot

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 16000
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 1240000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
open Set Topology Filter Manifold Bundle MeasureTheory
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotComplementPathConnected
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.ProofExecution20261113.OriginalGenericBoundaryReferenceExistsOnEveryKnot
open KnotHolonomy.ProofExecution20261113.OriginalIncomingUnknotComplementHasItsLiteralDiskAndPositiveCircle
open KnotHolonomy.ProofExecution20261113.S3ActualIncomingUnknotComplexCoordinate
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

namespace KnotHolonomy.ProofExecution20261113.OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod

local notation "U" => unknotRepresentative
/-- The literal positive clock through the unchanged incoming normal at the
actual radial coordinate a. No replacement or rotation of the frame. -/
def clockLift (a : ℝ) (t : ℝ) : CollarLogCoordinates := (2 * Real.pi * t, (a, 0))


/-- Exact positive-clock incoming tube period of the supplied physical matrix form.
The Cartan scalar is the imaginary part of its (0,0) entry, not an exponential. -/
def incomingPreferredRealPeriod (A : TangentMatrixForm (𝓡 3) (M := Complement U)) (a : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    let w := clockLift a t
    let x := collarOpenCover (innerRadius U) (innerRadius_pos U) w
    let v := mfderiv 𝓘(ℝ, CollarLogCoordinates) sourceModel
      (collarOpenCover (innerRadius U) (innerRadius_pos U)) w
      ((NormedSpace.fromTangentSpace w).symm (deriv (clockLift a) t))
    (manifoldPullback sourceModel (𝓡 3) A (collarTubeMap U) x v 0 0).im

/-- The precise radius represented by the positive incoming fixed-angle push-off. -/
def incomingPreferredRadius (a : ℝ) : ℝ :=
  Real.exp (collarRadialCoordinate (innerRadius U) a)

end KnotHolonomy.ProofExecution20261113.OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod

namespace KnotHolonomy.ProofExecution20261113.OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod

local notation "U" => unknotRepresentative
local notation "Hcartan" => KnotHolonomy.Analysis.SU2AngularConnection.H


-- Bounded diagnostics apply to the body only; the frozen TYPE02 header is literal.
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 320000

section Scalar
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
local instance (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K))

/-- The scalar in the original positive log-polar coordinates. -/
private def normalizedLogScalar (q : ℝ) (w u : CollarLogCoordinates) : ℝ :=
  -q * u.2.2 +
    zeroClosedScalarPullback K B (collarComplementCover K) (w.1, (0, 0)) (u.1, 0)

include p in
set_option maxHeartbeats 2200000 in
/-- The actual normalized physical form, not just its holonomy, evaluates to
that scalar times the true Cartan generator on the inner normalized collar. -/
private theorem normalized_original_form_reads_the_signed_scalar
    (hB : ∀ (x : Complement K) (v : TangentSpace (𝓡 3) x),
      KnotHolonomy.Dots.Development.SingularAnalysis.SU2Coordinates.rootProjection (B.val x v) = 0)
    (q : ℝ) (hperiod : collarCoverPrimitive K B q collarMeridianDeck = 0)
    (w u : CollarLogCoordinates) :
    let x := collarOpenCover (innerRadius K) (innerRadius_pos K) w
    let v := mfderiv 𝓘(ℝ, CollarLogCoordinates) sourceModel
      (collarOpenCover (innerRadius K) (innerRadius_pos K)) w
      ((NormedSpace.fromTangentSpace w).symm u)
    ‖x.val.2‖ < collarExtensionInnerRadius K →
    manifoldPullback sourceModel (𝓡 3) (globalCollarConnection K b B q)
      (collarTubeMap K) x v = normalizedLogScalar K B q w u • Hcartan := by
  intro x v hx
  rw [globalCollarConnection_reference_plus_longitude K b p B hB q hperiod x hx v,
    collarReferencePullback_eq]
  dsimp only [x, v]
  rw [collarNativeAngularForm_cover, collarLongitudinalForm_cover, normalizedLogScalar, add_smul]

end Scalar

local notation "E4" => EuclideanSpace ℝ (Fin 4)
open KnotHolonomy.Family.KnotNormalFrame
open Path.Homotopic.Quotient

private theorem unknotAngularTangent (s : Circle) :
    KnotHolonomy.Family.KnotNormalFrame.angularTangent U s = TauCeti.complexToEuclideanFour ((s : ℂ) * Complex.I) := by
  let L := TauCeti.complexToEuclideanFour.toContinuousLinearMap
  have h := L.hasFDerivAt.comp_hasDerivAt 0 (DiagramReparametrization.angularCurve_coe_hasDerivAt s)
  have hEq : (fun t : ℝ => ambientPosition U (s * Circle.exp t)) =
      L ∘ (fun t : ℝ => (DiagramReparametrization.angularCurve s t : ℂ)) := by
    funext t
    change ((TauCeti.unknot (s * Circle.exp t) : S3) : E4) =
      TauCeti.complexToEuclideanFour (s * Circle.exp t : Circle)
    rw [TauCeti.coe_unknot_apply, TauCeti.complexToEuclideanFour_apply]
  rw [KnotHolonomy.Family.KnotNormalFrame.angularTangent, hEq]
  exact h.deriv

private theorem rotated_coordinate_zero {a b x y : ℝ}
    (h₁ : a * x + b * y = 0) (h₂ : -b * x + a * y = 0)
    (hs : a ^ 2 + b ^ 2 = 1) :
    x = 0 ∧ y = 0 := by
  constructor
  · linear_combination a * h₁ - b * h₂ - x * hs
  · linear_combination b * h₁ + a * h₂ - y * hs

set_option maxHeartbeats 2000000 in
private theorem unknotFirstNormal (s : Circle) :
    firstNormal U s =
      (avoidingVector U 2) • EuclideanSpace.single 2 1 +
        (avoidingVector U 3) • EuclideanSpace.single 3 1 := by
  let n := firstNormal U s
  have hpos : ambientPosition U s =
      (s : ℂ).re • EuclideanSpace.single 0 1 + (s : ℂ).im • EuclideanSpace.single 1 1 :=
    TauCeti.coe_unknot_apply s
  have htan : KnotHolonomy.Family.KnotNormalFrame.angularTangent U s =
      (-(s : ℂ).im) • EuclideanSpace.single 0 1 + (s : ℂ).re • EuclideanSpace.single 1 1 := by
    rw [unknotAngularTangent, TauCeti.complexToEuclideanFour_apply]
    simp [Complex.mul_re, Complex.mul_im]
  have h₁ : (s : ℂ).re * n 0 + (s : ℂ).im * n 1 = 0 := by
    have he := firstNormal_inner_position U s
    rw [hpos, inner_add_left, inner_smul_left, inner_smul_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left] at he
    simpa using he
  have h₂ : -(s : ℂ).im * n 0 + (s : ℂ).re * n 1 = 0 := by
    have he := firstNormal_inner_tangent U s
    rw [htan, inner_add_left, inner_smul_left, inner_smul_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left] at he
    simpa using he
  have hs : (s : ℂ).re ^ 2 + (s : ℂ).im ^ 2 = 1 := by
    have he := Complex.normSq_eq_norm_sq (s : ℂ)
    simpa [Complex.normSq_apply, Circle.norm_coe, pow_two] using he
  obtain ⟨hn₀, hn₁⟩ := rotated_coordinate_zero h₁ h₂ hs
  apply PiLp.ext
  intro i
  fin_cases i
  · simpa [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply] using hn₀
  · simpa [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply] using hn₁
  · simp [firstNormal, normalProjection, hpos, htan,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
  · simp [firstNormal, normalProjection, hpos, htan,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]

private theorem unknotUnitNormal_const (s z : Circle) : unitNormal U s = unitNormal U z := by
  simp only [unitNormal, unknotFirstNormal s, unknotFirstNormal z]

private theorem clockLift_smooth (a : ℝ) : ContDiff ℝ ∞ (clockLift a) :=
  (contDiff_const.mul contDiff_id).prodMk contDiff_const

private theorem clockLift_closed (a : ℝ) :
    collarInnerPolar (innerRadius U) (clockLift a 1) =
      collarInnerPolar (innerRadius U) (clockLift a 0) := by
  have he := collarInnerPolar_longitude_period (innerRadius U) (clockLift a 0)
  simpa [clockLift] using he

private theorem coveredClock_closed (a : ℝ) :
    collarComplementCover U (clockLift a 1) = collarComplementCover U (clockLift a 0) := by
  apply Subtype.ext
  rw [collarComplementCover_coe, collarComplementCover_coe, clockLift_closed]

def projectedClock (a : ℝ) :
    Path (collarComplementCover U (clockLift a 0)) (collarComplementCover U (clockLift a 0)) where
  toFun t := collarComplementCover U (clockLift a (t : ℝ))
  continuous_toFun := (collarComplementCover_contMDiff U).continuous.comp
    ((clockLift_smooth a).continuous.comp continuous_subtype_val)
  source' := rfl
  target' := coveredClock_closed a

set_option maxHeartbeats 2200000 in
private theorem path_in_actual_disk_fiber_is_null
    {x : Complement U} (Γ : Path x x)
    (h : Complement U ≃ₜ ↥(Metric.ball (0 : ℂ) 1) × Circle)
    (hstay : ∀ t : unitInterval, (h (Γ t)).2 = (h x).2) :
    mk Γ = refl x := by
  let D := ↥(Metric.ball (0 : ℂ) 1)
  let _ : ContractibleSpace D := (convex_ball (0 : ℂ) (1 : ℝ)).contractibleSpace
    ⟨(h x).1.val, (h x).1.property⟩
  let E : ContinuousMap (Complement U) D := ⟨fun y => (h y).1, h.continuous.fst⟩
  let I : ContinuousMap D (Complement U) :=
    ⟨fun y => h.symm (y, (h x).2), h.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hei : I (E x) = x := h.symm_apply_apply x
  have hΓ : Γ = (((Γ.map E.continuous).map I.continuous).cast hei.symm hei.symm) := by
    apply Path.ext
    funext t
    change Γ t = h.symm ((h (Γ t)).1, (h x).2)
    rw [← hstay t]
    exact (h.symm_apply_apply (Γ t)).symm
  have hD : (Γ.map E.continuous).Homotopic (Path.refl (E x)) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hmap := (Path.Homotopic.map hD I).pathCast hei.symm hei.symm
  have hconst : (((Path.refl (E x)).map I.continuous).cast hei.symm hei.symm) =
      Path.refl x := by
    apply Path.ext
    funext t
    exact hei
  have hhom : (((Γ.map E.continuous).map I.continuous).cast hei.symm hei.symm).Homotopic
      (Path.refl x) := by
    rw [← hconst]
    exact hmap
  apply Path.Homotopic.Quotient.eq.mpr
  rw [hΓ]
  exact hhom

set_option maxHeartbeats 2200000 in
private theorem actualClock_null (a : ℝ) :
    mk (projectedClock a) = refl (collarComplementCover U (clockLift a 0)) := by
  let x := collarComplementCover U (clockLift a 0)
  let Γ := projectedClock a
  obtain ⟨h, hphase, _, _⟩ :=
    the_original_incoming_complement_is_the_open_disk_times_its_actual_meridian_phase
  obtain ⟨_, _, _, _, hTube, _⟩ :=
    the_original_round_incoming_unknot_has_the_positive_complex_normal_and_its_actual_tube_phase
  let ζ : E4 → ℂ := fun y => (y 2 : ℂ) + (y 3 : ℂ) * Complex.I
  let v := polarPoint (Real.exp (collarRadialCoordinate (innerRadius U) a), 0)
  have hζ (t : unitInterval) : ζ ((Γ t : S3) : E4) = ζ ((x : S3) : E4) := by
    change ζ ((collarComplementCover U (clockLift a t) : S3) : E4) =
      ζ ((collarComplementCover U (clockLift a 0) : S3) : E4)
    rw [collarComplementCover_coe, collarComplementCover_coe]
    change ζ ((tubeMap U (Circle.exp (2 * Real.pi * (t : ℝ)), v) : S3) : E4) =
      ζ ((tubeMap U (Circle.exp (2 * Real.pi * (0 : ℝ)), v) : S3) : E4)
    let s₁ : Circle := Circle.exp (2 * Real.pi * (t : ℝ))
    let s₀ : Circle := Circle.exp (2 * Real.pi * (0 : ℝ))
    have readPhase (s : Circle) :
        ζ ((tubeMap U (s, v) : S3) : E4) =
          scale v • (ζ (unitNormal U s) * normalComplexCLM v) :=
      (hTube s v).1
    change ζ ((tubeMap U (s₁, v) : S3) : E4) = ζ ((tubeMap U (s₀, v) : S3) : E4)
    calc
      _ = scale v • (ζ (unitNormal U s₁) * normalComplexCLM v) := readPhase s₁
      _ = scale v • (ζ (unitNormal U s₀) * normalComplexCLM v) := by
        rw [unknotUnitNormal_const s₁ s₀]
      _ = _ := (readPhase s₀).symm
  have hstay (t : unitInterval) : (h (Γ t)).2 = (h x).2 := by
    apply Subtype.ext
    rw [(hphase (Γ t)).2.2, (hphase x).2.2]
    exact congrArg (fun z : ℂ => z / (‖z‖ : ℂ)) (hζ t)
  exact path_in_actual_disk_fiber_is_null Γ h hstay

section ActualIncomingPeriod
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
local instance : LocallyPathConnectedSpace (Complement U) :=
  complement_locallyPathConnected U

private theorem clockLift_hasDerivAt (a t : ℝ) :
    HasDerivAt (clockLift a) ((2 * Real.pi, (0, 0)) : CollarLogCoordinates) t :=
  (hasDerivAt_const_mul (2 * Real.pi)).prodMk (hasDerivAt_const t ((a, 0) : ℝ × ℝ))

private def incomingCoverPath : Path (clockLift 0 0) (clockLift 0 1) where
  toFun t := clockLift 0 (t : ℝ)
  continuous_toFun := (clockLift_smooth 0).continuous.comp continuous_subtype_val
  source' := rfl
  target' := rfl

set_option maxHeartbeats 2400000 in
/-- The additive correction-cover increment is zero on the literal null loop.
No rewrite through group-cohomology reconstruction or holonomy is required. -/
private theorem original_clock_primitive_endpoint_eq
    (b : Complement U) (p : (x : Complement U) → Path.Homotopic.Quotient b x)
    (B : complementOriginalClosedOneForms U (zeroComplementForm U) (zeroComplementForm_su2 U))
    (hB : ∀ (x : Complement U) (v : TangentSpace (𝓡 3) x),
      KnotHolonomy.Dots.Development.SingularAnalysis.SU2Coordinates.rootProjection (B.val x v) = 0)
    (q : ℝ) :
    collarOriginalScalarPrimitive U B q (clockLift 0 1) =
      collarOriginalScalarPrimitive U B q (clockLift 0 0) := by
  let ρ₀ : FundamentalGroup (Complement U) b →* SU2 :=
    complementFlatHolonomy U (zeroComplementForm U) (zeroComplementForm_su2 U)
      (zeroComplementForm_contMDiff U) (zeroComplementForm_flat U) b
  have hρ : ρ₀ = 1 := complementFlatHolonomy_zero U b
  have hinc := trivialPrimitiveCoverPullback_loop_increment
    (complementSimplyConnectedOpenCover U) p ρ₀
    (zeroClosedPrimitive U b p B) (zeroClosedPrimitive_shift U b p B)
    (collarComplementCover U) (collarOriginalLiePrimitive U B q) hρ
    (collarAdditiveLift_continuous U b p B hB q) incomingCoverPath (projectedClock 0)
    (fun _ => rfl)
  change discreteMonodromyValue (zeroClosedPrimitiveCover U b p B)
      (mk (projectedClock 0)) (0 : su2) =
    collarOriginalLiePrimitive U B q (clockLift 0 1) -
      collarOriginalLiePrimitive U B q (clockLift 0 0) at hinc
  rw [actualClock_null 0, discreteMonodromyValue_refl] at hinc
  have hscalar := congrArg KnotHolonomy.Dots.Development.SingularAnalysis.SU2Coordinates.diagonalProjection hinc
  simp only [map_zero, map_sub, collarOriginalLiePrimitive,
    diagonalProjection_diagonalInjection] at hscalar
  exact sub_eq_zero.mp hscalar.symm

private theorem fixed_angle_density_is_original_section_density
    (B : complementOriginalClosedOneForms U (zeroComplementForm U) (zeroComplementForm_su2 U))
    (q a t : ℝ) :
    normalizedLogScalar U B q (clockLift a t) (deriv (clockLift a) t) =
      zeroClosedScalarPullback U B (collarComplementCover U) (clockLift 0 t)
        ((2 * Real.pi, (0, 0)) : CollarLogCoordinates) := by
  rw [(clockLift_hasDerivAt a t).deriv]
  unfold normalizedLogScalar
  change (-q) * (0 : ℝ) +
      zeroClosedScalarPullback U B (collarComplementCover U) (clockLift 0 t)
        ((2 * Real.pi, (0, 0)) : CollarLogCoordinates) = _
  rw [mul_zero, zero_add]

set_option maxHeartbeats 2200000 in
/-- Since the actual preferred clock keeps normal angle fixed, its normalized
scalar is precisely the raw primitive derivative on the normalizing section. -/
private theorem actual_fixed_angle_normalized_scalar_integral_zero
    (b : Complement U) (p : (x : Complement U) → Path.Homotopic.Quotient b x)
    (B : complementOriginalClosedOneForms U (zeroComplementForm U) (zeroComplementForm_su2 U))
    (hB : ∀ (x : Complement U) (v : TangentSpace (𝓡 3) x),
      KnotHolonomy.Dots.Development.SingularAnalysis.SU2Coordinates.rootProjection (B.val x v) = 0)
    (q a : ℝ) :
    (∫ t in (0 : ℝ)..1, normalizedLogScalar U B q (clockLift a t)
      (deriv (clockLift a) t)) = 0 := by
  let f : ℝ → ℝ := fun t => collarOriginalScalarPrimitive U B q (clockLift 0 t)
  let density : ℝ → ℝ :=
    fun t => normalizedLogScalar U B q (clockLift a t) (deriv (clockLift a) t)
  have hf (t : ℝ) : HasDerivAt f (density t) t := by
    have hF := collarOriginalScalarPrimitive_hasFDerivAt U b p B q (clockLift 0 t)
    exact (hF.comp_hasDerivAt t (clockLift_hasDerivAt 0 t)).congr_deriv
      (fixed_angle_density_is_original_section_density B q a t).symm
  have hcont : Continuous density := by
    have hd : deriv f = density := funext (fun t => (hf t).deriv)
    rw [← hd]
    have hsmooth : ContDiff ℝ ∞ f :=
      (collarOriginalScalarPrimitive_contDiff U b p B q).comp (clockLift_smooth 0)
    exact hsmooth.continuous_deriv (by simp)
  change (∫ t in (0 : ℝ)..1, density t) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
    (hcont.intervalIntegrable 0 1)]
  exact sub_eq_zero.mpr (original_clock_primitive_endpoint_eq b p B hB q)

end ActualIncomingPeriod

/-- The unchanged native incoming tube used for the positive clock. The
stopped preferred-end definition reduces to this same tube in its false branch. -/
theorem actual_incoming_clock_reads_the_unchanged_standard_tube (a t : ℝ) :
    (collarComplementCover U (clockLift a t) : S3) =
      tubeMap U (Circle.exp (2 * Real.pi * t), polarPoint (incomingPreferredRadius a, 0)) :=
  collarComplementCover_coe U (clockLift a t)

/-- Every sufficiently small positive physical radius has this logarithmic parameter. -/
theorem actual_incoming_preferred_radius_covers_every_small_positive_radius (r : ℝ)
    (hr : 0 < r) (hsmall : r < collarExtensionInnerRadius U) :
    ∃ a : ℝ, incomingPreferredRadius a = r := by
  have hi : r < innerRadius U := hsmall.trans (collarExtensionInnerRadius_lt_inner U)
  have hh := Real.strictMonoOn_log (show r ∈ Set.Ioi (0 : ℝ) from hr)
    (show innerRadius U ∈ Set.Ioi (0 : ℝ) from innerRadius_pos U) hi
  refine ⟨collarRadialInverse (innerRadius U) (Real.log r), ?_⟩
  rw [incomingPreferredRadius, collarRadialCoordinate_inverse hh, Real.exp_log hr]

private def clockMatrixScalar (F : TangentMatrixForm (𝓡 3) (M := Complement U)) (a t : ℝ) : ℝ :=
  let w := clockLift a t
  let x := collarOpenCover (innerRadius U) (innerRadius_pos U) w
  let v := mfderiv 𝓘(ℝ, CollarLogCoordinates) sourceModel
    (collarOpenCover (innerRadius U) (innerRadius_pos U)) w
    ((NormedSpace.fromTangentSpace w).symm (deriv (clockLift a) t))
  (manifoldPullback sourceModel (𝓡 3) F (collarTubeMap U) x v 0 0).im

private theorem cartan_im_read (s : ℝ) : ((s • Hcartan) 0 0).im = s := by
  change (s • Complex.I).im = s
  simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero]

set_option maxHeartbeats 2200000 in
private theorem clock_matrix_reads_normalized_scalar
    (b : Complement U) (p : (x : Complement U) → Path.Homotopic.Quotient b x)
    (B : complementOriginalClosedOneForms U (zeroComplementForm U) (zeroComplementForm_su2 U))
    (hB : ∀ (x : Complement U) (v : TangentSpace (𝓡 3) x),
      KnotHolonomy.Dots.Development.SingularAnalysis.SU2Coordinates.rootProjection (B.val x v) = 0)
    (q : ℝ) (hp : collarCoverPrimitive U B q collarMeridianDeck = 0)
    (a : ℝ) (ha : incomingPreferredRadius a < collarExtensionInnerRadius U) (t : ℝ) :
    clockMatrixScalar (globalCollarConnection U b B q) a t =
      normalizedLogScalar U B q (clockLift a t) (deriv (clockLift a) t) := by
  have hsmall : ‖(collarOpenCover (innerRadius U) (innerRadius_pos U) (clockLift a t)).val.2‖ <
      collarExtensionInnerRadius U := by
    change ‖(collarLogPolar (collarRadialReparam (innerRadius U) (clockLift a t))).2‖ < _
    rw [collarLogPolar_normal_norm]
    exact ha
  have h := normalized_original_form_reads_the_signed_scalar U b p B hB q hp
    (clockLift a t) (deriv (clockLift a) t) hsmall
  have he := congrArg (fun X : Matrix2 => (X 0 0).im) h
  exact he.trans (cartan_im_read _)

set_option maxHeartbeats 2200000 in
private theorem actual_normalized_clock_real_period_zero
    (b : Complement U) (p : (x : Complement U) → Path.Homotopic.Quotient b x)
    (B : complementOriginalClosedOneForms U (zeroComplementForm U) (zeroComplementForm_su2 U))
    (hB : ∀ (x : Complement U) (v : TangentSpace (𝓡 3) x),
      KnotHolonomy.Dots.Development.SingularAnalysis.SU2Coordinates.rootProjection (B.val x v) = 0)
    (q : ℝ) (hp : collarCoverPrimitive U B q collarMeridianDeck = 0)
    (a : ℝ) (ha : incomingPreferredRadius a < collarExtensionInnerRadius U) :
    incomingPreferredRealPeriod (globalCollarConnection U b B q) a = 0 := by
  change (∫ t in (0 : ℝ)..1, clockMatrixScalar (globalCollarConnection U b B q) a t) = 0
  calc
    _ = ∫ t in (0 : ℝ)..1,
      normalizedLogScalar U B q (clockLift a t) (deriv (clockLift a) t) :=
        intervalIntegral.integral_congr (fun t _ =>
          clock_matrix_reads_normalized_scalar b p B hB q hp a ha t)
    _ = 0 := actual_fixed_angle_normalized_scalar_integral_zero b p B hB q a

set_option maxHeartbeats 2700000 in
/-- The same raw form, integer character and normalized flat witness supply the
original incoming cover normal forms and exact real preferred longitude period. -/
theorem the_original_incoming_reference_has_its_own_exact_real_preferred_longitude_period :
  ∀ (q : ℝ), ∃ A : FlatConnection unknotRepresentative,
    (∀ (x : Complement unknotRepresentative) (v : TangentSpace (𝓡 3) x),
      ∃ c : ℝ, A.val.val x v = c • BoundaryModel.generator) ∧
    (∀ ν ell : ℕ, (ν : ℝ) * q = (ell : ℝ) →
      BoundaryModel.NormalForm unknotRepresentative ν ell A.val) ∧
    (∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (r : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
      0 < r ∧ r ≤ innerRadius unknotRepresentative ∧
      NativeCollarNormalForm unknotRepresentative A.val.val q β r) ∧
    ∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
      incomingPreferredRealPeriod A.val.val a = 0 := by
  intro q
  let b := collarComplementCover U 0
  obtain ⟨φ, hφ, _⟩ :=
    (every_representative_has_the_original_generic_flat_diagonal_reference_and_one_character_for_all_frequencies U).1
  let _ : PathConnectedSpace (Complement U) := complement_pathConnected U
  let p : (x : Complement U) → Path.Homotopic.Quotient b x :=
    fun x => Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b x)
  obtain ⟨B, _hc, hB, hp⟩ := exists_diagonal_zeroForm_with_zero_collar_period U b p q φ (hφ p)
  let F := globalCollarConnection U b B q
  let A : FlatConnection U :=
    ⟨⟨F, globalCollarConnection_su2 U b p B q hp,
      globalCollarConnection_contMDiff U b p B q hp⟩,
      globalCollarConnection_flat U b p B hB q hp⟩
  let β := collarLongitudinalForm U B.val
  let ρ := collarExtensionInnerRadius U
  let r := KnotHolonomy.Handoff20261011.nativeCollarCommonRadius U ρ
  have hr : 0 < r :=
    KnotHolonomy.Handoff20261011.nativeCollarCommonRadius_pos U ρ (collarExtensionInnerRadius_pos U)
  have hi : r ≤ innerRadius U :=
    KnotHolonomy.Handoff20261011.nativeCollarCommonRadius_le_inner U ρ
  have hs : r ≤ ρ := KnotHolonomy.Handoff20261011.nativeCollarCommonRadius_le_source U ρ
  have hβ := collarLongitudinalForm_contMDiff U B.val
  have hN : NativeCollarNormalForm U A.val.val q β r :=
    KnotHolonomy.Handoff20261011.nativeCollarNormalForm_of_sourcePullback
      U F q β ρ r hi hs (globalCollarConnection_reference_plus_longitude U b p B hB q hp)
  refine ⟨A, ?_, ?_, ⟨β, r, hβ, hr, hi, hN⟩, ?_⟩
  · intro x v
    exact ⟨_, globalCollarConnection_diagonal U b p B hB q hp x v⟩
  · intro ν ell hcompat
    exact normalForm_of_nativeCollar U ν ell A.val q hcompat β hβ r hr hi hN
  · intro a ha
    exact actual_normalized_clock_real_period_zero b p B hB q hp a ha

end KnotHolonomy.ProofExecution20261113.OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
