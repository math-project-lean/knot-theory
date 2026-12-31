import KnotHolonomy.ProofExecution20261021.SourceExistingFamilyTransport
import KnotHolonomy.Dots.Development.GaugeGeometry.GlobalCurvatureCovariance
import KnotHolonomy.Dots.Development.GaugeGeometry.NativePathTransport

/-!
Actual native curvature and parallel-frame pullback naturality.
UNREGISTERED, UNCHECKED draft: no native Lean run has been performed.
The original complement tensor, tangent forms, real curve tangent and SU2 group
are reused; no replacement curvature or flatness certificate is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open ManifoldConnections ReferenceConnection GaugeGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261021.SourceExistingFamilyTransport

namespace KnotHolonomy.ProofExecution20261021.SourceNativePullbackNaturality

attribute [local instance] BoundaryTransport.boundaryMatrixAddCommGroup
  BoundaryTransport.boundaryMatrixModule BoundaryTransport.boundaryMatrixTopology

run_cmd do
  liftM <| IO.FS.createDirAll "temp"
  liftM <| IO.FS.writeFile "temp/SourceNativePullbackNaturality.LAST.txt" "SOURCE_BOUNDARY_START_NATIVE_PULLBACK_NATURALITY\n"
  Lean.logInfo "SOURCE_BOUNDARY_START_NATIVE_PULLBACK_NATURALITY"

/-- The same actual pulled form and actual constant frame as the frozen constructor. -/
def framedPullback {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (g : SU2)
    (A : ChernSimonsFunctional.SmoothForm L) : ChernSimonsFunctional.SmoothForm K :=
  constantFrameSmoothForm g (pullbackSmoothForm e A)

@[simp] theorem framedPullback_apply {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (g : SU2)
    (A : ChernSimonsFunctional.SmoothForm L) (p : Complement K)
    (u : TangentSpace (𝓡 3) p) :
    (framedPullback e g A).form p u =
      (g : Matrix2) * A.form (e p) (mfderiv (𝓡 3) (𝓡 3) e p u) * (g⁻¹ : SU2) := by
  simp only [framedPullback, constantFrameSmoothForm_form_apply,
    pullbackSmoothForm_form_apply]

/-- Coordinate expression of the actual complement map, using two actual charts. -/
def coordinateMap {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (a : Complement K) (b : Complement L) :
    ComplementCoordinates → ComplementCoordinates :=
  (extChartAt (𝓡 3) b) ∘ e ∘ (extChartAt (𝓡 3) a).symm

/-- All C-infinity premises come from the actual diffeomorphism and atlas. -/
theorem coordinateMap_contDiffAt {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (a : Complement K) (b : Complement L)
    {x : ComplementCoordinates} (hx : x ∈ (extChartAt (𝓡 3) a).target)
    (hb : e ((extChartAt (𝓡 3) a).symm x) ∈ (extChartAt (𝓡 3) b).source) :
    ContDiffAt ℝ ∞ (coordinateMap e a b) x := by
  have hi := complementChartInverse_contMDiffAt K a hx
  have he := e.contMDiff.contMDiffAt.comp x hi
  have hc := contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞)
    (by simpa only [extChartAt_source] using hb)
  exact (hc.comp x he).contDiffAt

/-- A coordinate realization of an actual manifold pullback is the actual
coordinate realization along the composite. No coefficient-regularity premise. -/
theorem coordinatePullback_manifoldPullback {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L)
    (A : TangentMatrixForm (𝓡 3) (M := Complement L))
    (f : ComplementCoordinates → Complement K) (x : ComplementCoordinates)
    (hf : MDifferentiableAt 𝓘(ℝ, ComplementCoordinates) (𝓡 3) f x) :
    coordinatePullback (𝓡 3) (manifoldPullback (𝓡 3) (𝓡 3) A e) f x =
      coordinatePullback (𝓡 3) A (e ∘ f) x := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [coordinatePullback_apply, manifoldPullback_apply, Function.comp_apply]
  rw [mfderiv_comp x (e.contMDiff.mdifferentiable (by simp) (f x)) hf]
  rfl

/-- Pointwise chart law on the genuine domain. The inverse-chart identity
is used as a germ, not as a globally false identity outside the chart. -/
theorem complementChartForm_pullback {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L)
    (A : ChernSimonsFunctional.SmoothForm L) (a : Complement K) (b : Complement L)
    {x : ComplementCoordinates} (hx : x ∈ (extChartAt (𝓡 3) a).target)
    (hb : e ((extChartAt (𝓡 3) a).symm x) ∈ (extChartAt (𝓡 3) b).source) :
    complementChartForm K (pullbackSmoothForm e A).form a x =
      pullbackForm (coordinateMap e a b) (complementChartForm L A.form b) x := by
  have hi := complementChartInverse_contMDiffAt K a hx
  have he := e.contMDiff.contMDiffAt.comp x hi
  have hn : ∀ᶠ y in 𝓝 x,
      e ((extChartAt (𝓡 3) a).symm y) ∈ (extChartAt (𝓡 3) b).source :=
    he.continuousAt.eventually ((isOpen_extChartAt_source b).mem_nhds hb)
  have hEq : (extChartAt (𝓡 3) b).symm ∘ coordinateMap e a b =ᶠ[𝓝 x]
      e ∘ (extChartAt (𝓡 3) a).symm := by
    filter_upwards [hn] with y hy
    exact (extChartAt (𝓡 3) b).left_inv hy
  have ht : coordinateMap e a b x ∈ (extChartAt (𝓡 3) b).target :=
    (extChartAt (𝓡 3) b).map_source hb
  calc
    _ = coordinatePullback (𝓡 3) A.form (e ∘ (extChartAt (𝓡 3) a).symm) x :=
      coordinatePullback_manifoldPullback e A.form _ x (hi.mdifferentiableAt (by simp))
    _ = coordinatePullback (𝓡 3) A.form
        ((extChartAt (𝓡 3) b).symm ∘ coordinateMap e a b) x :=
      (coordinatePullback_congr_of_eventuallyEq (𝓡 3) A.form hEq).symm
    _ = _ := coordinatePullback_comp (𝓡 3) A.form _ _ x
      ((complementChartInverse_contMDiffAt L b ht).mdifferentiableAt (by simp))
      ((coordinateMap_contDiffAt e a b hx hb).differentiableAt (by simp))

/-- The preceding law holds on a whole neighborhood, allowing fderiv congruence. -/
theorem complementChartForm_pullback_eventuallyEq {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L)
    (A : ChernSimonsFunctional.SmoothForm L) (a : Complement K) (b : Complement L)
    {x : ComplementCoordinates} (hx : x ∈ (extChartAt (𝓡 3) a).target)
    (hb : e ((extChartAt (𝓡 3) a).symm x) ∈ (extChartAt (𝓡 3) b).source) :
    complementChartForm K (pullbackSmoothForm e A).form a =ᶠ[𝓝 x]
      pullbackForm (coordinateMap e a b) (complementChartForm L A.form b) := by
  have he := e.contMDiff.contMDiffAt.comp x (complementChartInverse_contMDiffAt K a hx)
  filter_upwards [(isOpen_extChartAt_target a).mem_nhds hx,
    he.continuousAt.eventually ((isOpen_extChartAt_source b).mem_nhds hb)] with y hy hyb
  exact complementChartForm_pullback e A a b hy hyb

run_cmd do
  liftM <| IO.FS.createDirAll "temp"
  liftM <| IO.FS.writeFile "temp/SourceNativePullbackNaturality.LAST.txt" "SOURCE_BOUNDARY_BEFORE_CHART_VELOCITY\n"
  Lean.logInfo "SOURCE_BOUNDARY_BEFORE_CHART_VELOCITY"

/-- Genuine coordinate velocity naturality at the centered source and target charts. -/
theorem coordinateMap_chartVelocity {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L)
    (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    fderiv ℝ (coordinateMap e p (e p)) (extChartAt (𝓡 3) p p)
        (chartVelocity K p p u) =
      chartVelocity L (e p) (e p) (mfderiv (𝓡 3) (𝓡 3) e p u) := by
  let x := extChartAt (𝓡 3) p p
  have hx : x ∈ (extChartAt (𝓡 3) p).target := mem_extChartAt_target p
  have hb : e ((extChartAt (𝓡 3) p).symm x) ∈ (extChartAt (𝓡 3) (e p)).source := by
    simpa only [x, extChartAt_to_inv] using mem_extChartAt_source (e p)
  have hφ := (coordinateMap_contDiffAt e p (e p) hx hb).differentiableAt (by simp)
  have hK := (contMDiffAt_extChartAt (I := 𝓡 3) (n := ∞) (x := p)).mdifferentiableAt (by simp)
  have hL := (contMDiffAt_extChartAt (I := 𝓡 3) (n := ∞) (x := e p)).mdifferentiableAt (by simp)
  have he := e.contMDiff.mdifferentiable (by simp) p
  have hEq : coordinateMap e p (e p) ∘ (extChartAt (𝓡 3) p) =ᶠ[𝓝 p]
      (extChartAt (𝓡 3) (e p)) ∘ e := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) p] with y hy
    change extChartAt (𝓡 3) (e p)
      (e ((extChartAt (𝓡 3) p).symm (extChartAt (𝓡 3) p y))) =
        extChartAt (𝓡 3) (e p) (e y)
    rw [(extChartAt (𝓡 3) p).left_inv hy]
  have hd : mvfderiv (𝓡 3) (coordinateMap e p (e p) ∘ (extChartAt (𝓡 3) p)) p =
      mvfderiv (𝓡 3) ((extChartAt (𝓡 3) (e p)) ∘ e) p := by
    unfold mvfderiv
    rw [hEq.mfderiv_eq]
    ext v
    rfl
  rw [mvfderiv_comp p hφ.mdifferentiableAt hK, mvfderiv_comp p hL he] at hd
  have h := congrArg (fun T => T u) hd
  rw [mvfderiv_eq_fderiv] at h
  change fderiv ℝ (coordinateMap e p (e p)) x (chartVelocity K p p u) =
    chartVelocity L (e p) (e p) (mfderiv (𝓡 3) (𝓡 3) e p u) at h
  exact h

run_cmd do
  liftM <| IO.FS.createDirAll "temp"
  liftM <| IO.FS.writeFile "temp/SourceNativePullbackNaturality.LAST.txt" "SOURCE_BOUNDARY_NATIVE_PULLBACK_CHART_GERMS_DECLARED\n"
  Lean.logInfo "SOURCE_BOUNDARY_NATIVE_PULLBACK_CHART_GERMS_DECLARED"

/-- Naturality of the original actual complementCurvature, with all C2 and
coefficient regularity premises supplied by e and A themselves. -/
theorem complementCurvature_pullbackSmoothForm {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L)
    (A : ChernSimonsFunctional.SmoothForm L) (p : Complement K)
    (u v : TangentSpace (𝓡 3) p) :
    complementCurvature K (pullbackSmoothForm e A).form p u v =
      complementCurvature L A.form (e p)
        (mfderiv (𝓡 3) (𝓡 3) e p u) (mfderiv (𝓡 3) (𝓡 3) e p v) := by
  let x := extChartAt (𝓡 3) p p
  have hx : x ∈ (extChartAt (𝓡 3) p).target := mem_extChartAt_target p
  have hb : e ((extChartAt (𝓡 3) p).symm x) ∈ (extChartAt (𝓡 3) (e p)).source := by
    simpa only [x, extChartAt_to_inv] using mem_extChartAt_source (e p)
  have hval : coordinateMap e p (e p) x = extChartAt (𝓡 3) (e p) (e p) := by
    simp only [coordinateMap, Function.comp_apply, x, extChartAt_to_inv]
  rw [complementCurvature_apply]
  rw [matrixFormCurvature_congr_of_eventuallyEq
    (complementChartForm_pullback_eventuallyEq e A p (e p) hx hb)]
  rw [matrixFormCurvature_pullback]
  · rw [coordinateMap_chartVelocity, coordinateMap_chartVelocity, hval]
    rfl
  · rw [hval]
    exact (complementChartForm_contDiffAt L A.form A.smooth (e p)
      (mem_extChartAt_target (e p))).differentiableAt (by simp)
  · exact (coordinateMap_contDiffAt e p (e p) hx hb).of_le (by norm_num)

/-- Actual constant-frame curvature law; smoothness and su2 range are bundled in A. -/
theorem complementCurvature_constantFrame {K : Representative}
    (g : SU2) (A : ChernSimonsFunctional.SmoothForm K) (p : Complement K)
    (u v : TangentSpace (𝓡 3) p) :
    complementCurvature K (constantFrameSmoothForm g A).form p u v =
      (g : Matrix2) * complementCurvature K A.form p u v * (g⁻¹ : SU2) := by
  exact complementCurvature_manifoldGaugeTransform K A.form A.mem_su2 A.smooth
    (fun _ => g) contMDiff_const p u v

/-- Combined actual diffeomorphism plus actual constant-SU2-frame naturality. -/
theorem complementCurvature_framedPullback {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (g : SU2)
    (A : ChernSimonsFunctional.SmoothForm L) (p : Complement K)
    (u v : TangentSpace (𝓡 3) p) :
    complementCurvature K (framedPullback e g A).form p u v =
      (g : Matrix2) * complementCurvature L A.form (e p)
        (mfderiv (𝓡 3) (𝓡 3) e p u) (mfderiv (𝓡 3) (𝓡 3) e p v) * (g⁻¹ : SU2) := by
  rw [framedPullback, complementCurvature_constantFrame,
    complementCurvature_pullbackSmoothForm]

/-- Genuine target flatness supplies genuine source flatness. No replacement
certificate, affine-family flatness, metric or domain assumption occurs. -/
theorem framedPullback_flat {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (g : SU2)
    (A : ChernSimonsFunctional.SmoothForm L)
    (hflat : ∀ q, complementCurvature L A.form q = 0)
    (p : Complement K) : complementCurvature K (framedPullback e g A).form p = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [complementCurvature_framedPullback, hflat]
  simp

run_cmd do
  liftM <| IO.FS.createDirAll "temp"
  liftM <| IO.FS.writeFile "temp/SourceNativePullbackNaturality.LAST.txt" "SOURCE_BOUNDARY_NATIVE_PULLBACK_CURVATURE_AND_FLAT_DECLARED\n"
  Lean.logInfo "SOURCE_BOUNDARY_NATIVE_PULLBACK_CURVATURE_AND_FLAT_DECLARED"

/-- The real-curve tangent uses the existing canonical source unit tangent. -/
theorem realCurveTangent_comp {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (γ : ℝ → Complement K) (t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t) :
    realCurveTangent (𝓡 3) (e ∘ γ) t =
      mfderiv (𝓡 3) (𝓡 3) e (γ t) (realCurveTangent (𝓡 3) γ t) := by
  unfold realCurveTangent
  rw [mfderiv_comp t (e.contMDiff.mdifferentiable (by simp) (γ t)) hγ]
  rfl

/-- Actual curve coefficient identity, retaining both the actual path and g. -/
theorem framedPullback_curve_coefficient {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (g : SU2)
    (A : ChernSimonsFunctional.SmoothForm L) (γ : ℝ → Complement K) (t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t) :
    (framedPullback e g A).form (γ t) (realCurveTangent (𝓡 3) γ t) =
      (g : Matrix2) * A.form ((e ∘ γ) t) (realCurveTangent (𝓡 3) (e ∘ γ) t) * (g⁻¹ : SU2) := by
  rw [framedPullback_apply, realCurveTangent_comp e γ t hγ]
  rfl

/-- Fundamental SU2 transport is conjugated in SU2, retaining its central data. -/
def conjugateFrame (g : SU2) (U : ℝ → SU2) : ℝ → SU2 := fun t => g * U t * g⁻¹

@[simp] theorem conjugateFrame_apply (g : SU2) (U : ℝ → SU2) (t : ℝ) :
    conjugateFrame g U t = g * U t * g⁻¹ := rfl

@[simp] theorem conjugateFrame_initial (g : SU2) (U : ℝ → SU2) (t₀ : ℝ)
    (hU : U t₀ = 1) : conjugateFrame g U t₀ = 1 := by
  simp only [conjugateFrame, hU, mul_one, mul_inv_cancel]

run_cmd do
  liftM <| IO.FS.createDirAll "temp"
  liftM <| IO.FS.writeFile "temp/SourceNativePullbackNaturality.LAST.txt" "SOURCE_BOUNDARY_BEFORE_CONJUGATE_DERIVATIVE\n"
  Lean.logInfo "SOURCE_BOUNDARY_BEFORE_CONJUGATE_DERIVATIVE"

/-- Actual ODE naturality: no uniqueness or regularity of totalized solutions
is assumed. The derivative is transported by differentiating constant products. -/
theorem conjugateFrame_hasDerivAt (g : SU2) (U : ℝ → SU2) (B : Matrix2) (t : ℝ)
    (hU : HasDerivAt (fun s => (U s : Matrix2)) (-(B * (U t : Matrix2))) t) :
    HasDerivAt (fun s => (conjugateFrame g U s : Matrix2))
      (-(((g : Matrix2) * B * (g⁻¹ : SU2)) * (conjugateFrame g U t : Matrix2))) t := by
  have h := BoundaryTransport.matrix_hasDerivAt_mul
    (BoundaryTransport.matrix_hasDerivAt_mul (hasDerivAt_const t (g : Matrix2)) hU)
    (hasDerivAt_const t ((g⁻¹ : SU2) : Matrix2))
  have hinv : ((g⁻¹ : SU2) : Matrix2) * (g : Matrix2) = 1 := by
    change ((g⁻¹ * g : SU2) : Matrix2) = 1
    simp
  simp only [conjugateFrame, Submonoid.coe_mul]
  apply h.congr_deriv
  simp only [zero_mul, mul_zero, zero_add, add_zero, mul_neg, neg_mul]
  congr 1
  calc
    _ = (g : Matrix2) * B * (1 : Matrix2) * (U t : Matrix2) * (g⁻¹ : SU2) := by
      simp only [mul_one, mul_assoc]
    _ = _ := by rw [← hinv]; simp only [mul_assoc]

/-- Fundamental native parallel equation for an actual C1 source curve.
This conclusion does not identify a whole pulled representation with rho_model. -/
theorem framedPullback_parallel {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (g : SU2)
    (A : ChernSimonsFunctional.SmoothForm L) (γ : ℝ → Complement K)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ) (U : ℝ → SU2)
    (hU : ∀ t, HasDerivAt (fun s => (U s : Matrix2))
      (-(A.form ((e ∘ γ) t) (realCurveTangent (𝓡 3) (e ∘ γ) t) * (U t : Matrix2))) t)
    (t : ℝ) :
    HasDerivAt (fun s => (conjugateFrame g U s : Matrix2))
      (-((framedPullback e g A).form (γ t) (realCurveTangent (𝓡 3) γ t) *
        (conjugateFrame g U t : Matrix2))) t := by
  rw [framedPullback_curve_coefficient e g A γ t (hγ.mdifferentiable (by simp) t)]
  exact conjugateFrame_hasDerivAt g U _ t (hU t)

/-- The same actual frame gives a native adjoint-parallel section. This uses
an actual SU2 frame, so no central ambiguity is hidden in adjoint transport. -/
theorem framedPullback_adjoint_parallel {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (g : SU2)
    (A : ChernSimonsFunctional.SmoothForm L) (γ : ℝ → Complement K)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ) (U : ℝ → SU2)
    (hU : ∀ t, HasDerivAt (fun s => (U s : Matrix2))
      (-(A.form ((e ∘ γ) t) (realCurveTangent (𝓡 3) (e ∘ γ) t) * (U t : Matrix2))) t)
    (X : su2) (t : ℝ) :
    curveNativeAdjointConnection (𝓡 3) (framedPullback e g A).form
      (framedPullback e g A).mem_su2 γ (fun s =>
        RepresentationDeformation.adjointLinear (conjugateFrame g U s) X) t
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = 0 := by
  exact curveNativeAdjointConnection_parallel (𝓡 3) (framedPullback e g A).form
    (framedPullback e g A).mem_su2 γ (conjugateFrame g U) X t
    (framedPullback_parallel e g A γ hγ U hU t)

run_cmd do
  liftM <| IO.FS.createDirAll "temp"
  liftM <| IO.FS.writeFile "temp/SourceNativePullbackNaturality.LAST.txt" "SOURCE_BOUNDARY_NATIVE_PULLBACK_PARALLEL_DECLARED\n"
  Lean.logInfo "SOURCE_BOUNDARY_NATIVE_PULLBACK_PARALLEL_DECLARED"

open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.Handoff20261011.TargetConvention

/-- Existing actual retained reference flatness supplies this endpoint directly. -/
theorem framedPullback_retainedReference_flat {K : Representative}
    (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement (targetRepresentative m))
    (g : SU2) (p : Complement K) :
    complementCurvature K (framedPullback e g (HonestLift.retainedReference m hm lambda)).form p = 0 := by
  exact framedPullback_flat e g (HonestLift.retainedReference m hm lambda)
    (targetReferenceForm_flat m hm lambda.val) p

run_cmd do
  liftM <| IO.FS.createDirAll "temp"
  liftM <| IO.FS.writeFile "temp/SourceNativePullbackNaturality.LAST.txt" "SOURCE_BOUNDARY_RETAINED_REFERENCE_FLAT_DECLARED\n"
  Lean.logInfo "SOURCE_BOUNDARY_RETAINED_REFERENCE_FLAT_DECLARED"

/-- Existing actual retained full flatness supplies this endpoint directly. -/
theorem framedPullback_retainedFull_flat {K : Representative}
    (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement (targetRepresentative m))
    (g : SU2) (p : Complement K) :
    complementCurvature K (framedPullback e g (HonestLift.retainedFull m hm lambda)).form p = 0 := by
  exact framedPullback_flat e g (HonestLift.retainedFull m hm lambda)
    (targetFullNativeForm_flat m hm (targetFullResidueParameter m hm lambda)) p

run_cmd do
  liftM <| IO.FS.createDirAll "temp"
  liftM <| IO.FS.writeFile "temp/SourceNativePullbackNaturality.LAST.txt" "SOURCE_BOUNDARY_RETAINED_FULL_FLAT_DECLARED\n"
  Lean.logInfo "SOURCE_BOUNDARY_RETAINED_FULL_FLAT_DECLARED"

/-- The baseline also uses its pre-existing actual flatness proof. -/
theorem framedPullback_targetBaseline_flat {K : Representative}
    (m : ℕ) (hm : 2 ≤ m)
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement (targetRepresentative m))
    (g : SU2) (p : Complement K) :
    let A : ChernSimonsFunctional.SmoothForm (targetRepresentative m) :=
      { form := (targetBaseline m hm).form
        mem_su2 := (targetBaseline m hm).mem_su2
        smooth := (targetBaseline m hm).smooth }
    complementCurvature K (framedPullback e g A).form p = 0 := by
  let A : ChernSimonsFunctional.SmoothForm (targetRepresentative m) :=
    { form := (targetBaseline m hm).form
      mem_su2 := (targetBaseline m hm).mem_su2
      smooth := (targetBaseline m hm).smooth }
  have hA : ∀ q, complementCurvature (targetRepresentative m) A.form q = 0 :=
    (targetBaseline m hm).flat
  change complementCurvature K (framedPullback e g A).form p = 0
  exact framedPullback_flat e g A hA p

run_cmd do
  liftM <| IO.FS.createDirAll "temp"
  liftM <| IO.FS.writeFile "temp/SourceNativePullbackNaturality.LAST.txt" "SOURCE_EOF_NATIVE_PULLBACK_NATURALITY_NOT_A_PASS\n"
  Lean.logInfo "SOURCE_EOF_NATIVE_PULLBACK_NATURALITY_NOT_A_PASS"

end KnotHolonomy.ProofExecution20261021.SourceNativePullbackNaturality
