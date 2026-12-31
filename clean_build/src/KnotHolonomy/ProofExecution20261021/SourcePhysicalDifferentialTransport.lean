import KnotHolonomy.ProofExecution20261021.SourceSmoothCoreTransport
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeHilbertConnection
import KnotHolonomy.Dots.Development.GaugeGeometry.NativePullback
import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldNativeGauge
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Tactic

/-! Mutable, UNREGISTERED and UNCHECKED physical d0/d1 draft.
Actual SmoothForm coefficients and native covariant differentials are used.
There is no orientation/Hodge/Hessian/closure/domain/flat-family conclusion.
No theorem from the pending naturality draft is assumed or imported. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle FiberBundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.SourcePhysicalDifferentialTransport
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open ChernSimonsFunctional GaugeGeometry ManifoldConnections RepresentationDeformation
open SphereIntegration SingularAnalysis SingularAnalysis.FixedCone
open SingularAnalysis.SU2HilbertTrace SingularAnalysis.SU2OneForm
open SourceExistingFamilyTransport SourceAnalyticTransport SourceSmoothCoreTransport
attribute [local instance] BoundaryTransport.boundaryMatrixAddCommGroup
  BoundaryTransport.boundaryMatrixModule BoundaryTransport.boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

run_cmd do
  liftM <| IO.FS.createDirAll "temp"
  liftM <| IO.FS.writeFile "temp/SourcePhysicalDifferentialTransport.LAST.txt" "PHYSICAL_DIFFERENTIAL_START_NOT_A_PASS\n"
  Lean.logInfo "PHYSICAL_DIFFERENTIAL_START_NOT_A_PASS"

/-- The same actual constructor as pending framedPullback, independent of its proofs. -/
def framedForm {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (g : SU2)
    (A : SmoothForm L) : SmoothForm K :=
  constantFrameSmoothForm g (pullbackSmoothForm e A)

theorem framedForm_apply {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (g : SU2)
    (A : SmoothForm L) (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    (framedForm e g A).form p v =
      (g : Matrix2) * A.form (e p) (mfderiv (𝓡 3) (𝓡 3) e p v) * (g⁻¹ : SU2) := by
  simp only [framedForm, constantFrameSmoothForm_form_apply, pullbackSmoothForm_form_apply]

/-- Independent derivative plus actual A-bracket, not an operator conjugation. -/
def nativeConnection {K : Representative} (A : SmoothForm K) :
    CovariantDerivative (𝓡 3) HilbertSU2 (Bundle.Trivial (Complement K) HilbertSU2) :=
  hilbertNativeAdjointConnection (𝓡 3) A.form A.mem_su2

theorem nativeConnection_contMDiff {K : Representative} (A : SmoothForm K) :
    CovariantDerivative.ContMDiffCovariantDerivative (nativeConnection A) ∞ :=
  hilbertNativeAdjointConnection_contMDiff (𝓡 3) A.form A.mem_su2 A.smooth

theorem nativeConnection_apply {K : Representative} (A : SmoothForm K)
    (σ : Complement K → HilbertSU2) (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    nativeConnection A σ p v = mvfderiv (𝓡 3) σ p v +
      adjoint (tangentFormToSU2 (𝓡 3) A.form A.mem_su2 p v) (σ p) :=
  hilbertNativeAdjointConnection_apply (𝓡 3) A.form A.mem_su2 σ p v

def nativeD0 {K : Representative} (A : SmoothForm K) :
    ConeSmoothSection K HilbertSU2 →ₗ[ℝ] ConeSmoothOneForm K HilbertSU2 :=
  nativeSmoothD0 (nativeConnection A) (nativeConnection_contMDiff A)

def nativeD1 {K : Representative} (A : SmoothForm K) :=
  nativeSmoothD1 (nativeConnection A)

theorem nativeD0_apply {K : Representative} (A : SmoothForm K)
    (σ : ConeSmoothSection K HilbertSU2) (p : Complement K) :
    nativeD0 A σ p = nativeConnection A σ p := rfl

theorem nativeD1_apply {K : Representative} (A : SmoothForm K)
    (a : ConeSmoothOneForm K HilbertSU2) :
    nativeD1 A a = nativeCovariantExteriorDerivative (nativeConnection A) a
      ((nativeSmoothOneForm_evaluation_contMDiff a).mdifferentiable (by simp)) := rfl

/-- Exact literal W readback in the original actual su2 carrier. -/
theorem weylColor_toActual (x : HilbertSU2) :
    toActual (weylColor x) = adjointLinear sourceWeyl (toActual x) := by
  apply Subtype.ext
  simpa only [toActual_coe, adjointLinear_apply, sourceWeyl_coe,
    sourceWeyl_inverse_coe] using weylColor_toMatrix x

/-- The actual normalized Hilbert commutator has no additional minus. -/
theorem weylColor_bracket (x y : HilbertSU2) :
    bracketCoordinates (weylColor x) (weylColor y) = weylColor (bracketCoordinates x y) := by
  apply toActual.injective
  apply Subtype.ext
  change toMatrix (bracketCoordinates (weylColor x) (weylColor y)) =
    toMatrix (weylColor (bracketCoordinates x y))
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [toMatrix_apply, coordinateMatrix, bracketCoordinates, weylColor_apply,
      Complex.mul_re, Complex.mul_im] <;> ring

theorem weylColor_adjoint (X : su2) (y : HilbertSU2) :
    adjoint (adjointLinear sourceWeyl X) (weylColor y) = weylColor (adjoint X y) := by
  let x : HilbertSU2 := toActual.symm X
  have hx : toActual x = X := toActual.apply_symm_apply X
  rw [← hx, ← weylColor_toActual, adjoint_eq_bracketCoordinates,
    adjoint_eq_bracketCoordinates, weylColor_bracket]

theorem framedForm_toSU2 {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (g : SU2)
    (A : SmoothForm L) (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    tangentFormToSU2 (𝓡 3) (framedForm e g A).form (framedForm e g A).mem_su2 p v =
      adjointLinear g (tangentFormToSU2 (𝓡 3) A.form A.mem_su2 (e p)
        (mfderiv (𝓡 3) (𝓡 3) e p v)) := by
  apply Subtype.ext
  exact framedForm_apply e g A p v

/-- Generic actual g covariance on genuinely differentiable original sections. -/
theorem nativeAdjoint_framedPullback {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (g : SU2) (A : SmoothForm L)
    (σ : Complement L → su2) (p : Complement K) (v : TangentSpace (𝓡 3) p)
    (hσ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, su2) σ (e p)) :
    nativeAdjointConnection (𝓡 3) (framedForm e g A).form (framedForm e g A).mem_su2
      (fun q => adjointLinear g (σ (e q))) p v =
      adjointLinear g (nativeAdjointConnection (𝓡 3) A.form A.mem_su2 σ (e p)
        (mfderiv (𝓡 3) (𝓡 3) e p v)) := by
  have he := e.contMDiff.mdifferentiable (by simp) p
  have hg : MDifferentiable (𝓡 3) 𝓘(ℝ, Matrix2)
      (fun _ : Complement K => (g : Matrix2)) := mdifferentiable_const
  have hc := nativeAdjointConnection_manifoldGauge_covariance (𝓡 3)
    (pullbackSmoothForm e A).form (pullbackSmoothForm e A).mem_su2
    (fun _ => g) hg (fun q => σ (e q)) p v (hσ.comp p he)
  have hp := nativeAdjointConnection_pullback_section (𝓡 3) (𝓡 3)
    A.form A.mem_su2 e σ p v he hσ
  simpa only [framedForm, constantFrameSmoothForm, pullbackSmoothForm, hp] using hc

run_cmd do
  liftM <| IO.FS.writeFile "temp/SourcePhysicalDifferentialTransport.LAST.txt" "PHYSICAL_DIFFERENTIAL_W_NATIVE_ALGEBRA_DECLARED_NOT_A_PASS\n"
  Lean.logInfo "PHYSICAL_DIFFERENTIAL_W_NATIVE_ALGEBRA_DECLARED_NOT_A_PASS"

/-- Point-local native Hilbert derivative formula; actual differentiability is retained. -/
theorem nativeConnection_framedPullback_at {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (A : SmoothForm L)
    (σ : Complement L → HilbertSU2) (p : Complement K) (v : TangentSpace (𝓡 3) p)
    (hσ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, HilbertSU2) σ (e p)) :
    nativeConnection (framedForm e sourceWeyl A)
      (fun q => weylColor (σ (e q))) p v =
      weylColor (nativeConnection A σ (e p) (mfderiv (𝓡 3) (𝓡 3) e p v)) := by
  have he := e.contMDiff.mdifferentiable (by simp) p
  have hc := clm_mvfderiv_comp (𝓡 3)
    weylColor.toContinuousLinearEquiv.toContinuousLinearMap (hσ.comp p he)
  have hp := mvfderiv_comp p hσ he
  have hd := congrArg (fun T : TangentSpace (𝓡 3) p →L[ℝ] HilbertSU2 => T v) hc
  rw [hp] at hd
  simp only [ContinuousLinearMap.comp_apply] at hd
  change mvfderiv (𝓡 3) (fun q => weylColor (σ (e q))) p v =
    weylColor (mvfderiv (𝓡 3) σ (e p) (mfderiv (𝓡 3) (𝓡 3) e p v)) at hd
  rw [nativeConnection_apply, nativeConnection_apply, framedForm_toSU2, hd, weylColor_adjoint]
  exact (map_add weylColor _ _).symm

theorem nativeD0_pullback_at {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (A : SmoothForm L)
    (σ : ConeSmoothSection L HilbertSU2) (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    nativeD0 (framedForm e sourceWeyl A) (pullScalar e σ) p v =
      weylColor (nativeD0 A σ (e p) (mfderiv (𝓡 3) (𝓡 3) e p v)) := by
  exact nativeConnection_framedPullback_at e A σ p v
    (((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp σ.contMDiff).mdifferentiable (by simp) (e p))

theorem nativeD0_pullback {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (A : SmoothForm L)
    (σ : ConeSmoothSection L HilbertSU2) :
    nativeD0 (framedForm e sourceWeyl A) (pullScalar e σ) = pullOne e (nativeD0 A σ) := by
  apply ContMDiffSection.ext
  intro p
  apply ContinuousLinearMap.ext
  intro v
  exact nativeD0_pullback_at e A σ p v

private theorem push_mpullback {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L)
    (X : (q : Complement L) → TangentSpace (𝓡 3) q) (p : Complement K) :
    mfderiv (𝓡 3) (𝓡 3) e p (VectorField.mpullback (𝓡 3) (𝓡 3) e X p) = X (e p) := by
  change (mfderiv (𝓡 3) (𝓡 3) e p) ((mfderiv (𝓡 3) (𝓡 3) e p).inverse (X (e p))) = _
  exact (e.isInvertible_mfderiv (by simp)).self_apply_inverse _

private theorem mpullback_mdifferentiableAt {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L)
    (X : (q : Complement L) → TangentSpace (𝓡 3) q) (p : Complement K)
    (hX : ContMDiffAt (𝓡 3) (𝓡 3).tangent 1
      (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 3) (Complement L))) (e p)) :
    MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun q => (⟨q, VectorField.mpullback (𝓡 3) (𝓡 3) e X q⟩ :
        TangentBundle (𝓡 3) (Complement K))) p := by
  have he : ContMDiffAt (𝓡 3) (𝓡 3) 2 e p := e.contMDiff.contMDiffAt.of_le (by simp)
  exact (hX.mpullback_vectorField_preimage he
    (e.isInvertible_mfderiv (by simp)) (by norm_num)).mdifferentiableAt one_ne_zero

private theorem nativeD1_on_pulled_fields {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (A : SmoothForm L)
    (a : ConeSmoothOneForm L HilbertSU2) (p : Complement K)
    (X Y : (q : Complement L) → TangentSpace (𝓡 3) q)
    (hX : ContMDiffAt (𝓡 3) (𝓡 3).tangent 1
      (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 3) (Complement L))) (e p))
    (hY : ContMDiffAt (𝓡 3) (𝓡 3).tangent 1
      (fun q => (⟨q, Y q⟩ : TangentBundle (𝓡 3) (Complement L))) (e p)) :
    nativeD1 (framedForm e sourceWeyl A) (pullOne e a) p
      (VectorField.mpullback (𝓡 3) (𝓡 3) e X p)
      (VectorField.mpullback (𝓡 3) (𝓡 3) e Y p) =
      weylColor (nativeD1 A a (e p) (X (e p)) (Y (e p))) := by
  let Xs := VectorField.mpullback (𝓡 3) (𝓡 3) e X
  let Ys := VectorField.mpullback (𝓡 3) (𝓡 3) e Y
  have hXs := mpullback_mdifferentiableAt e X p hX
  have hYs := mpullback_mdifferentiableAt e Y p hY
  have hXaC : ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, HilbertSU2)) 1
      (fun q => (⟨q, a q (X q)⟩ : TotalSpace HilbertSU2
        (Bundle.Trivial (Complement L) HilbertSU2))) (e p) :=
    ((nativeSmoothOneForm_evaluation_contMDiff a).contMDiffAt.of_le (by simp)).comp (e p) hX
  have hYaC : ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, HilbertSU2)) 1
      (fun q => (⟨q, a q (Y q)⟩ : TotalSpace HilbertSU2
        (Bundle.Trivial (Complement L) HilbertSU2))) (e p) :=
    ((nativeSmoothOneForm_evaluation_contMDiff a).contMDiffAt.of_le (by simp)).comp (e p) hY
  have hXa := ((contMDiffAt_trivial_section_iff (𝓡 3) HilbertSU2
    (fun q => a q (X q)) (e p)).mp hXaC).mdifferentiableAt one_ne_zero
  have hYa := ((contMDiffAt_trivial_section_iff (𝓡 3) HilbertSU2
    (fun q => a q (Y q)) (e p)).mp hYaC).mdifferentiableAt one_ne_zero
  have hx : (fun q => pullOne e a q (Xs q)) = fun q => weylColor (a (e q) (X (e q))) := by
    funext q
    rw [pullOne_apply, push_mpullback]
  have hy : (fun q => pullOne e a q (Ys q)) = fun q => weylColor (a (e q) (Y (e q))) := by
    funext q
    rw [pullOne_apply, push_mpullback]
  have hb := VectorField.mpullback_mlieBracket
    (I := 𝓡 3) (I' := 𝓡 3) (f := e) (x₀ := p)
    (hX.mdifferentiableAt one_ne_zero) (hY.mdifferentiableAt one_ne_zero)
    e.contMDiff.contMDiffAt (by simp)
  rw [nativeD1_apply, nativeCovariantExteriorDerivative_apply _ _ _ hXs hYs,
    nativeD1_apply, nativeCovariantExteriorDerivative_apply _ _ _
      (hX.mdifferentiableAt one_ne_zero) (hY.mdifferentiableAt one_ne_zero)]
  rw [hy, hx, nativeConnection_framedPullback_at e A _ p _ hYa,
    nativeConnection_framedPullback_at e A _ p _ hXa]
  rw [push_mpullback, push_mpullback]
  have hb' : mfderiv (𝓡 3) (𝓡 3) e p (VectorField.mlieBracket (𝓡 3) Xs Ys p) =
      VectorField.mlieBracket (𝓡 3) X Y (e p) := by
    rw [← hb]
    exact push_mpullback e (VectorField.mlieBracket (𝓡 3) X Y) p
  rw [pullOne_apply, hb']
  simp only [map_sub]

theorem nativeD1_pullback {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (A : SmoothForm L)
    (a : ConeSmoothOneForm L HilbertSU2) (p : Complement K)
    (v w : TangentSpace (𝓡 3) p) :
    nativeD1 (framedForm e sourceWeyl A) (pullOne e a) p v w =
      weylColor (nativeD1 A a (e p) (mfderiv (𝓡 3) (𝓡 3) e p v)
        (mfderiv (𝓡 3) (𝓡 3) e p w)) := by
  let X : (q : Complement L) → TangentSpace (𝓡 3) q :=
    FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) (mfderiv (𝓡 3) (𝓡 3) e p v)
  let Y : (q : Complement L) → TangentSpace (𝓡 3) q :=
    FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) (mfderiv (𝓡 3) (𝓡 3) e p w)
  have hX : ContMDiffAt (𝓡 3) (𝓡 3).tangent 1
      (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 3) (Complement L))) (e p) :=
    contMDiffAt_extend (𝓡 3) (EuclideanSpace ℝ (Fin 3)) _
  have hY : ContMDiffAt (𝓡 3) (𝓡 3).tangent 1
      (fun q => (⟨q, Y q⟩ : TangentBundle (𝓡 3) (Complement L))) (e p) :=
    contMDiffAt_extend (𝓡 3) (EuclideanSpace ℝ (Fin 3)) _
  have hX0 : X (e p) = mfderiv (𝓡 3) (𝓡 3) e p v := by
    simp only [X, FiberBundle.extend_apply_self]
  have hY0 : Y (e p) = mfderiv (𝓡 3) (𝓡 3) e p w := by
    simp only [Y, FiberBundle.extend_apply_self]
  have hx : VectorField.mpullback (𝓡 3) (𝓡 3) e X p = v := by
    change (mfderiv (𝓡 3) (𝓡 3) e p).inverse (X (e p)) = v
    rw [hX0]
    exact (e.isInvertible_mfderiv (by simp)).inverse_apply_self v
  have hy : VectorField.mpullback (𝓡 3) (𝓡 3) e Y p = w := by
    change (mfderiv (𝓡 3) (𝓡 3) e p).inverse (Y (e p)) = w
    rw [hY0]
    exact (e.isInvertible_mfderiv (by simp)).inverse_apply_self w
  have h := nativeD1_on_pulled_fields e A a p X Y hX hY
  simpa only [hx, hy, hX0, hY0] using h

run_cmd do
  liftM <| IO.FS.writeFile "temp/SourcePhysicalDifferentialTransport.LAST.txt" "PHYSICAL_DIFFERENTIAL_NATIVE_D0_D1_DECLARED_NOT_A_PASS\n"
  Lean.logInfo "PHYSICAL_DIFFERENTIAL_NATIVE_D0_D1_DECLARED_NOT_A_PASS"

/-- Actual one-form coefficient readback in the existing source-point L2 model.
No L2 admission of an arbitrary noncompact derivative is asserted. -/
theorem nativeD0_coordinate_readback {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (nu : ℝ) (z₀ : Circle)
    (A : SmoothForm L) (σ : ConeSmoothSection L HilbertSU2) (p : Complement K) :
    pulledFiberCoordinates e nu z₀ p
      (0, nativeD0 (framedForm e sourceWeyl A) (pullScalar e σ) p) =
      coefficientU (fiberCoordinates L nu z₀ (e p) (0, nativeD0 A σ (e p))) := by
  have h := pullExtendedField_coordinates e nu z₀
    (smoothNativeField L (0, nativeD0 A σ)) p
  rw [nativeD0_pullback]
  change pulledFiberCoordinates e nu z₀ p
    (0, weylColor.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((nativeD0 A σ (e p)).comp (mfderiv (𝓡 3) (𝓡 3) e p))) = _
  simpa only [pullExtendedField, smoothNativeField, ContMDiffSection.coe_zero,
    Pi.zero_apply, map_zero] using h

/-- D1 keeps its actual two-form carrier; these are the real pulled-frame entries. -/
theorem nativeD1_frame_readback {K L : Representative}
    (e : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L) (nu : ℝ) (z₀ : Circle)
    (A : SmoothForm L) (a : ConeSmoothOneForm L HilbertSU2) (p : Complement K)
    (i j : Fin 3) :
    nativeD1 (framedForm e sourceWeyl A) (pullOne e a) p
      (mfderiv (𝓡 3) (𝓡 3) e.symm (e p) (patchedConeFrame L nu z₀ (e p) i))
      (mfderiv (𝓡 3) (𝓡 3) e.symm (e p) (patchedConeFrame L nu z₀ (e p) j)) =
      weylColor (nativeD1 A a (e p)
        (patchedConeFrame L nu z₀ (e p) i) (patchedConeFrame L nu z₀ (e p) j)) := by
  rw [nativeD1_pullback, inverseDerivative_right, inverseDerivative_right]

run_cmd do
  liftM <| IO.FS.writeFile "temp/SourcePhysicalDifferentialTransport.LAST.txt" "PHYSICAL_DIFFERENTIAL_SOURCE_EOF_NOT_A_PASS\n"
  Lean.logInfo "PHYSICAL_DIFFERENTIAL_SOURCE_EOF_NOT_A_PASS"

end KnotHolonomy.ProofExecution20261021.SourcePhysicalDifferentialTransport

/- Exactly the same module-local instances also govern appended full-type applications. -/
attribute [local instance] KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing KnotHolonomy.Dots.Development.GaugeGeometry.nativeSU2Module
