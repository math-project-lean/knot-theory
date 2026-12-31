import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeTubeBound
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularLongitudeCoefficient
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeOneFormInner

/-!
Actual native coefficient admission from the literal collar normal form.
The source connection forms, physical cone norm and L2 carrier are unchanged.
These are coefficient results; no maximal/minimal domain equality is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

/-- Faithful Hilbert-valued native form of the supplied actual matrix form. -/
def nativeMatrixOneForm (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2) :
    (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] HilbertSU2 :=
  fun p => toActual.symm.toContinuousLinearMap.comp (tangentFormToSU2 (𝓡 3) A hA p)

@[simp] theorem nativeMatrixOneForm_toMatrix (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2) (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    toMatrix (nativeMatrixOneForm K A hA p v) = A p v :=
  toMatrix_symm _

/-- Actual tangent-evaluation smoothness supplies the existing smooth Hom bundle section. -/
def nativeMatrixSmoothOneForm (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) :
    ConeSmoothOneForm K HilbertSU2 :=
  ⟨nativeMatrixOneForm K A hA,
    tangentForm_section_contMDiff_of_evaluation (𝓡 3) _
      (toActual.symm.contDiff.comp_contMDiff
        (tangentFormToSU2_evaluation_contMDiff (𝓡 3) A hA hreg))⟩

/-- The original coefficient as a genuine zero-plus-one native extended section. -/
def nativeMatrixExtended (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) :
    SmoothExtended K := (0, nativeMatrixSmoothOneForm K A hA hreg)

/-- Literal subtraction retains the difference of the two actual angular residues. -/
theorem nativeCollarNormalForm_sub (K : Representative)
    (A A' : TangentMatrixForm (𝓡 3) (M := Complement K))
    (omega omega' : ℝ)
    (beta beta' : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (R : ℝ)
    (hcollar : NativeCollarNormalForm K A omega beta R)
    (hcollar' : NativeCollarNormalForm K A' omega' beta' R) :
    NativeCollarNormalForm K (A - A') (omega - omega') (beta - beta') R := by
  intro x hx v
  change nativeTubeMatrixPullback K A x v - nativeTubeMatrixPullback K A' x v = _
  rw [hcollar x hx v, hcollar' x hx v]
  simp only [Pi.sub_apply, sub_apply]
  module

/-- Equal real holonomy cancels the singular angular term on the same actual collar. -/
theorem nativeCollarNormalForm_sub_same_holonomy (K : Representative)
    (A A' : TangentMatrixForm (𝓡 3) (M := Complement K)) (omega : ℝ)
    (beta beta' : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (R : ℝ)
    (hcollar : NativeCollarNormalForm K A omega beta R)
    (hcollar' : NativeCollarNormalForm K A' omega beta' R) :
    NativeCollarNormalForm K (A - A') 0 (beta - beta') R := by
  simpa only [sub_self] using
    nativeCollarNormalForm_sub K A A' omega omega beta beta' R hcollar hcollar'

/-- The actual zero-residue form has only a true-unit longitudinal coefficient. -/
theorem native_zeroAngular_frame (K : Representative)
    (B : TangentMatrixForm (𝓡 3) (M := Complement K))
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R nu : ℝ)
    (hcollar : NativeCollarNormalForm K B 0 beta R)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < R) (i : Fin 3) :
    B (nativeTubeParam K x) (nativeTubeConeFrame K nu x i) =
      (if i = 0 then regularLongitudeCoefficient K beta x.1.1 else 0) •
        KnotHolonomy.Analysis.SU2AngularConnection.H := by
  have h := hcollar x hx (nativeTubeSourceConeFrame K nu x i)
  unfold nativeTubeMatrixPullback at h
  rw [nativeTubeOneFormPullback_frame] at h
  fin_cases i <;>
    simpa [nativeTubeSourceConeFrame, tubeConeSourceFrame, regularLongitudeCoefficient] using h

/-- Faithful physical color coordinates retain the same full longitude coefficient. -/
theorem native_zeroAngular_hilbert_frame (K : Representative)
    (B : TangentMatrixForm (𝓡 3) (M := Complement K)) (hB : ∀ p v, B p v ∈ su2)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R nu : ℝ)
    (hcollar : NativeCollarNormalForm K B 0 beta R)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < R) (i : Fin 3) :
    nativeMatrixOneForm K B hB (nativeTubeParam K x) (nativeTubeConeFrame K nu x i) =
      diagonal (if i = 0 then regularLongitudeCoefficient K beta x.1.1 else 0) := by
  apply toActual.injective
  apply Subtype.val_injective
  change toMatrix _ = toMatrix _
  rw [nativeMatrixOneForm_toMatrix, toMatrix_diagonal]
  exact native_zeroAngular_frame K B beta R nu hcollar x hx i

/-- The native patched-cone norm is exactly the absolute true-speed coefficient;
it contains no inverse-radius term and does not require rational holonomy. -/
theorem native_zeroAngular_norm (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (B : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hB : ∀ p v, B p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => B z.proj z.2))
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ)
    (hcollar : NativeCollarNormalForm K B 0 beta R)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < R)
    (hxi : ‖x.1.2‖ ≤ innerRadius K) :
    ‖fieldCoordinates K nu z₀ (smoothNativeField K (nativeMatrixExtended K B hB hreg))
      (nativeTubeParam K x)‖ = |regularLongitudeCoefficient K beta x.1.1| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [fieldCoordinates, fiberCoordinates_norm_sq K hnu.ne']
  change ⟪(0 : HilbertSU2), 0⟫_ℝ +
    coloredCometric K nu z₀ (nativeTubeParam K x)
      (nativeMatrixOneForm K B hB (nativeTubeParam K x))
      (nativeMatrixOneForm K B hB (nativeTubeParam K x)) = _
  rw [inner_zero_left, zero_add, ← nativeConeOneFormInner_eq_coloredCometric K hnu.ne',
    nativeConeOneFormInner_nativeTubeParam K hnu z₀ x hxi]
  simp only [native_zeroAngular_hilbert_frame K B hB beta R nu hcollar x hx,
    Fin.sum_univ_three, real_inner_self_eq_norm_sq, norm_diagonal]
  simp

end KnotHolonomy.Dots.Development.FixedConeBridge
