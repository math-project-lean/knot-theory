import KnotHolonomy.Dots.Development.FixedConeBridge.NativeAngularCurvatureSource
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeAngularSquareAlgebra
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeAngularEnergyGreen
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeAngularMultiplierBound
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCartesianRowsLinearity
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeNormalCalculus
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeOneFormInner
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeDivergenceCoefficients

/-!
# Genuine differential and compact energy suppliers for the native Hardy bound

The reference connection, the true tube frame and the original Hessian are
retained. The intended final estimate controls the off-diagonal inverse radius
by the original compact Hessian graph norm. Intermediate theorems below are
labelled by their exact content; a differential identity alone is not that
estimate, and no maximal-domain regularity is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open SphereIntegration GaugeGeometry ReferenceConnection ManifoldConnections SingularAnalysis
open SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace SingularAnalysis.SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

/-- The genuine inverse normal radius on the actual punctured tube source. -/
def nativeInverseTubeRadius (K : Representative) (x : nativeTubeSourceOpen K) : ℝ :=
  ‖x.1.2‖⁻¹

theorem nativeInverseTubeRadius_contMDiff (K : Representative) :
    ContMDiff sourceModel 𝓘(ℝ, ℝ) ∞ (nativeInverseTubeRadius K) := by
  have hn : ContMDiff sourceModel 𝓘(ℝ, E2) ∞
      (fun x : nativeTubeSourceOpen K => x.1.2) := contMDiff_snd.comp contMDiff_subtype_val
  intro x
  have hr : ContDiffAt ℝ ∞ (fun z : E2 => ‖z‖⁻¹) x.1.2 :=
    (contDiffAt_norm ℝ x.property.2).inv (norm_ne_zero_iff.mpr x.property.2)
  have hcomp := hr.contMDiffAt.comp x (hn x)
  exact hcomp

/-- The radius derivative keeps the actual source tangent lift; longitude and
angular derivatives vanish and the radial derivative is minus radius squared. -/
theorem nativeInverseTubeRadius_derivative (K : Representative) (nu : ℝ)
    (x : nativeTubeSourceOpen K) (i : Fin 3) :
    nativeTubePrincipalDerivative K nu (nativeInverseTubeRadius K) x i =
      ![0, -(nativeInverseTubeRadius K x)^2, 0] i := by
  have hd := (hasDerivAt_inv (norm_ne_zero_iff.mpr x.property.2)).comp_hasFDerivAt
    x.1.2 (NormalCone.norm_hasFDerivAt x.property.2)
  change HasFDerivAt (fun z : E2 => ‖z‖⁻¹) _ x.1.2 at hd
  unfold nativeTubePrincipalDerivative nativeInverseTubeRadius
  rw [nativeTubeNormalFunction_mvfderiv K _ x hd.differentiableAt, hd.fderiv]
  fin_cases i <;>
    simp [nativeTubeSourceConeFrame, tubeConeSourceFrame,
      NormalCone.radialForm_radialUnit x.property.2, inv_pow]

/-- Actual source coefficient locality also holds in the physical four-slot fiber. -/
theorem nativePolarFourDerivative_congr_germ (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    {f g : nativeTubeSourceOpen K → RealForm} {x : nativeTubeSourceOpen K}
    (hfg : f =ᶠ[𝓝 x] g) (i : Fin 3) :
    nativePolarFourDerivative K nu A hA f x i = nativePolarFourDerivative K nu A hA g x i := by
  ext j
  exact nativeTubeCoefficientDerivative_congr_germ K nu A hA
    (hfg.mono (fun y hy => congrArg (fun w : RealForm => w j) hy)) i

theorem nativePolarFourDerivative_add (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (f g : nativeTubeSourceOpen K → RealForm) (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, RealForm) f x)
    (hg : MDifferentiableAt sourceModel 𝓘(ℝ, RealForm) g x) (i : Fin 3) :
    nativePolarFourDerivative K nu A hA (fun y => f y + g y) x i =
      nativePolarFourDerivative K nu A hA f x i + nativePolarFourDerivative K nu A hA g x i :=
  nativeFourDerivative_add K _ _ f g x hf hg _

/-- The literal first-order source expression of the original native block. -/
def nativePolarExpression (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (f : nativeTubeSourceOpen K → RealForm) (x : nativeTubeSourceOpen K) : RealForm :=
  nativeCliffordPolarValue (nativeInverseTubeRadius K x) (f x)
    (nativePolarFourDerivative K nu A hA f x)

theorem nativePolarExpression_congr_germ (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    {f g : nativeTubeSourceOpen K → RealForm} {x : nativeTubeSourceOpen K}
    (hfg : f =ᶠ[𝓝 x] g) :
    nativePolarExpression K nu A hA f x = nativePolarExpression K nu A hA g x := by
  simp only [nativePolarExpression, nativeCliffordPolarValue,
    nativePolarFourDerivative_congr_germ K nu A hA hfg, hfg.eq_of_nhds]

theorem nativePolarExpression_contMDiff (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : nativeTubeSourceOpen K → RealForm) (hf : ContMDiff sourceModel 𝓘(ℝ, RealForm) ∞ f) :
    ContMDiff sourceModel 𝓘(ℝ, RealForm) ∞ (nativePolarExpression K nu A hA f) := by
  have hd (i : Fin 3) := nativePolarFourDerivative_contMDiff K nu A hA hreg f hf i
  have hj := nativeAngularRotation.contDiff.contMDiff.comp hf
  exact ((nativeCliffordAxis 0).contDiff.contMDiff.comp (hd 0)).add
    ((nativeCliffordAxis 1).contDiff.contMDiff.comp (hd 1)) |>.add
      ((nativeCliffordAxis 2).contDiff.contMDiff.comp
        ((hd 2).add ((nativeInverseTubeRadius_contMDiff K).smul hj)))

/-- Differentiating the actual first-order expression supplies its full second
jet, including the derivative of the inverse-radius rotation term. -/
theorem nativePolarExpression_derivative (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : nativeTubeSourceOpen K → RealForm) (hf : ContMDiff sourceModel 𝓘(ℝ, RealForm) ∞ f)
    (x : nativeTubeSourceOpen K) (i : Fin 3) :
    let D := nativePolarFourDerivative K nu A hA
    D (nativePolarExpression K nu A hA f) x i =
      nativeCliffordAxis 0 (D (fun y => D f y 0) x i) +
      nativeCliffordAxis 1 (D (fun y => D f y 1) x i) +
      nativeCliffordAxis 2 (D (fun y => D f y 2) x i +
        nativeInverseTubeRadius K x • nativeAngularRotation (D f x i) +
        nativeTubePrincipalDerivative K nu (nativeInverseTubeRadius K) x i • nativeAngularRotation (f x)) := by
  dsimp only
  have hd (j : Fin 3) := nativePolarFourDerivative_contMDiff K nu A hA hreg f hf j
  have hj := nativeAngularRotation.contDiff.contMDiff.comp hf
  have hr := nativeInverseTubeRadius_contMDiff K
  have ht := (hd 2).add (hr.smul hj)
  have hc (j : Fin 3) := (nativeCliffordAxis j).contDiff.contMDiff.comp (hd j)
  have hct := (nativeCliffordAxis 2).contDiff.contMDiff.comp ht
  unfold nativePolarExpression nativeCliffordPolarValue
  rw [nativePolarFourDerivative_add K nu A hA
    (fun y => nativeCliffordAxis 0 (nativePolarFourDerivative K nu A hA f y 0) +
      nativeCliffordAxis 1 (nativePolarFourDerivative K nu A hA f y 1))
    (fun y => nativeCliffordAxis 2 (nativePolarFourDerivative K nu A hA f y 2 +
      nativeInverseTubeRadius K y • nativeAngularRotation (f y))) x
    (((hc 0).add (hc 1)).mdifferentiable (by simp) x) (hct.mdifferentiable (by simp) x) i]
  rw [nativePolarFourDerivative_add K nu A hA
    (fun y => nativeCliffordAxis 0 (nativePolarFourDerivative K nu A hA f y 0))
    (fun y => nativeCliffordAxis 1 (nativePolarFourDerivative K nu A hA f y 1)) x
    ((hc 0).mdifferentiable (by simp) x) ((hc 1).mdifferentiable (by simp) x) i]
  rw [nativePolarFourDerivative_clifford K nu A hA _ x
      ((hd 0).mdifferentiable (by simp) x) i 0,
    nativePolarFourDerivative_clifford K nu A hA _ x
      ((hd 1).mdifferentiable (by simp) x) i 1,
    nativePolarFourDerivative_clifford K nu A hA
      (fun y => nativePolarFourDerivative K nu A hA f y 2 +
        nativeInverseTubeRadius K y • nativeAngularRotation (f y)) x
      (ht.mdifferentiable (by simp) x) i 2]
  rw [nativePolarFourDerivative_add K nu A hA
    (fun y => nativePolarFourDerivative K nu A hA f y 2)
    (fun y => nativeInverseTubeRadius K y • nativeAngularRotation (f y)) x
    ((hd 2).mdifferentiable (by simp) x) ((hr.smul hj).mdifferentiable (by simp) x) i,
    nativePolarFourDerivative_smul K nu A hA (nativeInverseTubeRadius K)
      (fun y => nativeAngularRotation (f y)) x
      (hr.mdifferentiable (by simp) x) (hj.mdifferentiable (by simp) x) i,
    nativePolarFourDerivative_rotation K nu A hA f x (hf.mdifferentiable (by simp) x) i]
  simp only [add_assoc]

/-- The original native Hessian and the genuine source differential expression
have the same germ at every point strictly inside the product cone collar. -/
theorem nativeExtended_hessian_polar_germ (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : SmoothExtended K) (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    nativeExtendedTubeCoefficients K nu (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u)
      =ᶠ[𝓝 x] nativePolarExpression K nu A hA (nativeExtendedTubeCoefficients K nu u) := by
  have hc : Continuous (fun y : nativeTubeSourceOpen K => ‖y.1.2‖) :=
    (continuous_snd.comp continuous_subtype_val).norm
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact nativeExtendedTubeCoefficients_hessian_clifford K hnu z₀ A hA hreg u y hy

/-- The actual second native Hessian, including its moving one-form frame,
has the covariant polar Laplacian formula. All three second-derivative
commutators are supplied by the proved native reference curvature theorem. -/
theorem nativeExtended_reference_hessian_square (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    let A := referenceConnection K omega
    let hA := referenceConnection_mem_su2 K omega
    let B := nativeConeExtendedHessian K hnu.ne' z₀ A hA (referenceConnection_contMDiff K omega)
    let f := nativeExtendedTubeCoefficients K nu u
    let D := nativePolarFourDerivative K nu A hA
    let rho := nativeInverseTubeRadius K x
    nativeExtendedTubeCoefficients K nu (B (B u)) x =
      -D (fun y => D f y 0) x 0 - D (fun y => D f y 1) x 1 - D (fun y => D f y 2) x 2 -
        rho • D f x 1 - (2 * rho) • nativeAngularRotation (D f x 2) -
        rho^2 • nativeAngularRotation (nativeAngularRotation (f x)) := by
  dsimp only
  let A := referenceConnection K omega
  let hA := referenceConnection_mem_su2 K omega
  let hreg := referenceConnection_contMDiff K omega
  let B := nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg
  let f := nativeExtendedTubeCoefficients K nu u
  let D := nativePolarFourDerivative K nu A hA
  let P := nativePolarExpression K nu A hA
  let rho := nativeInverseTubeRadius K x
  have hf : ContMDiff sourceModel 𝓘(ℝ, RealForm) ∞ f :=
    nativeExtendedTubeCoefficients_contMDiff K nu u
  have hg := nativeExtended_hessian_polar_germ K hnu z₀ A hA hreg u x hx
  have hgB := nativeExtended_hessian_polar_germ K hnu z₀ A hA hreg (B u) x hx
  have hB2 : nativeExtendedTubeCoefficients K nu (B (B u)) x = P (P f) x :=
    hgB.eq_of_nhds.trans (nativePolarExpression_congr_germ K nu A hA hg)
  change nativeExtendedTubeCoefficients K nu (B (B u)) x = _
  rw [hB2]
  have hc := nativeExtendedPolar_commutators K nu omega u x hx
  dsimp only at hc
  have hd (i : Fin 3) := nativePolarExpression_derivative K nu A hA hreg f hf x i
  dsimp only at hd
  have hs := nativeCliffordPolar_second_jet rho (f x) (D f x)
    (fun i j => D (fun y => D f y j) x i) hc.1 hc.2.1 hc.2.2
  change nativeCliffordPolarValue rho (P f x) (D (P f) x) = _
  rw [nativeCliffordPolarValue]
  dsimp only [P, D] at ⊢
  rw [hd 0, hd 1, hd 2]
  simpa only [nativeInverseTubeRadius_derivative, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    zero_smul, add_zero, neg_smul, sub_eq_add_neg, P, nativePolarExpression, rho, D, A, hA, f] using hs

/-- Vanishing of the original physical coefficient implies vanishing of each
actual moving-frame scalar contraction. The native fiber inverse supplies it. -/
theorem nativeExtendedComplementCoefficient_eq_zero (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (u : SmoothExtended K) (j : Fin 4) (p : Complement K)
    (hz : fieldCoordinates K nu z₀ (smoothNativeField K u) p = 0) :
    nativeExtendedComplementCoefficient K nu u j p = 0 := by
  have hi := fiberReconstruct_coordinates K hnu z₀ p (u.1 p, u.2 p)
  change fiberCoordinates K nu z₀ p (u.1 p, u.2 p) = 0 at hz
  rw [hz] at hi
  have h0 : fiberReconstruct K nu z₀ p 0 = 0 := by simp [fiberReconstruct]
  rw [h0] at hi
  have hu0 := congrArg Prod.fst hi.symm
  have hu1 := congrArg Prod.snd hi.symm
  change u.1 p = 0 at hu0
  change u.2 p = 0 at hu1
  fin_cases j <;> simp [nativeExtendedComplementCoefficient, hu0, hu1]

/-- The cutoff extension of each actual native coefficient really has compact
support when the input is in the unchanged compact core. -/
theorem nativeExtendedCollarCoefficient_hasCompactSupport (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) (j : Fin 4) :
    HasCompactSupport (nativeCollarCoefficientExtension K (nativeExtendedComplementCoefficient K nu u j)) := by
  apply hu.mono
  intro p hp
  contrapose! hp
  simp only [mem_support, not_not] at hp ⊢
  have hz := nativeExtendedComplementCoefficient_eq_zero K hnu z₀ u j p hp
  unfold nativeCollarCoefficientExtension
  split_ifs <;> simp only [hz, smul_zero]

/-- The genuine global smooth scalar section supplied by an original native
four-coefficient input; on the inner tube it has exactly the original germ. -/
def nativeExtendedCollarSection (K : Representative) (nu : ℝ) (u : SmoothExtended K) (j : Fin 4) :
    ConeSmoothSection K HilbertSU2 :=
  ⟨nativeCollarCoefficientExtension K (nativeExtendedComplementCoefficient K nu u j),
    (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mpr
      (nativeCollarCoefficientExtension_contMDiff K _
        (nativeExtendedComplementCoefficient_contMDiffOn K nu u j))⟩

theorem nativeExtendedCollarSection_source_germ (K : Representative) (nu : ℝ)
    (u : SmoothExtended K) (j : Fin 4) (x : nativeTubeSourceOpen K)
    (hx : ‖x.1.2‖ < innerRadius K) :
    ((nativeExtendedCollarSection K nu u j : Complement K → HilbertSU2) ∘ nativeTubeParam K)
      =ᶠ[𝓝 x] (fun y => nativeExtendedTubeCoefficients K nu u y j) := by
  have hr : ‖(tubeInverse K (nativeTubeParam K x)).2‖ < innerRadius K := by
    simpa only [tubeInverse_nativeTubeParam] using hx
  have h := (nativeCollarCoefficientExtension_germ K
    (nativeExtendedComplementCoefficient K nu u j)
      (nativeTubeParam_mem_puncturedTube K x) hr).comp_tendsto
        (nativeTubeParam_contMDiff K).continuous.continuousAt
  filter_upwards [h] with y hy
  exact hy.trans (nativeExtendedComplementCoefficient_param K nu u j y)

/-- The native divergence of the actual global gradient extension has exactly
the scalar polar Laplacian on the inner tube, with the required radial drift. -/
theorem nativeCompactCoefficient_gradient_divergence (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K) (j : Fin 4)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    let A := referenceConnection K omega
    let hA := referenceConnection_mem_su2 K omega
    let hreg := referenceConnection_contMDiff K omega
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
    let sigma := nativeExtendedCollarSection K nu u j
    let D := nativeTubeCoefficientDerivative K nu A hA
    let f := fun y => nativeExtendedTubeCoefficients K nu u y j
    coneSmoothCoordinateDivergence K hnu.ne' z₀ cov hcov (nativeSmoothD0 cov hcov sigma)
      (nativeTubeParam K x) =
        (∑ i : Fin 3, D (fun y => D f y i) x i) + nativeInverseTubeRadius K x • D f x 1 := by
  dsimp only
  let A := referenceConnection K omega
  let hA := referenceConnection_mem_su2 K omega
  let hreg := referenceConnection_contMDiff K omega
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let sigma := nativeExtendedCollarSection K nu u j
  let alpha := nativeSmoothD0 cov hcov sigma
  let D := nativeTubeCoefficientDerivative K nu A hA
  let f := fun y => nativeExtendedTubeCoefficients K nu u y j
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ (sigma : Complement K → HilbertSU2) :=
    (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp sigma.contMDiff
  have hg := nativeExtendedCollarSection_source_germ K nu u j x hx
  have ht (i k : Fin 3) := nativeTubeCoefficientDerivative_twice_pullback K nu A hA hreg
    sigma hs x i k
  have he (i k : Fin 3) := nativeTubeCoefficientDerivative_twice_congr_germ K nu A hA hg i k
  have hd (i : Fin 3) := nativeTubeCoefficientDerivative_congr_germ K nu A hA hg i
  have hpull (i : Fin 3) := nativeTubeHilbertConnection_pullback_frame K nu A hA sigma x
    (hs.mdifferentiable (by simp) _) i
  have hp := nativeTubeParam_mem_puncturedTube K x
  have hr : ‖(tubeInverse K (nativeTubeParam K x)).2‖ < innerRadius K := by
    simpa only [tubeInverse_nativeTubeParam] using hx
  have hdiv := coneSmoothCoordinateDivergence_tubeFrame K hnu z₀ cov hcov alpha hp hr
  change coneSmoothCoordinateDivergence K hnu.ne' z₀ cov hcov alpha (nativeTubeParam K x) = _
  rw [hdiv]
  have hfirst (i : Fin 3) :
      cov (fun q => alpha q (nativeTubeConeVectorField K nu i q)) (nativeTubeParam K x)
        (nativeTubeConeVectorField K nu i (nativeTubeParam K x)) = D (fun y => D f y i) x i := by
    exact (ht i i).symm.trans (he i i)
  have hsecond (i : Fin 3) : alpha (nativeTubeParam K x)
      (nativeTubeConeVectorField K nu i (nativeTubeParam K x)) = D f x i := by
    simpa only [alpha, nativeSmoothD0_apply, nativeTubeConeVectorField_param] using
      (hpull i).symm.trans (hd i)
  simp only [hfirst, hsecond]
  simp only [nativeTubeFrameDivergenceCoefficient_eq K hnu z₀ hp hr,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zero_smul, zero_add, add_zero,
    tubeInverse_nativeTubeParam, nativeInverseTubeRadius]
  rfl

/-- Genuine finite first-derivative energy and its ordinary native Green
pairing for each actual compact-core coefficient. No integrability input is
assumed and no infinite Bochner integral is used as a finite equality. -/
theorem nativeCompactCoefficient_gradient_energy (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) (j : Fin 4) :
    let A := referenceConnection K omega
    let hA := referenceConnection_mem_su2 K omega
    let hreg := referenceConnection_contMDiff K omega
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
    let sigma := nativeExtendedCollarSection K nu u j
    let alpha := nativeSmoothD0 cov hcov sigma
    Integrable (fun p => nativeConeOneFormInner K nu z₀ p (alpha p) (alpha p))
        (patchedConeMeasure K nu) ∧
      Integrable (fun p => ⟪sigma p, coneSmoothCoordinateDivergence K hnu.ne' z₀ cov hcov alpha p⟫_ℝ)
        (patchedConeMeasure K nu) ∧
      (∫ p, nativeConeOneFormInner K nu z₀ p (alpha p) (alpha p) ∂patchedConeMeasure K nu) =
        -(∫ p, ⟪sigma p, coneSmoothCoordinateDivergence K hnu.ne' z₀ cov hcov alpha p⟫_ℝ
          ∂patchedConeMeasure K nu) := by
  exact nativeConeGaugeGreen_integral K hnu z₀ (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)
    (nativeExtendedCollarSection K nu u j)
    (nativeSmoothD0 _ (hilbertNativeAdjointConnection_contMDiff (𝓡 3)
      (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
      (referenceConnection_contMDiff K omega)) (nativeExtendedCollarSection K nu u j))
    (nativeExtendedCollarCoefficient_hasCompactSupport K hnu.ne' z₀ u hu j)

end KnotHolonomy.Dots.Development.FixedConeBridge
