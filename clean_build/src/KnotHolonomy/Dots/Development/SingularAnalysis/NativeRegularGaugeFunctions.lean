import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCoveredCartesianRows
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularDeckTestAction

/-! Genuine variable-SU2 conjugacy on arbitrary four-function tests, retaining
actual smoothness and the literal tensor/color deck action. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections SU2HilbertTrace SU2OneForm CompatibleCover
open KnotHolonomy.Analysis.SU2AngularConnection

/-- The actual variable killing gauge on full physical coefficient functions. -/
def regularGaugeFunction (K : Representative) (ell : ℕ)
    (f : nativeTubeSourceOpen K → RealForm) (x : nativeTubeSourceOpen K) : RealForm :=
  extendedGauge (nativeRegularGauge K ell x) (f x)

/-- Its actual inverse action is pointwise full-SU2, with no Sobolev claim built in. -/
def regularUngaugeFunction (K : Representative) (ell : ℕ)
    (f : nativeTubeSourceOpen K → RealForm) (x : nativeTubeSourceOpen K) : RealForm :=
  extendedGauge ((nativeRegularGauge K ell x)⁻¹) (f x)

theorem regularGaugeFunction_ungauge (K : Representative) (ell : ℕ)
    (f : nativeTubeSourceOpen K → RealForm) :
    regularGaugeFunction K ell (regularUngaugeFunction K ell f) = f := by
  funext x
  rw [regularGaugeFunction,regularUngaugeFunction,← extendedGauge_mul,mul_inv_cancel,extendedGauge_one]

/-- Genuine inverse-gauged smoothness holds only on the punctured source. -/
theorem regularUngaugeFunction_contMDiff (K : Representative) (ell : ℕ)
    (f : nativeTubeSourceOpen K → RealForm) (hf : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ f) :
    ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ (regularUngaugeFunction K ell f) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => HilbertSU2)).symm.contDiff.contMDiff.comp
  apply contMDiff_pi_space.mpr
  intro j
  exact hilbertGauge_contMDiff sourceModel (fun x => (nativeRegularGauge K ell x)⁻¹) (fun x => f x j)
    (su2Inverse_contMDiff sourceModel _ (nativeRegularGauge_contMDiff K ell))
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => HilbertSU2) j).contDiff.contMDiff.comp hf)

/-- The actual deck test action is conjugate by the genuine killing gauge to
ordinary form-index pullback. Full-SU2 signs are retained in this exact identity. -/
theorem regularDeckTestAction_gauge (K : Representative) (ell : ℕ) (c : Circle)
    (f : nativeTubeSourceOpen K → RealForm) :
    regularDeckTestAction K ell c (regularGaugeFunction K ell f) =
      regularGaugeFunction K ell (fun x => normalFormRotation c⁻¹ (f (nativeDeckRotation K c x))) := by
  funext x
  rw [regularDeckTestAction,extendedDeckAction_apply,regularGaugeFunction,regularGaugeFunction,
    ← extendedGauge_normalFormRotation]
  have hg : nativeRegularGauge K ell (nativeDeckRotation K c x) =
      deckGauge ell c * nativeRegularGauge K ell x := killingGauge_rotation ell c x.property.2
  rw [hg,extendedGauge_mul,← extendedGauge_mul,← deckGauge_mul,inv_mul_cancel,deckGauge_one,extendedGauge_one]

/-- Actual gauge covariance assembles into the literal four Cartesian rows
for every genuinely smooth coefficient input. -/
theorem nativeCartesianRows_regularGauge (K : Representative) (n ell : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p w, A p w ∈ su2)
    (f : nativeTubeSourceOpen K → RealForm) (hf : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ f) :
    nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA)
      (regularGaugeFunction K ell f) = regularGaugeFunction K ell
      (nativeCartesianRows K (nativeTubeCoveredMatrix K n A) (nativeTubeCoveredMatrix_su2 K n A hA) f) := by
  funext x
  exact nativeCartesianRows_gauge K (nativeTubeCoveredMatrix K n A) (nativeTubeCoveredMatrix_su2 K n A hA)
    (nativeRegularGauge K ell) ((nativeRegularGauge_contMDiff K ell).mdifferentiable (by simp)) f x
    (fun j => ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => HilbertSU2) j).contDiff.contMDiff.comp hf).mdifferentiable (by simp) x)

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
