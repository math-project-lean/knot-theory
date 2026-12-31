import KnotHolonomy.Dots.Development.FlatCorrespondence.BundleRegularity
import Mathlib.Analysis.Calculus.VectorField

/-!
# Actual local flatness of the constructed native connection

The native derivative is pulled through an actual base parametrization and an
actual bundle chart. It becomes the ordinary derivative of the actual local
section. Its curvature commutator, including the nonconstant-vector-field Lie
bracket correction, is proved to vanish by the genuine second-derivative theorem.
Mathlib at this pin has no general native curvature tensor for CovariantDerivative.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Bundle Filter Manifold
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} (Z : VectorBundleCore ℝ M F ι) [Z.IsContMDiff I ∞]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

local instance coreLocalTriv_memAtlas (i : ι) : MemTrivializationAtlas (Z.localTriv i) :=
  ⟨⟨i, rfl⟩⟩

/-- Literal native connection in an actual local bundle chart along a base parametrization. -/
def coordinateBundleDerivative (i : ι) (φ : V → M) (σ : (x : M) → Z.Fiber x)
    (x u : V) : F :=
  Z.coordChange (Z.indexAt (φ x)) i (φ x)
    (coreChartConnection I Z σ (φ x)
      (mfderiv 𝓘(ℝ, V) I φ x ((NormedSpace.fromTangentSpace x).symm u)))

/-- Genuine pullback computation of the native derivative; both differentiability
hypotheses concern the actual section and actual parametrization. -/
theorem coordinateBundleDerivative_eq_fderiv
    (hZ : ∀ (i j : ι) (x : M), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x)
    (i : ι) (φ : V → M) (σ : (x : M) → Z.Fiber x) {x : V}
    (hx : φ x ∈ Z.baseSet i)
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, σ y⟩ : Z.TotalSpace)) (φ x))
    (hφ : MDifferentiableAt 𝓘(ℝ, V) I φ x) (u : V) :
    coordinateBundleDerivative I Z i φ σ x u =
      fderiv ℝ (fun y => sectionCoordinate Z i σ (φ y)) x u := by
  have hs : MDifferentiableAt I 𝓘(ℝ, F) (sectionCoordinate Z i σ) (φ x) :=
    ((Z.localTriv i).mdifferentiableAt_section_iff I σ hx).mp hσ
  have hc := coreChartConnection_in_chart I Z hZ σ i hx hσ
  have hd := mvfderiv_comp x hs hφ
  have he := DFunLike.congr_fun hd ((NormedSpace.fromTangentSpace x).symm u)
  rw [mvfderiv_eq_fderiv] at he
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at he
  exact (DFunLike.congr_fun hc
    (mfderiv 𝓘(ℝ, V) I φ x ((NormedSpace.fromTangentSpace x).symm u))).trans he.symm

/-- Actual curvature commutator in every parallel bundle chart and actual smooth
base coordinate domain. The Lie-bracket correction is retained for variable fields. -/
theorem coordinateBundleDerivative_flat
    (hZ : ∀ (i j : ι) (x : M), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x)
    (i : ι) (φ : V → M) (σ : (x : M) → Z.Fiber x)
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun y => (⟨y, σ y⟩ : Z.TotalSpace)))
    {W : Set V} (hW : IsOpen W) (hφ : ContMDiffOn 𝓘(ℝ, V) I ∞ φ W)
    (hmap : MapsTo φ W (Z.baseSet i)) {x : V} (hx : x ∈ W)
    (U T : V → V) (hU : DifferentiableAt ℝ U x) (hT : DifferentiableAt ℝ T x) :
    fderiv ℝ (fun y => coordinateBundleDerivative I Z i φ σ y (T y)) x (U x) -
      fderiv ℝ (fun y => coordinateBundleDerivative I Z i φ σ y (U y)) x (T x) -
      coordinateBundleDerivative I Z i φ σ x (VectorField.lieBracket ℝ U T x) = 0 := by
  let f : V → F := fun y => sectionCoordinate Z i σ (φ y)
  have hlocal (y : V) (hy : y ∈ W) :
      ContMDiffAt I 𝓘(ℝ, F) ∞ (sectionCoordinate Z i σ) (φ y) :=
    ((Z.localTriv i).contMDiffAt_section_iff (hmap hy)).mp (hσ (φ y))
  have hf : ContDiffAt ℝ ∞ f x :=
    ((hlocal x hx).comp x ((hφ x hx).contMDiffAt (hW.mem_nhds hx))).contDiffAt
  have he (S : V → V) : (fun y => coordinateBundleDerivative I Z i φ σ y (S y)) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ f y (S y)) := by
    filter_upwards [hW.mem_nhds hx] with y hy
    exact coordinateBundleDerivative_eq_fderiv I Z hZ i φ σ (hmap hy)
      ((hσ (φ y)).mdifferentiableAt (by simp))
      (((hφ y hy).contMDiffAt (hW.mem_nhds hy)).mdifferentiableAt (by simp)) (S y)
  rw [(he T).fderiv_eq, (he U).fderiv_eq,
    coordinateBundleDerivative_eq_fderiv I Z hZ i φ σ (hmap hx)
      ((hσ (φ x)).mdifferentiableAt (by simp))
      (((hφ x hx).contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp))]
  exact sub_eq_zero.mpr (VectorField.fderiv_apply_lieBracket hf (by simp) hT hU).symm

end KnotHolonomy.Dots.Development.FlatCorrespondence
