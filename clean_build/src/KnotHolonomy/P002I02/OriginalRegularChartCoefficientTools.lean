import KnotHolonomy.P002I02.OriginalRegularConstantFrame
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! Pull the fixed-frame coefficient back through an actual smooth chart.
Both its derivative readback and its smoothness are derived here. The later
same-original specialization supplies all local hypotheses from `S`. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  (cov : CovariantDerivative I F V)
  (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [MemTrivializationAtlas e]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (φ : X → M)

def regularChartTangent (x : X) : X →L[ℝ] TangentSpace I (φ x) :=
  (mfderiv 𝓘(ℝ, X) I φ x).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ F]

def regularChartCoefficient (x : X) : X →L[ℝ] F →L[ℝ] F :=
  IsBilinearMap.toContinuousBilinearMap
    (f := fun v w => regularFrameCoefficient I cov e (φ x) w (regularChartTangent I φ x v))
    { add_left := by intros; simp
      smul_left := by intros; simp
      add_right := by intros; simp
      smul_right := by intros; simp }

theorem regularChartCoefficient_apply (x v : X) (w : F) :
    regularChartCoefficient I cov e φ x v w =
      regularFrameCoefficient I cov e (φ x) w (regularChartTangent I φ x v) := rfl

theorem regularChartCoefficient_readback
    {σ : ∀ y, V y} {x : X} (hx : φ x ∈ e.baseSet)
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) (φ x))
    (hφ : MDifferentiableAt 𝓘(ℝ, X) I φ x) (v : X) :
    fderiv ℝ (regularFrameReadout e σ ∘ φ) x v +
      regularChartCoefficient I cov e φ x v (regularFrameReadout e σ (φ x)) =
      e.continuousLinearMapAt ℝ (φ x) (cov σ (φ x) (regularChartTangent I φ x v)) := by
  have hc := mvfderiv_comp x (regularFrameReadout_mdifferentiableAt I e hx hσ) hφ
  have he := congrArg
    (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) hc
  rw [mvfderiv_eq_fderiv] at he
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at he
  rw [he, regularChartCoefficient_apply]
  exact regularFrameCoefficient_readback I cov e hx hσ (regularChartTangent I φ x v)

variable [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I]

omit [FiniteDimensional ℝ X] in
theorem regularChartTangent_smoothOn
    {U : Set X} (hU : IsOpen U) (hφ : ContMDiffOn 𝓘(ℝ, X) I ∞ φ U) (v : X) :
    ContMDiffOn 𝓘(ℝ, X) I.tangent ∞
      (fun x => (⟨φ x, regularChartTangent I φ x v⟩ : TangentBundle I M)) U := by
  have hv : ContMDiff 𝓘(ℝ, X) (𝓘(ℝ, X)).tangent ∞
      (fun x => (⟨x, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v⟩ :
        TangentBundle 𝓘(ℝ, X) X)) := by
    apply contMDiff_vectorSpace_iff_contDiff.mpr
    exact contDiff_const
  have ht := (hφ.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn).comp
    hv.contMDiffOn (fun x hx => hx)
  apply ht.congr
  intro x hx
  change (⟨φ x, _⟩ : TangentBundle I M) = ⟨φ x, _⟩
  congr 1
  exact congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v))
    (mfderivWithin_of_isOpen (I := 𝓘(ℝ, X)) (I' := I) (f := φ) hU hx).symm

/-- Smoothness of chart coefficients follows from smoothness of the given
local covariant derivative on constant original frame sections. -/
theorem regularChartCoefficient_smoothOn
    (hcov : ContMDiffCovariantDerivativeOn (F := F) ∞ cov.toFun e.baseSet)
    {U : Set X} (hU : IsOpen U) (hφ : ContMDiffOn 𝓘(ℝ, X) I ∞ φ U)
    (hφU : MapsTo φ U e.baseSet) :
    ContDiffOn ℝ ∞ (regularChartCoefficient I cov e φ) U := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  have hD : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun y => (⟨y, cov (regularFrameConstantSection e w) y⟩ :
        TotalSpace (E →L[ℝ] F) (fun y => TangentSpace I y →L[ℝ] V y))) e.baseSet :=
    hcov.contMDiff (by simpa using regularFrameConstantSection_smoothOn I e (n := ∞) w)
  have hβ := (hD.comp hφ hφU).clm_bundle_apply (regularChartTangent_smoothOn I φ hU hφ v)
  have hcoords := ((e.contMDiffOn_iff (fun x hx => e.mem_source.mpr (hφU hx))).mp hβ).2
  apply hcoords.contDiffOn.congr
  intro x hx
  rw [regularChartCoefficient_apply,
    regularFrameCoefficient_eq_constantSection I e cov w (hφU hx)]
  exact e.continuousLinearMapAt_apply_of_mem ℝ (hφU hx) _

#print axioms regularChartTangent
#print axioms regularChartCoefficient
#print axioms regularChartCoefficient_apply
#print axioms regularChartCoefficient_readback
#print axioms regularChartTangent_smoothOn
#print axioms regularChartCoefficient_smoothOn

end KnotHolonomy.P002I02
