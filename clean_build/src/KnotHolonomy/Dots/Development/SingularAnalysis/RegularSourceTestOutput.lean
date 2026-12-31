import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceCutoffL2
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceRows

/-! Genuine full-source regular operator test outputs: smoothness, support and
L2 membership on the actual regular measure, including the normal axis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace ENNReal Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection GaugeGeometry SU2HilbertTrace SU2OneForm
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- Actual full-source C-infinity of the regular beta-H operator on smooth tests. -/
theorem regularSourceRows_contMDiff (K : Representative)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) :
    ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ (regularSourceRows K beta F) :=
  contMDiffOn_univ.mp (regularSourceRows_contMDiffOn K beta hbeta Set.univ isOpen_univ F hF.contMDiffOn)

theorem regularSourceRows_zero (K : Representative)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) : regularSourceRows K beta 0 = 0 := by
  funext x
  ext j
  fin_cases j <;> simp [regularSourceRows,regularSourceDerivative,cartesianRowVector,
    hilbertNativeAdjointConnection_apply,mvfderiv_const]

/-- Actual equality of source germs identifies the genuine regular derivative rows. -/
theorem regularSourceRows_congr_germ (K : Representative)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (F G : Source → RealForm) (x : Source) (he : F =ᶠ[𝓝 x] G) :
    regularSourceRows K beta F x = regularSourceRows K beta G x := by
  rw [regularSourceRows,regularSourceRows]
  congr 1
  funext i j
  have hj : (fun y => F y j) =ᶠ[𝓝 x] (fun y => G y j) :=
    he.mono fun y hy => congrArg (fun v : RealForm => v j) hy
  have hd : mvfderiv sourceModel (fun y => F y j) x = mvfderiv sourceModel (fun y => G y j) x := by
    unfold mvfderiv
    rw [hj.mfderiv_eq]
    ext v
    rfl
  rw [regularSourceDerivative,regularSourceDerivative,hilbertNativeAdjointConnection_apply,
    hilbertNativeAdjointConnection_apply,hd,hj.eq_of_nhds]

theorem regularSourceRows_tsupport (K : Representative)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (F : Source → RealForm) :
    tsupport (regularSourceRows K beta F) ⊆ tsupport F := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  exact hx ((regularSourceRows_congr_germ K beta F 0 x (notMem_tsupport_iff_eventuallyEq.mp hn)).trans
    (congrFun (regularSourceRows_zero K beta) x))

theorem regularSourceRows_hasCompactSupport (K : Representative)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (F : Source → RealForm) (hc : HasCompactSupport F) :
    HasCompactSupport (regularSourceRows K beta F) :=
  HasCompactSupport.of_support_subset_isCompact hc ((subset_tsupport _).trans (regularSourceRows_tsupport K beta F))

/-- Actual whole-source compact test values are L2 in the declared regular volume. -/
theorem regularWholeSourceCompactTest_memLp (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K)
    (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (hc : HasCompactSupport F) :
    MemLp F 2 (regularTubeSourceMeasure K R) := by
  let := regularTubeSourceMeasure_isFinite K hR
  exact hF.continuous.memLp_of_hasCompactSupport hc

/-- The genuine regular full-source output is L2 from actual smoothness and
locality, without an assumed output-integrability condition. -/
theorem regularSourceRows_memLp (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (hc : HasCompactSupport F) :
    MemLp (regularSourceRows K beta F) 2 (regularTubeSourceMeasure K R) :=
  regularWholeSourceCompactTest_memLp K hR _ (regularSourceRows_contMDiff K beta hbeta F hF)
    (regularSourceRows_hasCompactSupport K beta F hc)

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
