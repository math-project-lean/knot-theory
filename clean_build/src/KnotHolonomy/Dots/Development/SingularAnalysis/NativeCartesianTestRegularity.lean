import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCartesianRowsLinearity
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCartesianRowsGerm
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCoveredMeasure

/-! Genuine smoothness, support and L2 membership of actual Cartesian test
outputs, needed before finite averaging is used in a weak integral identity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace ENNReal Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace LieRing.ofAssociativeRing nativeSU2Module

/-- Actual native source rows of a smooth connection and smooth coefficient
field are genuinely smooth, through the actual tangent evaluation and bracket. -/
theorem nativeCartesianRows_contMDiff (K : Representative)
    (C : TangentMatrixForm sourceModel (M := nativeTubeSourceOpen K)) (hC : ∀ p v, C p v ∈ su2)
    (hreg : ContMDiff sourceModel.tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle sourceModel (nativeTubeSourceOpen K) => C z.proj z.2))
    (F : nativeTubeSourceOpen K → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) :
    ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ (nativeCartesianRows K C hC F) := by
  have hf (j : Fin 4) : ContMDiff sourceModel 𝓘(ℝ,HilbertSU2) ∞ (fun x => F x j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => HilbertSU2) j).contDiff.contMDiff.comp hF
  have hd (i : Fin 3) (j : Fin 4) : ContMDiff sourceModel 𝓘(ℝ,HilbertSU2) ∞
      (fun x => hilbertNativeAdjointConnection sourceModel C hC (fun y => F y j) x
        (nativeTubeCartesianFrame K x i)) := by
    have hc := (tangentFormToSU2_evaluation_contMDiff sourceModel C hC hreg).comp
      (nativeTubeCartesianFrame_contMDiff K i)
    have hb := toActual.symm.contDiff.contMDiff.comp
      ((su2BracketCLM.contDiff.comp_contMDiff hc).clm_apply (toActual.contDiff.contMDiff.comp (hf j)))
    have hv := (mvfderiv_evaluation_contMDiff sourceModel (fun y => F y j) (hf j)).comp
      (nativeTubeCartesianFrame_contMDiff K i)
    simp only [hilbertNativeAdjointConnection_apply]
    apply hv.add
    simpa only [Function.comp_def,adjoint_apply,su2BracketCLM_apply] using hb
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => HilbertSU2)).symm.contDiff.contMDiff.comp
  apply contMDiff_pi_space.mpr
  intro j
  fin_cases j
  · exact ((hd 0 1).add (hd 1 2)).add (hd 2 3)
  · exact (hd 0 0).neg.add ((hd 1 3).sub (hd 2 2))
  · exact (hd 1 0).neg.add ((hd 2 1).sub (hd 0 3))
  · exact (hd 2 0).neg.add ((hd 0 2).sub (hd 1 1))

/-- Literal source germ locality proves actual output support preservation. -/
theorem nativeCartesianRows_tsupport (K : Representative)
    (C : TangentMatrixForm sourceModel (M := nativeTubeSourceOpen K)) (hC : ∀ p v, C p v ∈ su2)
    (F : nativeTubeSourceOpen K → RealForm) :
    tsupport (nativeCartesianRows K C hC F) ⊆ tsupport F := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have he := nativeCartesianRows_congr_germ K C hC F 0 x (notMem_tsupport_iff_eventuallyEq.mp hn)
  have hz := congrFun (nativeCartesianRows_zero K C hC) x
  exact hx (he.trans hz)

theorem nativeCartesianRows_hasCompactSupport (K : Representative)
    (C : TangentMatrixForm sourceModel (M := nativeTubeSourceOpen K)) (hC : ∀ p v, C p v ∈ su2)
    (F : nativeTubeSourceOpen K → RealForm) (hF : HasCompactSupport F) :
    HasCompactSupport (nativeCartesianRows K C hC F) :=
  HasCompactSupport.of_support_subset_isCompact hF
    ((subset_tsupport _).trans (nativeCartesianRows_tsupport K C hC F))

/-- Every true smooth compact source test has an actual value L2 class. -/
theorem regularSourceCompactTest_memLp (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K)
    (F : nativeTubeSourceOpen K → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F)
    (hc : HasCompactSupport F) : MemLp F 2 (regularOpenSourceMeasure K R) := by
  let := regularOpenSourceMeasure_isFinite K hR
  exact hF.continuous.memLp_of_hasCompactSupport hc

/-- Actual original-A covered/gauged test output is L2, with smoothness and
compact support proved rather than supplied as an extra test condition. -/
theorem nativeRegularCartesianTest_output_memLp (K : Representative) (n ell : ℕ)
    {R : ℝ} (hR : R ≤ innerRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (F : nativeTubeSourceOpen K → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F)
    (hc : HasCompactSupport F) :
    MemLp (nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA) F)
      2 (regularOpenSourceMeasure K R) := by
  apply regularSourceCompactTest_memLp K hR
  · apply nativeCartesianRows_contMDiff K _ _ _ F hF
    exact manifoldGaugeTransform_contMDiff sourceModel (nativeTubeCoveredMatrix K n A)
      (nativeRegularGauge K ell) (nativeTubeCoveredMatrix_contMDiff K n A hreg)
      (nativeRegularGauge_contMDiff K ell)
  · exact nativeCartesianRows_hasCompactSupport K _ _ F hc

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
