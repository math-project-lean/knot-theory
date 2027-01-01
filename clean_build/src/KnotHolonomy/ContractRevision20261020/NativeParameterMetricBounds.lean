import KnotHolonomy.ContractRevision20261020.NativeParameterScalarGradient
import KnotHolonomy.ContractRevision20261020.NativeChristoffelSmoothness
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-!
Geometric constants are chosen before any tensor or scalar section. The
actual pullback metric is continuous on a genuine smooth parameter domain,
and compact sets therefore have finite trace and density bounds. The SAME
constants apply to every outward translated end chart by the exact metric
identity. Positivity is derived from the original metric and the actual
parameter differential, never assumed as a volume comparison law.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261020.NativeParameterMetricBounds
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open NativeCovariantCalculus NativeMetricCoordinates NativeRiemannianParameterGram
open NativeEndReferenceCalculus NativeEndTranslationMeasure
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

def actualParameterBilinear (g : ASDGeometry.Metric G)
    (f : Model 4 → ASDGeometry.Complement G) (z : Model 4) :
    LinearMap.BilinForm ℝ (Model 4) :=
  LinearMap.mk₂ ℝ (fun v w => g.tensor (f z)
    (actualParameterTangent G f z v) (actualParameterTangent G f z w))
    (by intro v w x; simp only [map_add,ContinuousLinearMap.add_apply])
    (by intro c v w; simp only [map_smul,ContinuousLinearMap.smul_apply])
    (by intro v w x; simp only [map_add])
    (by intro c v w; simp only [map_smul])

/-- Positivity comes from the original positive metric and injectivity
of the same actual parameter differential. -/
theorem actualParameterGram_posDef (g : ASDGeometry.Metric G)
    (f : Model 4 → ASDGeometry.Complement G) (z : Model 4)
    (hf : Function.Injective (actualParameterTangent G f z)) :
    (actualParameterGram G g f z).PosDef := by
  have hs : (actualParameterBilinear G g f z).IsSymm := by
    apply LinearMap.BilinForm.isSymm_def.mpr
    intro v w
    exact g.symmetric (f z) _ _
  have hp : (actualParameterBilinear G g f z).toQuadraticMap.PosDef := by
    intro v hv
    exact g.positive (f z) _ (fun h => hv (hf (h.trans (map_zero _).symm)))
  have h := ((actualParameterBilinear G g f z).posDef_toQuadraticMap_iff_matrix
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis hs).mp hp
  have he : (actualParameterBilinear G g f z).toMatrix
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis = actualParameterGram G g f z := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  rwa [he] at h

/-- Continuity of the true parameter Gram matrix follows from one local
fixed chart at a time. No point-dependent preferred-chart selector is
assumed to be continuous. -/
theorem actualParameterGram_coefficient_continuousOn (g : ASDGeometry.Metric G)
    (f : Model 4 → ASDGeometry.Complement G) (U : Set (Model 4)) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ f U) (i j : Fin 4) :
    ContinuousOn (fun z => actualParameterGram G g f z i j) U := by
  intro z hz
  let a := f z
  let e := extChartAt (𝓡 4) a
  let W := U ∩ f ⁻¹' e.source
  have hW : IsOpen W := hf.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source a)
  have hzW : z ∈ W := ⟨hz,mem_extChartAt_source a⟩
  have hfc : ContDiffOn ℝ ∞ (e ∘ f) W := by
    intro w hw
    have he : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ e (f w) :=
      contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source,Set.mem_preimage] using hw.2)
    exact ((he.comp w ((hf w hw.1).contMDiffAt (hU.mem_nhds hw.1))).contDiffAt).contDiffWithinAt
  have hdf : ContinuousOn (fderiv ℝ (e ∘ f)) W :=
    hfc.continuousOn_fderiv_of_isOpen hW (by simp)
  have hC (r s : Fin 4) :
      ContinuousOn (fun w => actualParameterCoordinateMatrix G a f w r s) W := by
    have h := (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ r)).continuous.comp_continuousOn
      (hdf.clm_apply (continuousOn_const : ContinuousOn
        (fun _ : Model 4 => EuclideanSpace.basisFun (Fin 4) ℝ s) W))
    simpa only [Function.comp_def,innerSL_apply_apply,EuclideanSpace.basisFun_inner,
      actualParameterCoordinateMatrix_apply,e] using h
  have hmetric (r s : Fin 4) :
      ContinuousOn (fun w => ASDGeometry.chartMetricGram G g a (e (f w)) r s) W := by
    exact (g.coefficients_smooth a r s).continuousOn.comp hfc.continuousOn
      (fun w hw => e.map_source hw.2)
  have hR : ContinuousOn (fun w =>
      ((actualParameterCoordinateMatrix G a f w).transpose *
        ASDGeometry.chartMetricGram G g a (e (f w)) *
          actualParameterCoordinateMatrix G a f w) i j) W := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    apply continuousOn_finsetSum
    intro r _
    apply continuousOn_finsetSum
    intro s _
    exact ((hC s i).mul (hmetric s r)).mul (hC r j)
  have hEq : (fun w => actualParameterGram G g f w i j) =ᶠ[𝓝 z]
      (fun w => ((actualParameterCoordinateMatrix G a f w).transpose *
        ASDGeometry.chartMetricGram G g a (e (f w)) *
          actualParameterCoordinateMatrix G a f w) i j) := by
    filter_upwards [hW.mem_nhds hzW] with w hw
    rw [actualParameterGram_congruence G g a f w
      (((hf w hw.1).contMDiffAt (hU.mem_nhds hw.1)).mdifferentiableAt (by simp)) hw.2]
  exact ((hR.continuousAt (hW.mem_nhds hzW)).congr_of_eventuallyEq hEq).continuousWithinAt

theorem actualParameterGram_continuousOn (g : ASDGeometry.Metric G)
    (f : Model 4 → ASDGeometry.Complement G) (U : Set (Model 4)) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ f U) :
    ContinuousOn (actualParameterGram G g f) U := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  exact actualParameterGram_coefficient_continuousOn G g f U hU hf i j

theorem actualParameterDensity_continuousOn (g : ASDGeometry.Metric G)
    (f : Model 4 → ASDGeometry.Complement G) (U : Set (Model 4)) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ f U) :
    ContinuousOn (fun z => Real.sqrt (actualParameterGram G g f z).det) U := by
  have hdet : Continuous (fun A : Matrix (Fin 4) (Fin 4) ℝ => A.det) := continuous_id.matrix_det
  exact Real.continuous_sqrt.comp_continuousOn
    (hdet.comp_continuousOn (actualParameterGram_continuousOn G g f U hU hf))

/-- One finite upper trace bound is selected from the actual compact
coordinate patch before a section or a translation is supplied. -/
theorem actualParameterTrace_compact_bound (g : ASDGeometry.Metric G)
    (f : Model 4 → ASDGeometry.Complement G) (U : Set (Model 4)) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ f U)
    (Q : Set (Model 4)) (hQ : IsCompact Q) (hQU : Q ⊆ U) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ Q, (∑ j : Fin 4, actualParameterGram G g f z j j) ≤ B := by
  have htrace : ContinuousOn (fun z => ∑ j : Fin 4, actualParameterGram G g f z j j) Q := by
    apply continuousOn_finsetSum
    intro j _
    exact (actualParameterGram_coefficient_continuousOn G g f U hU hf j j).mono hQU
  obtain ⟨B,hB⟩ := hQ.bddAbove_image htrace
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro z hz
  exact (hB (mem_image_of_mem _ hz)).trans (le_max_right _ _)

/-- The same compact patch has a strictly positive density lower bound
when its actual parameter differential is injective there. -/
theorem actualParameterDensity_compact_lower_bound (g : ASDGeometry.Metric G)
    (f : Model 4 → ASDGeometry.Complement G) (U : Set (Model 4)) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ f U)
    (Q : Set (Model 4)) (hQ : IsCompact Q) (hQU : Q ⊆ U)
    (hinj : ∀ z ∈ Q, Function.Injective (actualParameterTangent G f z)) :
    ∃ b : ℝ, 0 < b ∧ ∀ z ∈ Q, b ≤ Real.sqrt (actualParameterGram G g f z).det := by
  by_cases hne : Q.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hQ.exists_isMinOn hne
      ((actualParameterDensity_continuousOn G g f U hU hf).mono hQU)
    refine ⟨Real.sqrt (actualParameterGram G g f z).det,
      Real.sqrt_pos.mpr (actualParameterGram_posDef G g f z (hinj z hz)).det_pos,?_⟩
    intro w hw
    exact (isMinOn_iff.mp hmin) w hw
  · exact ⟨1,zero_lt_one,fun z hz => (hne ⟨z,hz⟩).elim⟩

/-- A single baseline metric trace constant works on every actual
translated end patch and is fixed before the scalar or tensor field. -/
theorem nativeTranslatedEndChart_uniform_trace_bound
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (side : Bool) (anchor : endSource (G := G) side)
    (e : OpenPartialHomeomorph (Model 4) (endSource (G := G) side))
    (he : ContMDiffOn 𝓘(ℝ,Model 4) Completion.ambientEndModel ∞ e e.source)
    (Q : Set (Model 4)) (hQ : IsCompact Q) (hQe : Q ⊆ e.source)
    (ht : ∀ z ∈ Q, 1 < (e z).val.2.val) :
    ∃ B : ℝ, 0 < B ∧ ∀ (c : ℝ) (hc : 0 ≤ c) (z : Model 4), z ∈ Q →
      (∑ j : Fin 4,
        actualParameterGram G D.metric (nativeTranslatedEndChart G side c hc anchor e) z j j) ≤ B := by
  let f := nativeTranslatedEndChart G side 0 (by rfl) anchor e
  have hQf : Q ⊆ f.source := by simpa only [f,nativeTranslatedEndChart_source] using hQe
  obtain ⟨B,hB,hbound⟩ := actualParameterTrace_compact_bound G D.metric f f.source f.open_source
    (nativeTranslatedEndChart_contMDiffOn G side 0 (by rfl) anchor e he) Q hQ hQf
  refine ⟨B,hB,?_⟩
  intro c hc z hz
  rw [nativeTranslatedEndChart_gram_eq G nu D hD side c 0 hc (by rfl) anchor e he z
    (hQe hz) (ht z hz)]
  exact hbound z hz

end KnotHolonomy.ContractRevision20261020.NativeParameterMetricBounds
