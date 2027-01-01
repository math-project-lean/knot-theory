import KnotHolonomy.ContractRevision20261029.ActualEndFrameOrientation
import KnotHolonomy.ContractRevision20261029.ActualProductEndTargetInverse

/-! Fixed-chart NEW coefficients of the SAME actual scalar/selfdual inverse.
The finite formula keeps the factor one half, the actual orientation sign,
and both actual tangent and adjoint transitions. It is measurable in an
arbitrary end value and is identified pointwise with the retained physical
inverse. No Sobolev or weak-equation hypothesis is placed on that value.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualEndFixedTargetCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020
open NativeEndTranslation NativeEndParameterGeometry NativeProductEndSmoothOneForm
open NativeProductEndTangentBasis NativeProductEndAdjointFrame NativeCovariantCalculus
open NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
open KnotHolonomy.ContractRevision20261021.ActualEndFixedFiberCoordinates
open KnotHolonomy.ContractRevision20261021.ActualEndFixedTangentCoordinates
open ActualEndFrameOrientation ActualProductEndTargetInverse

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (nu : ℕ) (z₀ : Circle) (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel) (g : ASDGeometry.Metric G)

local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- Actual product-frame pair values before the same end Hilbert inverse. -/
def actualEndTargetPairValues (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) (w : RealForm) : Fin 6 → HilbertSU2 :=
  let s := actualEndFrameOrientationSign G nu z₀ side anchor q
  let a := fun i : Fin 3 => (1 / 2 : ℝ) • w i.succ
  ![a 0,a 1,a 2,s • a 0,s • a 1,s • a 2]

def actualFixedEndScalarTargetCoordinates (side : Bool)
    (a q : ASDGeometry.Complement G) (w : RealForm) :
    EuclideanSpace ℝ ((Fin 0 → Fin 4) × Fin r) :=
  WithLp.toLp 2 (fun index => actualFixedEndFiberCoordinates E J b side a q (w 0) index.2)

def actualFixedEndTwoFormTargetCoordinates (side : Bool) (anchor : physicalEndOpen G side)
    (a q : ASDGeometry.Complement G) (w : RealForm) :
    EuclideanSpace ℝ ((Fin 2 → Fin 4) × Fin r) :=
  WithLp.toLp 2 (fun index => ∑ k : Fin 6,
    (actualEndFixedTangentCoefficient G nu z₀ g side anchor a (ASDGeometry.pairFirst k) (index.1 0) q *
        actualEndFixedTangentCoefficient G nu z₀ g side anchor a (ASDGeometry.pairSecond k) (index.1 1) q -
      actualEndFixedTangentCoefficient G nu z₀ g side anchor a (ASDGeometry.pairFirst k) (index.1 1) q *
        actualEndFixedTangentCoefficient G nu z₀ g side anchor a (ASDGeometry.pairSecond k) (index.1 0) q) *
      actualFixedEndFiberCoordinates E J b side a q
        (actualEndTargetPairValues G nu z₀ side anchor q w k) index.2)

theorem actualEndTargetPairValues_measurable_on_chart
    (hnu : (nu : ℝ) ≠ 0) (side : Bool) (anchor : physicalEndOpen G side)
    (a : ASDGeometry.Complement G) (k : Fin 6) :
    Measurable (fun z : actualFixedEndChartBase E J side a × RealForm =>
      actualEndTargetPairValues G nu z₀ side anchor z.1.val z.2 k) := by
  have hs : Measurable (fun z : actualFixedEndChartBase E J side a × RealForm =>
      actualEndFrameOrientationSign G nu z₀ side anchor z.1.val) :=
    (actualEndFrameOrientationSign_measurable_on_chart G nu z₀ side anchor E J hnu a).comp
      measurable_fst
  have hw (i : Fin 4) : Measurable
      (fun z : actualFixedEndChartBase E J side a × RealForm => z.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => HilbertSU2) i).measurable.comp measurable_snd
  fin_cases k <;> simp only [actualEndTargetPairValues,Matrix.cons_val]
  · exact (hw 1).const_smul (1 / 2 : ℝ)
  · exact (hw 2).const_smul (1 / 2 : ℝ)
  · exact (hw 3).const_smul (1 / 2 : ℝ)
  · exact hs.smul ((hw 1).const_smul (1 / 2 : ℝ))
  · exact hs.smul ((hw 2).const_smul (1 / 2 : ℝ))
  · exact hs.smul ((hw 3).const_smul (1 / 2 : ℝ))

theorem actualFixedEndScalarTargetCoordinates_joint_measurable
    (side : Bool) (a : ASDGeometry.Complement G) :
    Measurable (fun z : actualFixedEndChartBase E J side a × RealForm =>
      actualFixedEndScalarTargetCoordinates G E J b side a z.1.val z.2) := by
  have hv : Measurable (fun z : actualFixedEndChartBase E J side a × RealForm =>
      (z.1,z.2 0)) := measurable_fst.prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin 4 => HilbertSU2) 0).measurable.comp measurable_snd)
  have hh := (actualFixedEndFiberCoordinates_joint_continuous E J b side a).measurable.comp hv
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply measurable_pi_lambda
  rintro ⟨index,out⟩
  exact (measurable_pi_apply out).comp hh

theorem actualFixedEndTwoFormTargetCoordinates_joint_measurable
    (hnu : (nu : ℝ) ≠ 0) (side : Bool) (anchor : physicalEndOpen G side)
    (a : ASDGeometry.Complement G) :
    Measurable (fun z : actualFixedEndChartBase E J side a × RealForm =>
      actualFixedEndTwoFormTargetCoordinates G nu z₀ E J b g side anchor a z.1.val z.2) := by
  have hC (i k : Fin 4) : Measurable
      (fun z : actualFixedEndChartBase E J side a × RealForm =>
        actualEndFixedTangentCoefficient G nu z₀ g side anchor a i k z.1.val) := by
    have hc := actualEndFixedTangentCoefficient_continuousOn G nu z₀ E J g hnu side anchor a i k
    exact ((hc.comp_continuous continuous_subtype_val
      (fun q : actualFixedEndChartBase E J side a => q.property)).comp continuous_fst).measurable
  have hF (k : Fin 6) (out : Fin r) : Measurable
      (fun z : actualFixedEndChartBase E J side a × RealForm =>
        actualFixedEndFiberCoordinates E J b side a z.1.val
          (actualEndTargetPairValues G nu z₀ side anchor z.1.val z.2 k) out) := by
    have hv : Measurable (fun z : actualFixedEndChartBase E J side a × RealForm =>
        (z.1,actualEndTargetPairValues G nu z₀ side anchor z.1.val z.2 k)) :=
      measurable_fst.prodMk (actualEndTargetPairValues_measurable_on_chart G nu z₀ E J hnu side anchor a k)
    have hh := (actualFixedEndFiberCoordinates_joint_continuous E J b side a).measurable.comp hv
    exact (measurable_pi_apply out).comp hh
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply measurable_pi_lambda
  rintro ⟨index,out⟩
  apply Finset.measurable_sum
  intro k _
  exact (((hC (ASDGeometry.pairFirst k) (index 0)).mul
      (hC (ASDGeometry.pairSecond k) (index 1))).sub
    ((hC (ASDGeometry.pairFirst k) (index 1)).mul
      (hC (ASDGeometry.pairSecond k) (index 0)))).mul (hF k out)

variable (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)

/-- The actual orthonormal product basis supplies its own coordinate formula. -/
theorem actualProductEndTangentBasis_repr_metric (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (ht : 1 < p.2.val) (v : TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp))
    (i : Fin 4) :
    (actualProductEndTangentBasis G nu z₀ side p hp D hD ht).repr v i =
      D.metric.tensor (ASDGeometry.endPoint G side p hp)
        (actualProductEndFrame G nu z₀ side p hp i) v := by
  let bt := actualProductEndTangentBasis G nu z₀ side p hp D hD ht
  have he := congrArg (fun x : TangentSpace (𝓡 4) (ASDGeometry.endPoint G side p hp) =>
      D.metric.tensor (ASDGeometry.endPoint G side p hp) (bt i) x) (bt.sum_repr v)
  have hpair (j : Fin 4) : D.metric.tensor (ASDGeometry.endPoint G side p hp) (bt i) (bt j) =
      if i = j then 1 else 0 := by
    simp only [bt,actualProductEndTangentBasis_apply]
    exact actualProductEndFrame_metric G nu z₀ side p hp D hD ht i j
  rw [← actualProductEndTangentBasis_apply G nu z₀ side p hp D hD ht i]
  calc
    bt.repr v i = ∑ j : Fin 4,
        bt.repr v j * D.metric.tensor (ASDGeometry.endPoint G side p hp) (bt i) (bt j) := by
      simp only [hpair,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    _ = _ := by simpa only [map_sum,map_smul,smul_eq_mul] using he

/-- Exact original color values for all six original ordered pairs. -/
theorem actualEndTargetPairValues_atPoint (side : Bool) (anchor : physicalEndOpen G side)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime)
    (w : RealForm) (k : Fin 6) :
    let hp := (nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property
    (nativeProductEndHilbertFrame E side (p.1.val,p.2) hp).symm
      (actualEndTargetPairValues G nu z₀ side anchor (nativeProductEndPoint G side p) w k) =
        actualProductEndSelfDualPairValues G nu z₀ side (p.1.val,p.2) hp E w k := by
  dsimp only
  simp only [actualEndTargetPairValues,actualEndFrameOrientationSign_atPoint]
  fin_cases k <;> simp [actualProductEndSelfDualPairValues,map_smul]

/-- Scalar part of the same physical target inverse in the fixed NEW chart. -/
theorem actualFixedEndScalarTargetCoordinates_reconstruct
    (side : Bool) (a : ASDGeometry.Complement G)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      ASDGeometry.endPoint G side p hp ∈
        nativeTensorChartBase (n := 4) AdjointModel (V := Fiber E) a)
    (w : RealForm) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    actualFixedEndScalarTargetCoordinates G E J b side a (ASDGeometry.endPoint G side p hp) w =
      WithLp.toLp 2 (fun index : (Fin 0 → Fin 4) × Fin r =>
        normalizedFiberCoefficient
          (fixedFiberBasis AdjointModel b a (ASDGeometry.endPoint G side p hp) ha)
          ((nativeProductEndHilbertFrame E side p hp).symm (w 0)) index.2) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  apply PiLp.ext
  rintro ⟨index,out⟩
  exact congrFun (actualFixedEndFiberCoordinates_reconstruct E J b side a p hp ha (w 0)) out

/-- The complete alternating inverse, not only its electric components,
has precisely the displayed fixed-chart coefficient function. -/
theorem actualFixedEndTwoFormTargetCoordinates_reconstruct
    (side : Bool) (anchor : physicalEndOpen G side) (a : ASDGeometry.Complement G)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime)
    (ht : 1 < p.2.val)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      nativeProductEndPoint G side p ∈
        nativeTensorChartBase (n := 4) AdjointModel (V := Fiber E) a)
    (w : RealForm) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let hp := (nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property
    let q := nativeProductEndPoint G side p
    let F := actualProductEndSelfDualFromElectric G nu z₀ side (p.1.val,p.2) hp E D hD ht w
    actualFixedEndTwoFormTargetCoordinates G nu z₀ E J b D.metric side anchor a q w =
      normalizedTensorCoefficient D.metric q (fixedTangentBasis AdjointModel a q ha)
        (fixedFiberBasis AdjointModel b a q ha) F.toContinuousMultilinearMap := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : ∀ x : ASDGeometry.Complement G, NormedAddCommGroup (TangentSpace (𝓡 4) x) :=
    fun _ => inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : ∀ x : ASDGeometry.Complement G, NormedSpace ℝ (TangentSpace (𝓡 4) x) :=
    fun _ => inferInstanceAs (NormedSpace ℝ (Model 4))
  dsimp only
  let hp := (nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint G side p
  let bt := actualProductEndTangentBasis G nu z₀ side (p.1.val,p.2) hp D hD ht
  let bf := fixedFiberBasis AdjointModel b a q ha
  apply PiLp.ext
  rintro ⟨index,out⟩
  let v := fun j : Fin 2 => normalizedTangentFrame D.metric q
    (fixedTangentBasis AdjointModel a q ha) (index j)
  have hC (i : Fin 4) (j : Fin 2) :
      actualEndFixedTangentCoefficient G nu z₀ D.metric side anchor a i (index j) q =
        bt.repr (v j) i := by
    rw [actualProductEndTangentBasis_repr_metric]
    exact (actualEndFixedTangentCoefficient_eq_pair G nu z₀ E J D.metric
      side anchor a q ha i (index j)).trans
        (congrArg (fun X => D.metric.tensor q X (v j))
          (actualEndFrameField_atPoint G nu z₀ side anchor p i))
  simp only [actualFixedEndTwoFormTargetCoordinates,normalizedTensorCoefficient,PiLp.toLp_apply]
  change _ = normalizedFiberCoefficientLinear bf
    (actualBasisTwoForm bt (actualProductEndSelfDualPairValues G nu z₀ side (p.1.val,p.2) hp E w) v) out
  simp only [actualBasisTwoForm,ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smulRight_apply,realCovectorWedge_apply,map_sum,map_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [hC,hC,hC,hC]
  refine congrArg₂ (fun c d : ℝ => c*d) ?_ ?_
  · change (bt.repr (v 0)) (ASDGeometry.pairFirst k) * (bt.repr (v 1)) (ASDGeometry.pairSecond k) -
      (bt.repr (v 1)) (ASDGeometry.pairFirst k) * (bt.repr (v 0)) (ASDGeometry.pairSecond k) =
      (bt.repr (v 0)) (ASDGeometry.pairFirst k) * (bt.repr (v 1)) (ASDGeometry.pairSecond k) -
      (bt.repr (v 0)) (ASDGeometry.pairSecond k) * (bt.repr (v 1)) (ASDGeometry.pairFirst k)
    ring
  · have hf := congrFun (actualFixedEndFiberCoordinates_reconstruct E J b side a
      (p.1.val,p.2) hp ha
      (actualEndTargetPairValues G nu z₀ side anchor q w k)) out
    rw [actualEndTargetPairValues_atPoint] at hf
    exact hf

#print axioms actualFixedEndScalarTargetCoordinates_joint_measurable
#print axioms actualFixedEndTwoFormTargetCoordinates_joint_measurable
#print axioms actualFixedEndScalarTargetCoordinates_reconstruct
#print axioms actualFixedEndTwoFormTargetCoordinates_reconstruct
end KnotHolonomy.ContractRevision20261029.ActualEndFixedTargetCoordinates
end
