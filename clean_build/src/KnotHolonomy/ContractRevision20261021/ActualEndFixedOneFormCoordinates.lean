import KnotHolonomy.ContractRevision20261021.ActualEndFixedTangentCoordinates
import KnotHolonomy.ContractRevision20261021.ActualProductEndOneFormReadout

/-!
SOURCE ONLY. Finite reconstruction of the SAME actual one-form from its
four original end Hilbert coordinates. On every fixed joint chart the
new metric-normalized coefficient is continuous in (point,end value),
and hence AE strongly measurable for every AE measurable end value.

The tangent transition and fiber inverse are the actual ones proved in
the two preceding source modules. No weak derivative, H1 admission,
Realizes conclusion, or preferred-selector regularity is assumed.
Countable Borel selection and the actual physical product measure are
separate steps; this file does not identify completed Sobolev carriers.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261021.ActualEndFixedOneFormCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open SU2HilbertTrace SU2OneForm
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply
open NativeEndParameterGeometry NativeProductEndSmoothOneForm NativeProductEndTangentBasis
open NativeEndTranslation
open NativeProductEndAdjointFrame NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
open KnotHolonomy.ContractRevision20261021.ActualEndFixedFiberCoordinates
open KnotHolonomy.ContractRevision20261021.ActualEndFixedTangentCoordinates
open KnotHolonomy.ContractRevision20261021.ActualProductEndOneFormReadout

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (nu : ℕ) (z₀ : Circle) (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel) (g : ASDGeometry.Metric G)


/-- Same-frame finite formula, in the actual rank-one NEW coefficient space. -/
def actualFixedEndOneFormCoordinates (side : Bool) (anchor : physicalEndOpen G side)
    (a q : ASDGeometry.Complement G) (w : RealForm) :
    EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin r) :=
  WithLp.toLp 2 (fun index => ∑ i : Fin 4,
    actualEndFixedTangentCoefficient G nu z₀ g side anchor a i (index.1 0) q *
      actualFixedEndFiberCoordinates E J b side a q (w i) index.2)

theorem actualFixedEndOneFormCoordinates_joint_continuous (hnu : (nu : ℝ) ≠ 0)
    (side : Bool) (anchor : physicalEndOpen G side) (a : ASDGeometry.Complement G) :
    Continuous (fun z : (actualFixedEndChartBase E J side a) × RealForm =>
      actualFixedEndOneFormCoordinates G nu z₀ E J b g side anchor a z.1.val z.2) := by
  have hC (i k : Fin 4) : Continuous
      (fun z : (actualFixedEndChartBase E J side a) × RealForm =>
        actualEndFixedTangentCoefficient G nu z₀ g side anchor a i k z.1.val) := by
    have hc := actualEndFixedTangentCoefficient_continuousOn
      G nu z₀ E J g hnu side anchor a i k
    exact (hc.comp_continuous continuous_subtype_val
      (fun q : actualFixedEndChartBase E J side a => q.property)).comp continuous_fst
  have hF (i : Fin 4) (out : Fin r) : Continuous
      (fun z : (actualFixedEndChartBase E J side a) × RealForm =>
        actualFixedEndFiberCoordinates E J b side a z.1.val (z.2 i) out) := by
    have hvalue (j : Fin r) : Continuous
        (fun z : (actualFixedEndChartBase E J side a) × RealForm =>
          actualFixedFiberEndValue E J side a z.1.val (b j)) :=
      ((actualFixedFiberEndValue_continuousOn E J side a (b j)).comp_continuous
        continuous_subtype_val (fun q => q.property)).comp continuous_fst
    have hi : Continuous (fun z : (actualFixedEndChartBase E J side a) × RealForm => z.2 i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4 => HilbertSU2) i).comp continuous_snd
    unfold actualFixedEndFiberCoordinates Matrix.mulVec dotProduct
    apply continuous_finsetSum
    intro j _
    apply continuous_const.mul
    apply continuous_finsetSum
    intro k _
    exact continuous_const.mul ((hvalue k).inner hi)
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  rintro ⟨index,out⟩
  apply continuous_finsetSum
  intro i _
  exact (hC i (index 0)).mul (hF i out)

local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- Actual NEW coefficient measurability, without a weak-derivative premise
on the SAME original Hilbert-valued end unknown. -/
theorem actualFixedEndOneFormCoordinates_aestronglyMeasurable
    (hnu : (nu : ℝ) ≠ 0) (side : Bool) (anchor : physicalEndOpen G side)
    (a : ASDGeometry.Complement G) (mu : Measure (actualFixedEndChartBase E J side a))
    (w : actualFixedEndChartBase E J side a → RealForm)
    (hw : AEStronglyMeasurable w mu) :
    AEStronglyMeasurable (fun q =>
      actualFixedEndOneFormCoordinates G nu z₀ E J b g side anchor a q.val (w q)) mu := by
  have hp : AEMeasurable (fun q : actualFixedEndChartBase E J side a => (q,w q)) mu :=
    aemeasurable_id.prodMk hw.aemeasurable
  have hc := actualFixedEndOneFormCoordinates_joint_continuous G nu z₀ E J b g hnu side anchor a
  exact (hc.measurable.comp_aemeasurable hp).aestronglyMeasurable

variable (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)

/-- Literal actual reconstruction identity. Orthonormality is supplied by
the original MetricConditions at t>1, not assumed for a substitute frame. -/
theorem actualFixedEndOneFormCoordinates_reconstruct
    (side : Bool) (anchor : physicalEndOpen G side)
    (a : ASDGeometry.Complement G)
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
    let L := actualOneFormReconstruct G nu z₀ side (p.1.val,p.2) hp E D hD ht w
    actualFixedEndOneFormCoordinates G nu z₀ E J b D.metric side anchor a q w =
      WithLp.toLp 2 (fun index : (Fin 1 → Fin 4) × Fin r =>
        normalizedFiberCoefficient (fixedFiberBasis AdjointModel b a q ha)
          (L (normalizedTangentFrame D.metric q
            (fixedTangentBasis AdjointModel a q ha) (index.1 0))) index.2) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  let hp := (nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint G side p
  let bt := actualProductEndTangentBasis G nu z₀ side (p.1.val,p.2) hp D hD ht
  let bf := fixedFiberBasis AdjointModel b a q ha
  let H := nativeProductEndHilbertFrame E side (p.1.val,p.2) hp
  let L := actualOneFormReconstruct G nu z₀ side (p.1.val,p.2) hp E D hD ht w
  have hrepr (v : TangentSpace (𝓡 4) q) (i : Fin 4) :
      bt.repr v i = D.metric.tensor q (bt i) v := by
    have he := congrArg (fun x : TangentSpace (𝓡 4) q => D.metric.tensor q (bt i) x)
      (bt.sum_repr v)
    have hpair (j : Fin 4) : D.metric.tensor q (bt i) (bt j) = if i = j then 1 else 0 := by
      simp only [bt,actualProductEndTangentBasis_apply]
      exact actualProductEndFrame_metric G nu z₀ side (p.1.val,p.2) hp D hD ht i j
    calc
      bt.repr v i = ∑ j : Fin 4, bt.repr v j * D.metric.tensor q (bt i) (bt j) := by
        simp only [hpair,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
          Finset.mem_univ,ite_true]
      _ = D.metric.tensor q (bt i) v := by
        simpa only [map_sum,map_smul,smul_eq_mul] using he
  have hL (v : TangentSpace (𝓡 4) q) :
      L v = ∑ i : Fin 4, D.metric.tensor q (bt i) v • H.symm (w i) := by
    calc
      L v = L (∑ i : Fin 4, bt.repr v i • bt i) := congrArg L (bt.sum_repr v).symm
      _ = ∑ i : Fin 4, D.metric.tensor q (bt i) v • H.symm (w i) := by
        simp only [map_sum,map_smul,hrepr,bt,actualProductEndTangentBasis_apply]
        simp only [L,H,actualOneFormReconstruct_atFrame]
  apply PiLp.ext
  rintro ⟨index,out⟩
  let v := normalizedTangentFrame D.metric q
    (fixedTangentBasis AdjointModel a q ha) (index 0)
  change (∑ i : Fin 4,
    actualEndFixedTangentCoefficient G nu z₀ D.metric side anchor a i (index 0) q *
      actualFixedEndFiberCoordinates E J b side a q (w i) out) =
        normalizedFiberCoefficientLinear bf (L v) out
  rw [hL]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  refine congrArg₂ (fun c d : ℝ => c * d) ?_ ?_
  · have hframe : actualEndFrameField G nu z₀ side anchor i q = bt i :=
      (actualEndFrameField_atPoint G nu z₀ side anchor p i).trans
        (actualProductEndTangentBasis_apply G nu z₀ side (p.1.val,p.2) hp D hD ht i).symm
    exact (actualEndFixedTangentCoefficient_eq_pair G nu z₀ E J D.metric
      side anchor a q ha i (index 0)).trans
        (congrArg (fun X => D.metric.tensor q X v) hframe)
  · exact congrFun
      (actualFixedEndFiberCoordinates_reconstruct E J b side a (p.1.val,p.2) hp ha (w i)) out

#print axioms actualFixedEndOneFormCoordinates_joint_continuous
#print axioms actualFixedEndOneFormCoordinates_aestronglyMeasurable
#print axioms actualFixedEndOneFormCoordinates_reconstruct
end KnotHolonomy.ContractRevision20261021.ActualEndFixedOneFormCoordinates
