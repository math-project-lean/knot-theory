import KnotHolonomy.ContractRevision20261021.ActualEndFixedFiberCoordinates
import KnotHolonomy.ContractRevision20261021.ActualProductEndTimeField
import KnotHolonomy.ContractRevision20261021.LocalMetricMeasurability

/-!
SOURCE ONLY. The actual time/spatial end frame is a smooth physical frame
on its genuine end. Pairing it with one fixed tangent trivialization and
the inverse square root of the SAME metric Gram gives the NEW normalized
tangent coefficients. Continuity is derived from original smooth maps.

The auxiliary anchor only totalizes the already proved end inverse. It is
not a new Raw condition. Every use is on the actual joint chart/end set.
No derivative of an L2 unknown, preferred moving chart regularity, product
measure identity, or H1 conclusion is assumed here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder
  Matrix.Norms.L2Operator InnerProductSpace

namespace KnotHolonomy.ContractRevision20261021.ActualEndFixedTangentCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply
open NativeCovariantCalculus NativeProductEndFields NativeProductEndInverse
open NativeProductEndSmoothOneForm NativeProductEndTangentBasis NativeEndParameterGeometry
open NativeEndTranslation
open NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
open KnotHolonomy.ContractRevision20261021.LocalMetricMeasurability
open KnotHolonomy.ContractRevision20261021.ActualProductEndTimeField
open KnotHolonomy.ContractRevision20261021.ActualEndFixedFiberCoordinates

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (nu : ℕ) (z₀ : Circle)


/-- Literal pushforward of the actual product frame, with time in slot0. -/
def actualEndFrameField (side : Bool) (anchor : physicalEndOpen G side)
    (i : Fin 4) (q : ASDGeometry.Complement G) : TangentSpace (𝓡 4) q :=
  Fin.cases (actualOutwardTimeField G side anchor q)
    (fun j => nativeProductEndPushforward G side anchor
      (fun p => (patchedConeFrame (ASDGeometry.endKnot (K := K) side)
        (nu : ℝ) z₀ p.1 j,0)) q) i

theorem actualEndFrameField_contMDiffAt (hnu : (nu : ℝ) ≠ 0)
    (side : Bool) (anchor : physicalEndOpen G side) (i : Fin 4)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side) :
    ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y,actualEndFrameField G nu z₀ side anchor i y⟩ :
        TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact actualOutwardTimeField_contMDiffAt G side anchor q hq
  · exact nativeProductEndPushforward_contMDiffAt G side anchor _
      (nativeProductEndLeftLift_contMDiff side _
        (patchedConeFrame_contMDiff (ASDGeometry.endKnot (K := K) side) hnu z₀ j)) q hq

/-- The field is the SAME actual frame already used in the one-form readout. -/
theorem actualEndFrameField_atPoint (side : Bool) (anchor : physicalEndOpen G side)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime) (i : Fin 4) :
    actualEndFrameField G nu z₀ side anchor i (nativeProductEndPoint G side p) =
      actualProductEndFrame G nu z₀ side (p.1.val,p.2)
        ((nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact actualOutwardTimeField_atPoint G side anchor p
  · change nativeProductEndPushforward G side anchor
        (fun x => (patchedConeFrame (ASDGeometry.endKnot (K := K) side)
          (nu : ℝ) z₀ x.1 j,0)) (nativeProductEndPoint G side p) = _
    rw [nativeProductEndPushforward_atPoint,nativeProductEndPoint_mfderiv]
    rfl

/-- One fixed actual tangent-chart constant, before normalization. -/
def actualFixedTangentConstant (a : ASDGeometry.Complement G) (i : Fin 4)
    (q : ASDGeometry.Complement G) : TangentSpace (𝓡 4) q :=
  (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).symmL ℝ q
    (EuclideanSpace.basisFun (Fin 4) ℝ i)

theorem actualFixedTangentConstant_contMDiffAt (a q : ASDGeometry.Complement G)
    (hq : q ∈ (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).baseSet)
    (i : Fin 4) :
    ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y,actualFixedTangentConstant G a i y⟩ :
        TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
  letI : ∀ x : ASDGeometry.Complement G, NormedAddCommGroup (TangentSpace (𝓡 4) x) :=
    fun _ => inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : ∀ x : ASDGeometry.Complement G, NormedSpace ℝ (TangentSpace (𝓡 4) x) :=
    fun _ => inferInstanceAs (NormedSpace ℝ (Model 4))
  letI : ∀ x : ASDGeometry.Complement G, InnerProductSpace ℝ (TangentSpace (𝓡 4) x) :=
    fun _ => inferInstanceAs (InnerProductSpace ℝ (Model 4))
  let e := trivializationAt (Model 4) (TangentSpace (𝓡 4)) a
  have hs := nativeFixedBundleConstant_contMDiffOn (n := 4) (Model 4)
    (V := TangentSpace (𝓡 4)) a (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have heq : (fun y => (⟨y,actualFixedTangentConstant G a i y⟩ :
      TangentBundle (𝓡 4) (ASDGeometry.Complement G))) =ᶠ[𝓝 q]
      (fun y => (⟨y,e.symm y (EuclideanSpace.basisFun (Fin 4) ℝ i)⟩ :
        TangentBundle (𝓡 4) (ASDGeometry.Complement G))) := by
    filter_upwards [e.open_baseSet.mem_nhds hq] with y hy
    exact congrArg (fun v : TangentSpace (𝓡 4) y =>
      (⟨y,v⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G)))
      (e.symmL_apply hy _)
  exact ((hs q hq).contMDiffAt (e.open_baseSet.mem_nhds hq)).congr_of_eventuallyEq heq

variable (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
variable (g : ASDGeometry.Metric G)

/-- Metric pairing with an actual fixed tangent-chart constant. -/
def actualEndFixedPair (side : Bool) (anchor : physicalEndOpen G side)
    (a : ASDGeometry.Complement G) (i j : Fin 4) (q : ASDGeometry.Complement G) : ℝ :=
  g.tensor q (actualEndFrameField G nu z₀ side anchor i q)
    (actualFixedTangentConstant G a j q)

theorem actualEndFixedPair_continuousOn (hnu : (nu : ℝ) ≠ 0)
    (side : Bool) (anchor : physicalEndOpen G side)
    (a : ASDGeometry.Complement G) (i j : Fin 4) :
    ContinuousOn (actualEndFixedPair G nu z₀ g side anchor a i j)
      (actualFixedEndChartBase E J side a) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro q hq
  exact (nativeMetricPair_contMDiffAt g
    (actualEndFrameField G nu z₀ side anchor i)
    (actualFixedTangentConstant G a j) q
    (actualEndFrameField_contMDiffAt G nu z₀ hnu side anchor i q hq.2)
    (actualFixedTangentConstant_contMDiffAt G a q
      (nativeTensorChartBase_tangent AdjointModel a q hq.1) j)).continuousAt.continuousWithinAt

/-- Finite transition from the SAME end frame to the revised normalized
fixed tangent frame. This formula is auxiliary outside the joint chart. -/
def actualEndFixedTangentCoefficient (side : Bool) (anchor : physicalEndOpen G side)
    (a : ASDGeometry.Complement G) (i k : Fin 4) (q : ASDGeometry.Complement G) : ℝ :=
  ∑ j : Fin 4,
    (CFC.sqrt (chartMetric g a (extChartAt (𝓡 4) a q)))⁻¹ j k *
      actualEndFixedPair G nu z₀ g side anchor a i j q

theorem actualEndFixedTangentCoefficient_continuousOn (hnu : (nu : ℝ) ≠ 0)
    (side : Bool) (anchor : physicalEndOpen G side)
    (a : ASDGeometry.Complement G) (i k : Fin 4) :
    ContinuousOn (actualEndFixedTangentCoefficient G nu z₀ g side anchor a i k)
      (actualFixedEndChartBase E J side a) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have hA (j : Fin 4) : ContinuousOn
      (fun q => (CFC.sqrt (chartMetric g a (extChartAt (𝓡 4) a q)))⁻¹ j k)
      (actualFixedEndChartBase E J side a) :=
    (continuousOn_pi.mp (continuousOn_pi.mp
      (inverseSqrtChartMetric_continuousOn g a) j) k).comp
        ((continuousOn_extChartAt a).mono (fun q hq => hq.1.1))
        (fun q hq => (extChartAt (𝓡 4) a).map_source hq.1.1)
  apply continuousOn_finsetSum
  intro j _
  exact (hA j).mul
    (actualEndFixedPair_continuousOn G nu z₀ E J g hnu side anchor a i j)

/-- Pointwise identification uses the same metric and actual fixed basis;
it neither differentiates nor replaces the original end unknown. -/
theorem actualEndFixedTangentCoefficient_eq_pair
    (side : Bool) (anchor : physicalEndOpen G side)
    (a q : ASDGeometry.Complement G)
    (hq : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      q ∈ nativeTensorChartBase (n := 4) AdjointModel (V := Fiber E) a)
    (i k : Fin 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    actualEndFixedTangentCoefficient G nu z₀ g side anchor a i k q =
      g.tensor q (actualEndFrameField G nu z₀ side anchor i q)
        (normalizedTangentFrame g q (fixedTangentBasis AdjointModel a q hq) k) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  unfold normalizedTangentFrame
  rw [fixedTangentBasis_gram]
  simp only [map_sum,map_smul,smul_eq_mul,fixedTangentBasis_apply,
    actualEndFixedTangentCoefficient,actualEndFixedPair,actualFixedTangentConstant]

#print axioms actualEndFrameField_contMDiffAt
#print axioms actualEndFrameField_atPoint
#print axioms actualFixedTangentConstant_contMDiffAt
#print axioms actualEndFixedPair_continuousOn
#print axioms actualEndFixedTangentCoefficient_continuousOn
#print axioms actualEndFixedTangentCoefficient_eq_pair
end KnotHolonomy.ContractRevision20261021.ActualEndFixedTangentCoordinates
