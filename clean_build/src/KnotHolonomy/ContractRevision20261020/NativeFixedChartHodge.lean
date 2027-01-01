import KnotHolonomy.ContractRevision20261020.NativeHodgeSignedDensity
import KnotHolonomy.ContractRevision20261020.NativeChartCommutatorCoefficients

/-! The SAME original Hodge operator has a smooth finite matrix in an
actual fixed chart. Each scalar entry is the original signed density
times an explicit minor of the original inverse metric. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeMetricCoordinates

variable {K : Representative} {d : ImmersedDisk K}
  (G : Completion.Geometry d) (g : ASDGeometry.Metric G)

def nativeChartHodgeCoefficient (a : ASDGeometry.Complement G) (z : Model 4)
    (k l : Fin 6) : ℝ :=
  nativeChartSignedDensity G g a z *
    ((chartMetric g a z)⁻¹ (ASDGeometry.pairFirst l)
        (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)) *
      (chartMetric g a z)⁻¹ (ASDGeometry.pairSecond l)
        (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)) -
     (chartMetric g a z)⁻¹ (ASDGeometry.pairFirst l)
        (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)) *
      (chartMetric g a z)⁻¹ (ASDGeometry.pairSecond l)
        (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)))

theorem nativeChartHodgeCoefficient_contDiffOn (a : ASDGeometry.Complement G)
    (k l : Fin 6) :
    ContDiffOn ℝ ∞ (fun z => nativeChartHodgeCoefficient G g a z k l)
      (extChartAt (𝓡 4) a).target :=
  (nativeChartSignedDensity_contDiffOn G g a).mul
    (((nativeInverseChartMetricCoefficient_contDiffOn g a _ _).mul
      (nativeInverseChartMetricCoefficient_contDiffOn g a _ _)).sub
    ((nativeInverseChartMetricCoefficient_contDiffOn g a _ _).mul
      (nativeInverseChartMetricCoefficient_contDiffOn g a _ _)))

section Form
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem nativeHodgeAt_chartCoefficients (a : ASDGeometry.Complement G)
    (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) a).target)
    (A : TangentSpace (𝓡 4) ((extChartAt (𝓡 4) a).symm z) [⋀^Fin 2]→L[ℝ] W)
    (k : Fin 6) :
    actualTwoFormFrameCoefficient
      (ASDGeometry.hodgeAt G g ((extChartAt (𝓡 4) a).symm z) A) (chartFrame a z) k =
      ∑ l : Fin 6, nativeChartHodgeCoefficient G g a z k l •
        actualTwoFormFrameCoefficient A (chartFrame a z) l := by
  have hg : (actualMetricBilinear g ((extChartAt (𝓡 4) a).symm z)).toMatrix
      (actualChartTangentBasis a z hz) = chartMetric g a z := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply,actualChartTangentBasis_apply]
    rfl
  have h := congrFun (nativeHodgeAt_basisCoefficients G g ((extChartAt (𝓡 4) a).symm z)
    (actualChartTangentBasis a z hz) A) k
  rw [nativeHodgeBasisVolume_chart G g a z hz,hg] at h
  simpa only [actualTwoFormFrameCoefficient,actualChartTangentBasis_apply,
    actualTwoFormCoefficientHodge,actualTwoFormCoefficientPullback,
    Finset.smul_sum,smul_smul,nativeChartHodgeCoefficient] using h

theorem nativeHodgeAt_chartCoefficients_linear (a : ASDGeometry.Complement G)
    (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) a).target)
    (A : TangentSpace (𝓡 4) ((extChartAt (𝓡 4) a).symm z) [⋀^Fin 2]→L[ℝ] W)
    (L : W →ₗ[ℝ] ℝ) (k : Fin 6) :
    L (actualTwoFormFrameCoefficient
      (ASDGeometry.hodgeAt G g ((extChartAt (𝓡 4) a).symm z) A) (chartFrame a z) k) =
      ∑ l : Fin 6, nativeChartHodgeCoefficient G g a z k l *
        L (actualTwoFormFrameCoefficient A (chartFrame a z) l) := by
  rw [nativeHodgeAt_chartCoefficients G g a z hz A k,map_sum]
  simp only [map_smul,smul_eq_mul]

end Form

section Adjoint
universe u
variable (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)

theorem nativeTwoForm_pair_tensorCoefficient
    (F : ASDClosedGraph.TwoForm E) (a : ASDGeometry.Complement G) (z : Model 4) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hz : z ∈ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a)
      (k : Fin 6) (out : Fin r),
      tensorCoefficient ASDAdjoint.AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
        a ![ASDGeometry.pairFirst k,ASDGeometry.pairSecond k] out z =
      b.repr ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a)
        ⟨(extChartAt (𝓡 4) a).symm z,
          actualTwoFormFrameCoefficient (F ((extChartAt (𝓡 4) a).symm z)) (chartFrame a z) k⟩).2 out := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hz k out
  have hpair : (fun j : Fin 2 => chartFrame a z
      (![ASDGeometry.pairFirst k,ASDGeometry.pairSecond k] j)) =
      ![chartFrame a z (ASDGeometry.pairFirst k),
        chartFrame a z (ASDGeometry.pairSecond k)] := by
    funext i
    fin_cases i <;> rfl
  unfold tensorCoefficient actualTwoFormFrameCoefficient
  rw [hpair]
  rfl

/-- The original fixed-chart scalar tensor coefficients of hodgeAt are
exactly the smooth matrix applied to the SAME original F coefficients. -/
theorem nativeHodgeAt_tensorCoefficient
    (F : ASDClosedGraph.TwoForm E) (a : ASDGeometry.Complement G) (z : Model 4) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hz : z ∈ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a)
      (k : Fin 6) (out : Fin r),
      tensorCoefficient ASDAdjoint.AdjointModel b
        (fun x => (ASDGeometry.hodgeAt G g x (F x)).toContinuousMultilinearMap)
        a ![ASDGeometry.pairFirst k,ASDGeometry.pairSecond k] out z =
      ∑ l : Fin 6, nativeChartHodgeCoefficient G g a z k l *
        tensorCoefficient ASDAdjoint.AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
          a ![ASDGeometry.pairFirst l,ASDGeometry.pairSecond l] out z := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hz k out
  let x := (extChartAt (𝓡 4) a).symm z
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  let L : ASDAdjoint.Fiber E x →ₗ[ℝ] ℝ :=
    (b.coord out).comp (e.continuousLinearEquivAt ℝ x hz.2).toLinearMap
  have hL (T : ASDAdjoint.Fiber E x) : L T = b.repr (e ⟨x,T⟩).2 out := rfl
  have h := nativeHodgeAt_chartCoefficients_linear G g a z hz.1 (F x) L k
  simp only [hL] at h
  simp_rw [nativeTwoForm_pair_tensorCoefficient G E J b _ a z hz]
  simpa only [x,e] using h

/-- Literal pointwise ASD, transported to the SAME original scalar
coefficient family. This is the algebraic relation used by localization. -/
theorem nativeASD_chartCoefficient_relation
    (F : ASDClosedGraph.TwoForm E) (a : ASDGeometry.Complement G) (z : Model 4) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hz : z ∈ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a)
      (hF : ASDClosedGraph.selfDualPart E g F ((extChartAt (𝓡 4) a).symm z) = 0)
      (k : Fin 6) (out : Fin r),
      tensorCoefficient ASDAdjoint.AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
        a ![ASDGeometry.pairFirst k,ASDGeometry.pairSecond k] out z +
      ∑ l : Fin 6, nativeChartHodgeCoefficient G g a z k l *
        tensorCoefficient ASDAdjoint.AdjointModel b (fun x => (F x).toContinuousMultilinearMap)
          a ![ASDGeometry.pairFirst l,ASDGeometry.pairSecond l] out z = 0 := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hz hF k out
  let x := (extChartAt (𝓡 4) a).symm z
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  let L : ASDAdjoint.Fiber E x →ₗ[ℝ] ℝ :=
    (b.coord out).comp (e.continuousLinearEquivAt ℝ x hz.2).toLinearMap
  have hL (T : ASDAdjoint.Fiber E x) : L T = b.repr (e ⟨x,T⟩).2 out := rfl
  let w : Fin 2 → TangentSpace (𝓡 4) x :=
    ![chartFrame a z (ASDGeometry.pairFirst k),
      chartFrame a z (ASDGeometry.pairSecond k)]
  have heval : (1/2 : ℝ) • ((F x) w + (ASDGeometry.hodgeAt G g x (F x)) w) = 0 := by
    have h := congrArg (fun T : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ]
      ASDAdjoint.Fiber E x => T w) hF
    change (1/2 : ℝ) • ((F x) w + (ASDGeometry.hodgeAt G g x (F x)) w) = 0 at h
    exact h
  have hsum : (F x) w + (ASDGeometry.hodgeAt G g x (F x)) w = 0 := by
    have h := congrArg (fun t : ASDAdjoint.Fiber E x => (2 : ℝ) • t) heval
    simpa only [smul_smul,smul_zero,
      show (2 : ℝ) * (1/2) = 1 by norm_num,one_smul] using h
  have hv := congrArg L hsum
  rw [map_add,map_zero] at hv
  change L (actualTwoFormFrameCoefficient (F x) (chartFrame a z) k) +
    L (actualTwoFormFrameCoefficient (ASDGeometry.hodgeAt G g x (F x)) (chartFrame a z) k) = 0 at hv
  rw [nativeHodgeAt_chartCoefficients_linear G g a z hz.1 (F x) L k] at hv
  simp only [hL] at hv
  simp_rw [nativeTwoForm_pair_tensorCoefficient G E J b _ a z hz]
  simpa only [x,e] using hv

end Adjoint
end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
