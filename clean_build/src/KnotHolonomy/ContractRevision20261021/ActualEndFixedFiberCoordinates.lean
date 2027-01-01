import KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
import KnotHolonomy.ContractRevision20261020.NativeEndHilbertAlongMap
import KnotHolonomy.ContractRevision20261020.NativeGlobalBundleConstants
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
SOURCE ONLY. On one genuine joint chart, the SAME actual end Hilbert
coefficient is inverted by its finite Gram formula. The forward columns
come from the retained outer/inner trivialization and the actual fixed
adjoint trivialization. Their continuity is derived from those original
smooth bundle maps. No regularity of a moving preferred selector is used.

For an arbitrary AE strongly measurable Hilbert-valued field the resulting
normalized fixed-fiber coefficients are AE strongly measurable. This is
only the fiber part of the actual one-form reconstruction: tangent-frame
coefficients, Borel joint selection, the physical product measure and the
four weak rows remain separate. No weak derivative or H1 assumption on
the original maximal-pair unknown is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder
  Matrix.Norms.L2Operator InnerProductSpace

namespace KnotHolonomy.ContractRevision20261021.ActualEndFixedFiberCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261020.NativeEndHilbertAlongMap
open KnotHolonomy.ContractRevision20261020.NativeProductEndAdjointFrame
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply

section Gram
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ V)

/-- The same vector is recovered in any actual basis by the inverse
of that basis's positive Gram matrix. -/
theorem basis_repr_eq_inverseGram_inner (v : V) :
    (fun i => b.repr v i) = (basisFiberGram b)⁻¹ *ᵥ
      (fun i => inner ℝ (b i) v) := by
  let c : Fin r → ℝ := fun i => b.repr v i
  have hG : basisFiberGram b *ᵥ c = fun i => inner ℝ (b i) v := by
    funext i
    simp only [Matrix.mulVec,dotProduct,basisFiberGram,
      LinearMap.BilinForm.toMatrix_apply,fiberInnerBilinear,LinearMap.mk₂_apply,c]
    have hv := congrArg (fun w => inner ℝ (b i) w) (b.sum_repr v)
    simpa only [inner_sum, inner_smul_right, smul_eq_mul, mul_comm] using hv
  have hu : IsUnit (basisFiberGram b).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (basisFiberGram_posDef b).isUnit
  have h := congrArg (fun z : Fin r → ℝ => (basisFiberGram b)⁻¹ *ᵥ z) hG
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
    Matrix.one_mulVec] using h
end Gram

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDSectors ASDAdjoint

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel)

/-- The actual fixed-chart constant fiber vector, read by the SAME end
trivialization. Its value is auxiliary outside the joint end chart. -/
def actualFixedFiberEndValue (side : Bool) (a q : ASDGeometry.Complement G)
    (v : AdjointModel) : SU2HilbertTrace.HilbertSU2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact nativeEndHilbertCoefficient E side q
    ((trivializationAt AdjointModel (Fiber E) a).symmL ℝ q v)

def actualFixedEndChartBase (side : Bool) (a : ASDGeometry.Complement G) :
    Set (ASDGeometry.Complement G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact nativeTensorChartBase (n := 4) AdjointModel (V := Fiber E) a ∩
    {q | q.val ∈ actualEndOpen G side}

theorem actualFixedFiberEndValue_continuousOn
    (side : Bool) (a : ASDGeometry.Complement G) (v : AdjointModel) :
    ContinuousOn (fun q => actualFixedFiberEndValue E J side a q v)
      (actualFixedEndChartBase E J side a) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let e := trivializationAt AdjointModel (Fiber E) a
  have hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, AdjointModel)) ∞
      (fun q => (⟨q,e.symmL ℝ q v⟩ : TotalSpace AdjointModel (Fiber E))) e.baseSet := by
    apply (nativeFixedBundleConstant_contMDiffOn AdjointModel a v).congr
    intro q hq
    exact congrArg (fun w : Fiber E q => (⟨q,w⟩ : TotalSpace AdjointModel (Fiber E)))
      (e.symmL_apply hq v)
  intro q hq
  have hc := nativeEndHilbertCoefficient_along_contMDiffAt E J (I := 𝓡 4)
    side id (fun y => e.symmL ℝ y v) q hq.2
      ((hs q hq.1.2).contMDiffAt (e.open_baseSet.mem_nhds hq.1.2))
  exact hc.continuousAt.continuousWithinAt

/-- This explicit formula is independent of any unknown's derivatives.
Its Gram matrix is the fixed model Gram of b, supplied by the actual
unitary-conjugation law for the original adjoint bundle. -/
def actualFixedEndFiberCoordinates (side : Bool) (a q : ASDGeometry.Complement G)
    (w : SU2HilbertTrace.HilbertSU2) : Fin r → ℝ :=
  CFC.sqrt (basisFiberGram b) *ᵥ ((basisFiberGram b)⁻¹ *ᵥ
    (fun i => inner ℝ (actualFixedFiberEndValue E J side a q (b i)) w))

/-- The formula is exactly the NEW fixed-fiber normalization of the
SAME physical vector reconstructed by the retained end isometry. -/
theorem actualFixedEndFiberCoordinates_reconstruct
    (side : Bool) (a : ASDGeometry.Complement G)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      ASDGeometry.endPoint G side p hp ∈
      nativeTensorChartBase (n := 4) AdjointModel (V := Fiber E) a)
    (w : SU2HilbertTrace.HilbertSU2) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    actualFixedEndFiberCoordinates E J b side a (ASDGeometry.endPoint G side p hp) w =
      normalizedFiberCoefficient
        (fixedFiberBasis AdjointModel b a (ASDGeometry.endPoint G side p hp) ha)
        ((nativeProductEndHilbertFrame E side p hp).symm w) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let q := ASDGeometry.endPoint G side p hp
  let bf := fixedFiberBasis AdjointModel b a q ha
  let H := nativeProductEndHilbertFrame E side p hp
  have hGram : basisFiberGram bf = basisFiberGram b :=
    fixedAdjointFiberGram_constant E J b a q ha
  have hvalue (i : Fin r) : H (bf i) = actualFixedFiberEndValue E J side a q (b i) := by
    rw [actualFixedFiberEndValue, nativeEndHilbertCoefficient_product E side p hp]
    congr 1
    change ((trivializationAt AdjointModel (Fiber E) a).continuousLinearEquivAt
      ℝ q ha.2).symm (b i) =
        (trivializationAt AdjointModel (Fiber E) a).symmL ℝ q (b i)
    rw [Trivialization.symm_continuousLinearEquivAt_eq]
  have hinner (i : Fin r) : inner ℝ (bf i) (H.symm w) =
      inner ℝ (actualFixedFiberEndValue E J side a q (b i)) w := by
    rw [← H.inner_map_eq_flip, hvalue]
  have hcoord := basis_repr_eq_inverseGram_inner bf (H.symm w)
  rw [hGram] at hcoord
  simp_rw [hinner] at hcoord
  change CFC.sqrt (basisFiberGram b) *ᵥ _ =
    CFC.sqrt (basisFiberGram bf) *ᵥ (fun i => bf.repr (H.symm w) i)
  rw [hGram, hcoord]

/-- Joint continuity of the true finite inverse readout on one fixed
joint chart. The unknown enters only as its same Hilbert value. -/
theorem actualFixedEndFiberCoordinates_joint_continuous
    (side : Bool) (a : ASDGeometry.Complement G) :
    Continuous (fun z : (actualFixedEndChartBase E J side a) ×
        SU2HilbertTrace.HilbertSU2 =>
      actualFixedEndFiberCoordinates E J b side a z.1.val z.2) := by
  have hvalue (i : Fin r) : Continuous
      (fun z : (actualFixedEndChartBase E J side a) × SU2HilbertTrace.HilbertSU2 =>
        actualFixedFiberEndValue E J side a z.1.val (b i)) :=
    ((actualFixedFiberEndValue_continuousOn E J side a (b i)).comp_continuous
      continuous_subtype_val (fun q => q.property)).comp continuous_fst
  apply continuous_pi
  intro out
  unfold actualFixedEndFiberCoordinates Matrix.mulVec dotProduct
  apply continuous_finsetSum
  intro i hi
  apply continuous_const.mul
  apply continuous_finsetSum
  intro j hj
  exact continuous_const.mul ((hvalue j).inner continuous_snd)

local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- Actual measurable inverse fiber readout, for every measurable field
on the original joint end chart. This is a derived coefficient supplier,
not a new Raw/Input regularity hypothesis. -/
theorem actualFixedEndFiberCoordinates_aestronglyMeasurable
    (side : Bool) (a : ASDGeometry.Complement G)
    (mu : Measure (actualFixedEndChartBase E J side a))
    (w : actualFixedEndChartBase E J side a → SU2HilbertTrace.HilbertSU2)
    (hw : AEStronglyMeasurable w mu) :
    AEStronglyMeasurable
      (fun q => WithLp.toLp 2 (actualFixedEndFiberCoordinates E J b side a q.val (w q))) mu := by
  have hc : Continuous (fun z : (actualFixedEndChartBase E J side a) ×
      SU2HilbertTrace.HilbertSU2 => WithLp.toLp 2
        (actualFixedEndFiberCoordinates E J b side a z.1.val z.2)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin r => ℝ)).comp
    (actualFixedEndFiberCoordinates_joint_continuous E J b side a)
  have hp : AEMeasurable
      (fun q : actualFixedEndChartBase E J side a => (q,w q)) mu :=
    aemeasurable_id.prodMk hw.aemeasurable
  exact (hc.measurable.comp_aemeasurable hp).aestronglyMeasurable

#print axioms basis_repr_eq_inverseGram_inner
#print axioms actualFixedFiberEndValue_continuousOn
#print axioms actualFixedEndFiberCoordinates_reconstruct
#print axioms actualFixedEndFiberCoordinates_joint_continuous
#print axioms actualFixedEndFiberCoordinates_aestronglyMeasurable
end KnotHolonomy.ContractRevision20261021.ActualEndFixedFiberCoordinates
