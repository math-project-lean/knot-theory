import KnotHolonomy.ContractRevision20261021.ActualEndFixedFiberCoordinates
import KnotHolonomy.ContractRevision20261020.NativeProductEndInverse
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
SOURCE_ONLY, pending the assigned serial kernel check.

Only the inverse smoothness needed to turn a compact smooth native end
test into the SAME original physical bundle section.  The formula uses
the constant Gram matrix of the original coefficient basis.  It does not
assume that an arbitrary L2 representative is smooth, differentiate a
moving preferred chart, or assert an adjoint-domain equality.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualEndFiberInverseSmooth
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFixedChartTensorAssembly NativeEndHilbertAlongMap
open NativeProductEndAdjointFrame NativeEndParameterGeometry NativeProductEndSmoothOneForm
open NativeProductEndInverse NativeEndTranslation PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
open KnotHolonomy.ContractRevision20261021.ActualEndFixedFiberCoordinates

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel)

theorem actualFixedFiberEndValue_contMDiffAt
    (side : Bool) (a q : ASDGeometry.Complement G)
    (hq : q ∈ actualFixedEndChartBase E J side a) (v : AdjointModel) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ContMDiffAt (𝓡 4) 𝓘(ℝ,HilbertSU2) ∞
      (fun y => actualFixedFiberEndValue E J side a y v) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let e := trivializationAt AdjointModel (Fiber E) a
  have hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
      (fun y => (⟨y,e.symmL ℝ y v⟩ : TotalSpace AdjointModel (Fiber E))) e.baseSet := by
    apply (nativeFixedBundleConstant_contMDiffOn AdjointModel a v).congr
    intro y hy
    exact congrArg (fun z : Fiber E y => (⟨y,z⟩ : TotalSpace AdjointModel (Fiber E)))
      (e.symmL_apply hy v)
  exact nativeEndHilbertCoefficient_along_contMDiffAt E J (I := 𝓡 4)
    side id (fun y => e.symmL ℝ y v) q hq.2
      ((hs q hq.1.2).contMDiffAt (e.open_baseSet.mem_nhds hq.1.2))

/-- Unnormalized original trivialization coordinates: no variable
square root and no orthonormal-basis assumption is needed. -/
def actualEndFiberInverseModel (side : Bool) (a q : ASDGeometry.Complement G)
    (w : HilbertSU2) : AdjointModel :=
  ∑ out : Fin r,
    ((basisFiberGram b)⁻¹ *ᵥ
      (fun i => inner ℝ (actualFixedFiberEndValue E J side a q (b i)) w)) out • b out

theorem actualEndFiberInverseModel_contMDiffAt
    (side : Bool) (a q : ASDGeometry.Complement G)
    (hq : q ∈ actualFixedEndChartBase E J side a)
    (w : ASDGeometry.Complement G → HilbertSU2)
    (hw : letI := G.ambientCharts; letI := G.ambientManifold
      ContMDiffAt (𝓡 4) 𝓘(ℝ,HilbertSU2) ∞ w q) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ContMDiffAt (𝓡 4) 𝓘(ℝ,AdjointModel) ∞
      (fun y => actualEndFiberInverseModel E J b side a y (w y)) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  unfold actualEndFiberInverseModel Matrix.mulVec dotProduct
  apply contMDiffAt_finsetSum
  intro out _
  have hcoeff : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞
      (fun y => ∑ i : Fin r, (basisFiberGram b)⁻¹ out i *
        inner ℝ (actualFixedFiberEndValue E J side a y (b i)) (w y)) q := by
    apply contMDiffAt_finsetSum
    intro i _
    exact contMDiffAt_const.mul ((contDiff_inner (𝕜 := ℝ)).comp_contMDiffAt
      ((actualFixedFiberEndValue_contMDiffAt E J side a q hq (b i)).prodMk_space hw))
  have hconst : ContMDiffAt (𝓡 4) 𝓘(ℝ,AdjointModel) ∞
      (fun _ : ASDGeometry.Complement G => b out) q := contMDiffAt_const
  exact hcoeff.smul hconst

private theorem actualEndFiberInverseModel_product
    (side : Bool) (a : ASDGeometry.Complement G)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      ASDGeometry.endPoint G side p hp ∈
        nativeTensorChartBase (n := 4) AdjointModel (V := Fiber E) a)
    (A : Fiber E (ASDGeometry.endPoint G side p hp)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    actualEndFiberInverseModel E J b side a (ASDGeometry.endPoint G side p hp)
      (nativeEndHilbertCoefficient E side (ASDGeometry.endPoint G side p hp) A) =
        (trivializationAt AdjointModel (Fiber E) a).continuousLinearMapAt ℝ
          (ASDGeometry.endPoint G side p hp) A := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let q := ASDGeometry.endPoint G side p hp
  let e := trivializationAt AdjointModel (Fiber E) a
  let bf := fixedFiberBasis AdjointModel b a q ha
  let H := nativeProductEndHilbertFrame E side p hp
  have hGram : basisFiberGram bf = basisFiberGram b :=
    fixedAdjointFiberGram_constant E J b a q ha
  have hvalue (i : Fin r) : H (bf i) = actualFixedFiberEndValue E J side a q (b i) := by
    rw [actualFixedFiberEndValue,nativeEndHilbertCoefficient_product E side p hp]
    congr 1
    change (e.continuousLinearEquivAt ℝ q ha.2).symm (b i) = e.symmL ℝ q (b i)
    rw [Trivialization.symm_continuousLinearEquivAt_eq]
  have hinner (i : Fin r) : inner ℝ (bf i) A =
      inner ℝ (actualFixedFiberEndValue E J side a q (b i))
        (nativeEndHilbertCoefficient E side q A) := by
    rw [nativeEndHilbertCoefficient_product E side p hp,← hvalue]
    exact (H.inner_map_map (bf i) A).symm
  have hcoord := basis_repr_eq_inverseGram_inner bf A
  rw [hGram] at hcoord
  simp_rw [hinner] at hcoord
  have hb (i : Fin r) : e.continuousLinearMapAt ℝ q (bf i) = b i := by
    change e.continuousLinearMapAt ℝ q
      ((e.continuousLinearEquivAt ℝ q ha.2).symm (b i)) = b i
    rw [Trivialization.symm_continuousLinearEquivAt_eq]
    exact e.continuousLinearMapAt_symmL ha.2 (b i)
  calc
    _ = ∑ i : Fin r, bf.repr A i • b i := by
      unfold actualEndFiberInverseModel
      rw [← hcoord]
    _ = e.continuousLinearMapAt ℝ q (∑ i : Fin r, bf.repr A i • bf i) := by
      simp only [map_sum,map_smul,hb]
    _ = _ := congrArg (e.continuousLinearMapAt ℝ q) (bf.sum_repr A)

/-- The finite inverse formula equals the actual fixed bundle chart at
every original end point, for every vector in that SAME fiber. -/
theorem actualEndFiberInverseModel_reconstruct
    (side : Bool) (a q : ASDGeometry.Complement G)
    (hq : q ∈ actualFixedEndChartBase E J side a) (A : Fiber E q) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    actualEndFiberInverseModel E J b side a q (nativeEndHilbertCoefficient E side q A) =
      (trivializationAt AdjointModel (Fiber E) a).continuousLinearMapAt ℝ q A := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let anchor : physicalEndOpen G side := ⟨q,hq.2⟩
  let p := nativeProductEndParameter G side anchor q
  have heq : nativeProductEndPoint G side p = q :=
    nativeProductEndPoint_parameter G side anchor q hq.2
  have hbase : nativeProductEndPoint G side p ∈
      nativeTensorChartBase (n := 4) AdjointModel (V := Fiber E) a := by
    rw [heq]
    exact hq.1
  have h : ∀ B : Fiber E (nativeProductEndPoint G side p),
      actualEndFiberInverseModel E J b side a (nativeProductEndPoint G side p)
        (nativeEndHilbertCoefficient E side (nativeProductEndPoint G side p) B) =
          (trivializationAt AdjointModel (Fiber E) a).continuousLinearMapAt ℝ
            (nativeProductEndPoint G side p) B :=
    fun B => actualEndFiberInverseModel_product E J b side a (p.1.val,p.2)
      ((nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property) hbase B
  rw [heq] at h
  exact h A

include b

/-- On the original end, smoothness of the literal end Hilbert readout
implies smoothness of the SAME physical section, in the original bundle. -/
theorem actualEndHilbertReadout_smooth_section
    (side : Bool) (A : (q : ASDGeometry.Complement G) → Fiber E q)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side)
    (hA : letI := G.ambientCharts; letI := G.ambientManifold
      ContMDiffAt (𝓡 4) 𝓘(ℝ,HilbertSU2) ∞
        (fun y => nativeEndHilbertCoefficient E side y (A y)) q) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
      (fun y => (⟨y,A y⟩ : TotalSpace AdjointModel (Fiber E))) q := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let e := trivializationAt AdjointModel (Fiber E) q
  have hbase := nativeTensorChartBase_self (n := 4) AdjointModel (V := Fiber E) q
  have hlocal : q ∈ actualFixedEndChartBase E J side q := ⟨hbase,hq⟩
  apply (e.contMDiffAt_section_iff hbase.2).mpr
  apply (actualEndFiberInverseModel_contMDiffAt E J b side q q hlocal
    (fun y => nativeEndHilbertCoefficient E side y (A y)) hA).congr_of_eventuallyEq
  filter_upwards [(nativeTensorChartBase_isOpen (n := 4) AdjointModel
    (V := Fiber E) q).mem_nhds hbase,
    (physicalEndOpen G side).isOpen.mem_nhds hq] with y hy hyend
  calc
    (e ⟨y,A y⟩).2 = e.continuousLinearMapAt ℝ y (A y) :=
      (e.continuousLinearMapAt_apply_of_mem ℝ hy.2 (A y)).symm
    _ = actualEndFiberInverseModel E J b side q y
        (nativeEndHilbertCoefficient E side y (A y)) :=
      (actualEndFiberInverseModel_reconstruct E J b side q y ⟨hy,hyend⟩ (A y)).symm

#print axioms actualFixedFiberEndValue_contMDiffAt
#print axioms actualEndFiberInverseModel_contMDiffAt
#print axioms actualEndFiberInverseModel_reconstruct
#print axioms actualEndHilbertReadout_smooth_section
end KnotHolonomy.ContractRevision20261030.ActualEndFiberInverseSmooth
end
