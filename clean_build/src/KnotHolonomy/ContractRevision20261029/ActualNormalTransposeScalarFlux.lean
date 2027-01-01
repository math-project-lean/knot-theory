import KnotHolonomy.ContractRevision20261029.ActualNormalFrameTensorL2
import KnotHolonomy.ContractRevision20261029.ActualModelCovariantLeibniz

set_option maxHeartbeats 8000000

/-! Literal finite scalar flux of the original oneform transpose.
The original physical end frame, sign, density, and full covariant
constant-test lower term are retained. No derivative of the rough
oneform or of the end frame occurs in these L2 flux coefficients. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalTransposeScalarFlux
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndParameterGeometry NativeNormalChartVolume
open NativeNormalCoverCovariantTensor
open ActualSupportedEndSuspension ActualNormalCovariantMaximalWeak
open ActualPhysicalTransposeJetMatrix ActualNormalEndFrameBounds ActualNormalFrameTensorL2
open ActualModelCovariantLeibniz

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface disk) (circle0 : Circle) (side : Bool)
  (anchor : physicalEndOpen S.completion side)

local instance tensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance tensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

abbrev NormalOneTensor := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel
abbrev TransposeFluxIndex := Fin 4 × Fin 4 × Fin 4 × Fin 4

def actualNormalTransposeScalarFlux (A : Model 4 → NormalOneTensor) (E : NormalOneTensor)
    (index : TransposeFluxIndex) (z : Model 4) : ℝ :=
  let L := actualNormalEndFrameExtension S hS s circle0 side anchor z
  (nu : ℝ)*actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
    (actualPhysicalCoulombCoefficient (if side then 1 else -1) index.1 index.2.2.1 index.2.1 *
      (L index.2.1 index.2.2.2 * inner ℝ (A z (fun _ => L index.2.2.1)) (E (fun _ => L index.1))))

def actualNormalTransposeScalarLower (A : Model 4 → NormalOneTensor) (E : NormalOneTensor)
    (z : Model 4) : ℝ :=
  let L := actualNormalEndFrameExtension S hS s circle0 side anchor z
  (nu : ℝ)*actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
    ∑ r : Fin 4, ∑ d : Fin 4, ∑ i : Fin 4,
      actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d *
        inner ℝ (A z (fun _ => L i))
          (actualReferenceCoverCovariantTensor S hS s (fun _ => E) z ![L d,L r])

def actualNormalTransposeScalarValue (G : Model 4 → NormalOneTensor) (E : NormalOneTensor)
    (z : Model 4) : ℝ :=
  let L := actualNormalEndFrameExtension S hS s circle0 side anchor z
  (nu : ℝ)*actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
    ∑ i : Fin 4, inner ℝ (G z (fun _ => L i)) (E (fun _ => L i))

def actualNormalTransposeScalarSource (A G : Model 4 → NormalOneTensor) (E : NormalOneTensor)
    (z : Model 4) : ℝ :=
  actualNormalTransposeScalarValue S hS s circle0 side anchor G E z +
    actualNormalTransposeScalarLower S hS s circle0 side anchor A E z

theorem actualModel_directional_sum (f : Model 4 → ℝ) (z v : Model 4) :
    fderiv ℝ f z v = ∑ a : Fin 4, v a*fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ a) := by
  have hv := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  have hh := congrArg (fderiv ℝ f z) hv
  simpa using hh.symm

theorem actualNormalTranspose_scalar_test_pointwise
    (A : Model 4 → NormalOneTensor) (E : NormalOneTensor)
    (phi : Model 4 → ℝ) (z : Model 4) (hphi : DifferentiableAt ℝ phi z) :
    let L := actualNormalEndFrameExtension S hS s circle0 side anchor z
    (nu : ℝ)*actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
      (-(∑ r : Fin 4, ∑ d : Fin 4, ∑ i : Fin 4,
        actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d *
          inner ℝ (A z (fun _ => L i))
            (actualReferenceCoverCovariantTensor S hS s (fun y => phi y • E) z ![L d,L r]))) =
      -(∑ index : TransposeFluxIndex,
        actualNormalTransposeScalarFlux S hS s circle0 side anchor A E index z *
          fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 4) ℝ index.2.2.2)) -
        actualNormalTransposeScalarLower S hS s circle0 side anchor A E z * phi z := by
  dsimp only
  simp_rw [actualReferenceCoverCovariantTensor,
    actualModelCovariantTensor_scalar_const_apply _ _ E phi z hphi]
  simp only [Matrix.cons_val_zero,Fin.tail_cons,inner_add_right,real_inner_smul_right,
    actualNormalTransposeScalarFlux,actualNormalTransposeScalarLower,Fintype.sum_prod_type]
  have hdir (d : Fin 4) := actualModel_directional_sum phi z
    (actualNormalEndFrameExtension S hS s circle0 side anchor z d)
  have htail (v w : Model 4) : Fin.tail ![v,w] = fun _ : Fin 1 => w := by
    funext j
    fin_cases j
    rfl
  simp only [actualReferenceCoverCovariantTensor]
  simp only [htail,hdir,mul_add,Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_mul,neg_add_rev,mul_neg]
  ring_nf
  have hswap (x y : ℝ) : -x-y = -y-x := by ring
  rw [hswap]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro a ha
    ring
  · apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro i hi
    ring

theorem actualNormalTranspose_scalar_coefficients_locallyL2
    (U : Set (Model 4))
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (A G : Model 4 → NormalOneTensor) (E : NormalOneTensor)
    (hA : ∀ P, IsCompact P → P ⊆ U → MemLp A 2 (volume.restrict P))
    (hG : ∀ P, IsCompact P → P ⊆ U → MemLp G 2 (volume.restrict P)) :
    (∀ index, LocallyL2 U (actualNormalTransposeScalarFlux S hS s circle0 side anchor A E index)) ∧
      LocallyL2 U (actualNormalTransposeScalarLower S hS s circle0 side anchor A E) ∧
      LocallyL2 U (actualNormalTransposeScalarValue S hS s circle0 side anchor G E) ∧
      LocallyL2 U (actualNormalTransposeScalarSource S hS s circle0 side anchor A G E) := by
  have hdensity : ContinuousOn (fun z => (nu : ℝ)*actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z) U :=
    (continuous_const.mul (actualNormalSurfaceDensity_continuous nu (S.metricData.surfaceMetrics s))).continuousOn
  have hi (T : Model 4 → NormalOneTensor)
      (hT : ∀ P, IsCompact P → P ⊆ U → MemLp T 2 (volume.restrict P)) (i r : Fin 4) :=
    actualNormalFrame_tensor_inner_locallyL2 S hS s circle0 side anchor U hUc hUtail
      T (fun _ => E) hT continuousOn_const (fun _ => i) (fun _ => r)
  have hl (r d i : Fin 4) : LocallyL2 U (fun z => inner ℝ
      (A z (fun _ => actualNormalEndFrameExtension S hS s circle0 side anchor z i))
      (actualReferenceCoverCovariantTensor S hS s (fun _ => E) z
        ![actualNormalEndFrameExtension S hS s circle0 side anchor z d,
          actualNormalEndFrameExtension S hS s circle0 side anchor z r])) := by
    convert actualNormalFrame_tensor_inner_locallyL2 S hS s circle0 side anchor U hUc hUtail
      A (actualReferenceCoverCovariantTensor S hS s (fun _ => E)) hA
      ((actualReferenceCoverCovariantTensor_contDiffOn S hS s (fun _ => E) contDiffOn_const).continuousOn.mono hUc)
      (fun _ => i) ![d,r] using 1
    funext z
    congr 2
    funext j
    fin_cases j <;> rfl
  have hlow : LocallyL2 U (actualNormalTransposeScalarLower S hS s circle0 side anchor A E) := by
    apply nativeLocallyL2_mul_continuousOn U _ _ ?_ hdensity
    intro P hP hPU
    apply memLp_finset_sum _
    intro r hr
    apply memLp_finset_sum _
    intro d hd
    apply memLp_finset_sum _
    intro i hi
    exact (hl r d i P hP hPU).const_mul _
  have hval : LocallyL2 U (actualNormalTransposeScalarValue S hS s circle0 side anchor G E) := by
    apply nativeLocallyL2_mul_continuousOn U _ _ ?_ hdensity
    intro P hP hPU
    exact memLp_finset_sum _ (fun i _ => hi G hG i i P hP hPU)
  refine ⟨?_,hlow,hval,fun P hP hPU => (hval P hP hPU).add (hlow P hP hPU)⟩
  intro index
  apply nativeLocallyL2_mul_continuousOn U _ _ ?_ hdensity
  have hh := actualNormalEndFrame_coordinate_mul_locallyL2 S hS s circle0 side anchor U hUc hUtail
    index.2.1 index.2.2.2 _ (hi A hA index.2.2.1 index.1)
  exact fun P hP hPU => (hh P hP hPU).const_mul _

#print axioms actualModel_directional_sum
#print axioms actualNormalTranspose_scalar_test_pointwise
#print axioms actualNormalTranspose_scalar_coefficients_locallyL2
end KnotHolonomy.ContractRevision20261029.ActualNormalTransposeScalarFlux
end
