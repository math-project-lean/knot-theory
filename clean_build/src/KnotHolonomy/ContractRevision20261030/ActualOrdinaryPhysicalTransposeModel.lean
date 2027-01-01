import KnotHolonomy.ContractRevision20261029.ActualOrdinaryTransposePairings

/-! The original physical transpose and entire original source have
the exact ordinary-model pairings. The SAME smooth comparison first jet
is read from its local model germ, retaining all reference/LC terms. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryPhysicalTransposeModel
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open KnotHolonomy.ContractRevision20261029
open NativeCovariantCalculus NativeFirstJetCurvature NativeEndParameterGeometry
open NativeAdjointChartIsometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open ActualSupportedEndSuspension ActualOrdinaryEndFrame ActualOrdinaryCovariantModel
open ActualOrdinaryRankTwoGreen ActualPhysicalTransposeJetMatrix ActualPhysicalMaximalWeakPairing
open ActualNormalTransposeScalarFlux ActualNormalTransposePairingOperators ActualFiniteCovariantTensorTests
open ActualOrdinaryTransposePairings ActualPhysicalTransposeOriginalFiber ActualNormalFullSourcePairing

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance tensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance tensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

variable (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
  (q : ASDGeometry.Complement S.completion)

theorem actualOrdinaryModel_inner_frame {p k : ℕ}
    (T : CovariantTensor S.bundle p) (R : CovariantTensor S.bundle k)
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (index : Fin p → Fin 4) (other : Fin k → Fin 4) :
    inner ℝ
      (actualOrdinaryModelTensor S q T z (fun j => actualOrdinaryEndFrame S circle0 side anchor q z (index j)))
      (actualOrdinaryModelTensor S q R z (fun j => actualOrdinaryEndFrame S circle0 side anchor q z (other j))) =
      let x := (extChartAt (𝓡 4) q).symm z
      inner ℝ (T x (fun j => actualParallelEndFrame S.completion nu circle0 side anchor (index j) x))
        (R x (fun j => actualParallelEndFrame S.completion nu circle0 side anchor (other j) x)) := by
  rw [actualOrdinaryModelTensor,actualOrdinaryModelTensor,
    actualOrdinaryEndFrame_tensor_isometry S circle0 side anchor q z hz T index,
    actualOrdinaryEndFrame_tensor_isometry S circle0 side anchor q z hz R other,
    LinearIsometryEquiv.inner_map_map]

theorem actualOrdinaryJetPairing_physical
    (A : CovariantTensor S.bundle 1) (D : CovariantTensor S.bundle 2)
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    actualOrdinaryJetPairingOperator S circle0 side anchor q (actualOrdinaryModelTensor S q A) z
      (actualOrdinaryModelTensor S q D z) =
      let x := (extChartAt (𝓡 4) q).symm z
      let e := fun i => actualParallelEndFrame S.completion nu circle0 side anchor i x
      ordinaryVolumeDensity S.metricData.metric q z * ∑ r : Fin 4, ∑ d : Fin 4, ∑ i : Fin 4,
        actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d *
          inner ℝ (A x (fun _ => e i)) (D x ![e d,e r]) := by
  rw [actualOrdinaryJetPairingOperator_apply]
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have hL : (fun j : Fin 2 => actualOrdinaryEndFrame S circle0 side anchor q z (![d,r] j)) =
      ![actualOrdinaryEndFrame S circle0 side anchor q z d,actualOrdinaryEndFrame S circle0 side anchor q z r] := by
    funext j
    fin_cases j <;> rfl
  have he : (fun j : Fin 2 => actualParallelEndFrame S.completion nu circle0 side anchor (![d,r] j)
      ((extChartAt (𝓡 4) q).symm z)) =
      ![actualParallelEndFrame S.completion nu circle0 side anchor d ((extChartAt (𝓡 4) q).symm z),
        actualParallelEndFrame S.completion nu circle0 side anchor r ((extChartAt (𝓡 4) q).symm z)] := by
    funext j
    fin_cases j <;> rfl
  simpa only [hL,he] using actualOrdinaryModel_inner_frame S circle0 side anchor q A D z hz (fun _ : Fin 1 => i) ![d,r]

theorem actualOrdinaryValuePairing_physical
    (G T : CovariantTensor S.bundle 1)
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    actualOrdinaryValuePairingOperator S circle0 side anchor q (actualOrdinaryModelTensor S q G) z
      (actualOrdinaryModelTensor S q T z) =
      let x := (extChartAt (𝓡 4) q).symm z
      ordinaryVolumeDensity S.metricData.metric q z * ∑ i : Fin 4,
        inner ℝ (G x (fun _ => actualParallelEndFrame S.completion nu circle0 side anchor i x))
          (T x (fun _ => actualParallelEndFrame S.completion nu circle0 side anchor i x)) := by
  rw [actualOrdinaryValuePairingOperator_apply]
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact actualOrdinaryModel_inner_frame S circle0 side anchor q G T z hz (fun _ : Fin 1 => i) (fun _ : Fin 1 => i)

theorem actualPhysicalTransposePairing_ordinary (hS : S.GeometryConditions)
    (a : CovariantTensor S.bundle 1) (ha : SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen S.completion side) (hsupp : ∀ x, x ∉ C → a x=0)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hztail : (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side) :
    ordinaryVolumeDensity S.metricData.metric q z *
      actualPhysicalTransposePairing S hS circle0 side anchor a ha C hC hCend hsupp u chi
        ((extChartAt (𝓡 4) q).symm z) =
      -actualOrdinaryJetPairingOperator S circle0 side anchor q
        (actualOrdinaryModelTensor S q (actualSignedBoundarySuspension S (if side then 1 else -1)
          circle0 side anchor u chi)) z
        (actualOrdinaryModelTensor S q
          (actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis a) z) := by
  rw [actualPhysicalTransposePairing_originalFiber S hS circle0 side anchor a ha C hC hCend hsupp u chi _ hztail,
    actualOrdinaryJetPairing_physical S circle0 side anchor q _ _ z hz,mul_neg]

theorem actualPhysicalSourcePairing_ordinary (hS : S.GeometryConditions)
    (a : CovariantTensor S.bundle 1)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hztail : (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side) :
    ordinaryVolumeDensity S.metricData.metric q z *
      actualPhysicalSourcePairing S circle0 side anchor a u w chi chiTime ((extChartAt (𝓡 4) q).symm z) =
      actualOrdinaryValuePairingOperator S circle0 side anchor q
        (actualOrdinaryModelTensor S q (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime)) z
        (actualOrdinaryModelTensor S q a z) := by
  rw [actualPhysicalSourcePairing_originalFiber S hS circle0 side anchor a u w chi chiTime _ hztail,
    actualOrdinaryValuePairing_physical S circle0 side anchor q _ _ z hz]

theorem actualOrdinaryFirstJet_model_of_eqOn
    (a : CovariantTensor S.bundle 1) (ha : SmoothTensor AdjointModel a)
    (T : Model 4 → NormalOneTensor) (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hmodel : EqOn (actualOrdinaryModelTensor S q a) T U) (z : Model 4) (hz : z ∈ U) :
    actualOrdinaryModelTensor S q
      (actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis a) z =
      (fderiv ℝ T z).uncurryLeft+actualOrdinaryLowerTensorOperator S q z (T z) := by
  have he : actualOrdinaryModelTensor S q a =ᶠ[𝓝 z] T := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact hmodel hy
  rw [actualOrdinaryFirstJet_model S q a ha z (hUc hz),he.fderiv_eq,hmodel hz]

theorem actualScalarConstant_derivativeTensor (E : NormalOneTensor) (phi : Model 4 → ℝ)
    (z : Model 4) (hphi : DifferentiableAt ℝ phi z) :
    (fderiv ℝ (fun y => phi y • E) z).uncurryLeft =
      actualCoordinateDerivativeTensor (fun d => fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 4) ℝ d)) E := by
  rw [(hphi.hasFDerivAt.smul_const E).fderiv]
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by funext j; fin_cases j <;> rfl
  have ht : Fin.tail ![v 0,v 1] = fun _ : Fin 1 => v 1 := by funext j; fin_cases j; rfl
  rw [hv,ContinuousLinearMap.uncurryLeft_apply,actualCoordinateDerivativeTensor_apply]
  simp only [Matrix.cons_val_zero,ht,ContinuousLinearMap.smulRight_apply]
  rw [actualModel_directional_sum phi z (v 0)]
  rw [ContinuousMultilinearMap.smul_apply]

theorem actualOrdinaryFirstJet_scalar_test
    (a : CovariantTensor S.bundle 1) (ha : SmoothTensor AdjointModel a)
    (E : NormalOneTensor) (phi : Model 4 → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hmodel : EqOn (actualOrdinaryModelTensor S q a) (fun y => phi y • E) U)
    (z : Model 4) (hz : z ∈ U) :
    actualOrdinaryModelTensor S q
      (actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis a) z =
      actualCoordinateDerivativeTensor (fun d => fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 4) ℝ d)) E+
        phi z • actualOrdinaryLowerTensorOperator S q z E := by
  rw [actualOrdinaryFirstJet_model_of_eqOn S q a ha _ U hU hUc hmodel z hz,
    actualScalarConstant_derivativeTensor E phi z ((hphi.differentiable (by simp)).differentiableAt),map_smul]

#print axioms actualPhysicalTransposePairing_ordinary
#print axioms actualPhysicalSourcePairing_ordinary
#print axioms actualOrdinaryFirstJet_model_of_eqOn
#print axioms actualOrdinaryFirstJet_scalar_test
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryPhysicalTransposeModel
end
