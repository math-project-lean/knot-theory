import KnotHolonomy.ContractRevision20261029.ActualOrdinaryCovariantModel
import KnotHolonomy.ContractRevision20261029.ActualFiniteCovariantTensorTests

/-! Literal original ordinary-chart transpose pairings. Compact L2 of
the SAME rough field supplies every finite flux and full B/LC lower
coefficient, using the actual end-frame lift and original volume density. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryTransposePairings
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeEndParameterGeometry
open ActualSupportedEndSuspension ActualOrdinaryEndFrame ActualOrdinaryCovariantModel
open ActualOrdinaryRankTwoGreen ActualOrdinaryRankTwoIntegration ActualPhysicalTransposeJetMatrix
open ActualNormalTransposeScalarFlux ActualNormalTransposePairingOperators ActualNormalFrameTensorL2
open ActualFiniteCovariantTensorTests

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

def actualOrdinaryJetPairingOperator (A : Model 4 → NormalOneTensor) (z : Model 4) :
    NormalTwoTensor →L[ℝ] ℝ :=
  let L := actualOrdinaryEndFrame S circle0 side anchor q z
  ordinaryVolumeDensity S.metricData.metric q z •
    ∑ r : Fin 4, ∑ d : Fin 4, ∑ i : Fin 4,
      actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d •
        (innerSL ℝ (A z (fun _ => L i))).comp
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Model 4) AdjointModel ![L d,L r])

def actualOrdinaryValuePairingOperator (G : Model 4 → NormalOneTensor) (z : Model 4) :
    NormalOneTensor →L[ℝ] ℝ :=
  let L := actualOrdinaryEndFrame S circle0 side anchor q z
  ordinaryVolumeDensity S.metricData.metric q z •
    ∑ i : Fin 4, (innerSL ℝ (G z (fun _ => L i))).comp
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) AdjointModel (fun _ => L i))

theorem actualOrdinaryJetPairingOperator_apply (A : Model 4 → NormalOneTensor) (z : Model 4)
    (D : NormalTwoTensor) :
    actualOrdinaryJetPairingOperator S circle0 side anchor q A z D =
      let L := actualOrdinaryEndFrame S circle0 side anchor q z
      ordinaryVolumeDensity S.metricData.metric q z *
        ∑ r : Fin 4, ∑ d : Fin 4, ∑ i : Fin 4,
          actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d *
            inner ℝ (A z (fun _ => L i)) (D ![L d,L r]) := by
  simp [actualOrdinaryJetPairingOperator,ContinuousLinearMap.comp_apply]

theorem actualOrdinaryValuePairingOperator_apply (G : Model 4 → NormalOneTensor) (z : Model 4)
    (T : NormalOneTensor) :
    actualOrdinaryValuePairingOperator S circle0 side anchor q G z T =
      let L := actualOrdinaryEndFrame S circle0 side anchor q z
      ordinaryVolumeDensity S.metricData.metric q z *
        ∑ i : Fin 4, inner ℝ (G z (fun _ => L i)) (T (fun _ => L i)) := by
  simp [actualOrdinaryValuePairingOperator,ContinuousLinearMap.comp_apply]

theorem actualOrdinaryFrame_tensor_inner_locallyL2 {p k : ℕ}
    (hS : S.GeometryConditions) (U : Set (Model 4))
    (hUc : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hUtail : ∀ z ∈ U, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (R : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin k => Model 4) AdjointModel)
    (hT : ∀ P, IsCompact P → P ⊆ U → MemLp T 2 (volume.restrict P))
    (hR : ContinuousOn R U) (index : Fin p → Fin 4) (other : Fin k → Fin 4) :
    LocallyL2 U (fun z => inner ℝ
      (T z (fun a => actualOrdinaryEndFrame S circle0 side anchor q z (index a)))
      (R z (fun a => actualOrdinaryEndFrame S circle0 side anchor q z (other a)))) := by
  intro P hP hPU
  let L := actualOrdinaryEndFrame S circle0 side anchor q
  have hl : ContinuousOn L P := continuousOn_pi.mpr (fun i =>
    (actualOrdinaryEndFrame_contDiffOn S hS circle0 side anchor q U hUc hUtail i).continuousOn.mono hPU)
  obtain ⟨B,hB⟩ := hP.exists_bound_of_continuousOn hl
  exact boundedFrame_tensor_inner_memLp P hP L (max B 0) (le_max_right _ _)
    (hl.aestronglyMeasurable (μ := volume) hP.measurableSet)
    (fun z hz i => (norm_le_pi_norm (L z) i).trans ((hB z hz).trans (le_max_left _ _)))
    T R (hT P hP hPU) (hR.mono hPU) index other

theorem actualOrdinaryJetPairing_locallyL2 (hS : S.GeometryConditions)
    (U : Set (Model 4)) (hUc : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hUtail : ∀ z ∈ U, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side)
    (A : Model 4 → NormalOneTensor) (R : Model 4 → NormalTwoTensor)
    (hA : ∀ P, IsCompact P → P ⊆ U → MemLp A 2 (volume.restrict P))
    (hR : ContinuousOn R U) :
    LocallyL2 U (fun z => actualOrdinaryJetPairingOperator S circle0 side anchor q A z (R z)) := by
  have hs : LocallyL2 U (fun z => ∑ r : Fin 4, ∑ d : Fin 4, ∑ i : Fin 4,
      actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d *
        inner ℝ (A z (fun _ => actualOrdinaryEndFrame S circle0 side anchor q z i))
          (R z ![actualOrdinaryEndFrame S circle0 side anchor q z d,
            actualOrdinaryEndFrame S circle0 side anchor q z r])) := by
    intro P hP hPU
    apply memLp_finsetSum
    intro r _
    apply memLp_finsetSum
    intro d _
    apply memLp_finsetSum
    intro i _
    have hh := actualOrdinaryFrame_tensor_inner_locallyL2 S circle0 side anchor q hS U hUc hUtail
      A R hA hR (fun _ : Fin 1 => i) ![d,r] P hP hPU
    have he (z : Model 4) : (fun a : Fin 2 => actualOrdinaryEndFrame S circle0 side anchor q z (![d,r] a)) =
        ![actualOrdinaryEndFrame S circle0 side anchor q z d,
          actualOrdinaryEndFrame S circle0 side anchor q z r] := by
      funext a
      fin_cases a <;> rfl
    simpa only [he] using hh.const_mul (actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d)
  simpa only [actualOrdinaryJetPairingOperator_apply] using
    nativeLocallyL2_mul_continuousOn U _ (ordinaryVolumeDensity S.metricData.metric q) hs
      ((ordinaryVolumeDensity_contDiffOn S.metricData.metric q).continuousOn.mono (fun _ hz => (hUc hz).1))

theorem actualOrdinaryValuePairing_locallyL2 (hS : S.GeometryConditions)
    (U : Set (Model 4)) (hUc : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hUtail : ∀ z ∈ U, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side)
    (G : Model 4 → NormalOneTensor) (R : Model 4 → NormalOneTensor)
    (hG : ∀ P, IsCompact P → P ⊆ U → MemLp G 2 (volume.restrict P))
    (hR : ContinuousOn R U) :
    LocallyL2 U (fun z => actualOrdinaryValuePairingOperator S circle0 side anchor q G z (R z)) := by
  have hs : LocallyL2 U (fun z => ∑ i : Fin 4,
      inner ℝ (G z (fun _ => actualOrdinaryEndFrame S circle0 side anchor q z i))
        (R z (fun _ => actualOrdinaryEndFrame S circle0 side anchor q z i))) := by
    intro P hP hPU
    apply memLp_finsetSum
    intro i _
    exact actualOrdinaryFrame_tensor_inner_locallyL2 S circle0 side anchor q hS U hUc hUtail
      G R hG hR (fun _ : Fin 1 => i) (fun _ : Fin 1 => i) P hP hPU
  simpa only [actualOrdinaryValuePairingOperator_apply] using
    nativeLocallyL2_mul_continuousOn U _ (ordinaryVolumeDensity S.metricData.metric q) hs
      ((ordinaryVolumeDensity_contDiffOn S.metricData.metric q).continuousOn.mono (fun _ hz => (hUc hz).1))

theorem actualOrdinaryTranspose_coefficients_locallyL2 (hS : S.GeometryConditions)
    (U : Set (Model 4)) (hUc : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hUtail : ∀ z ∈ U, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side)
    (A G : Model 4 → NormalOneTensor)
    (hA : ∀ P, IsCompact P → P ⊆ U → MemLp A 2 (volume.restrict P))
    (hG : ∀ P, IsCompact P → P ⊆ U → MemLp G 2 (volume.restrict P)) (E : NormalOneTensor) :
    (∀ a, LocallyL2 U (fun z => actualTensorPrincipalFlux
      (actualOrdinaryJetPairingOperator S circle0 side anchor q A z) E a)) ∧
    LocallyL2 U (fun z => actualOrdinaryJetPairingOperator S circle0 side anchor q A z
      (actualOrdinaryLowerTensorOperator S q z E)) ∧
    LocallyL2 U (fun z => actualOrdinaryValuePairingOperator S circle0 side anchor q G z E) := by
  refine ⟨fun a => ?_,?_,?_⟩
  · exact actualOrdinaryJetPairing_locallyL2 S circle0 side anchor q hS U hUc hUtail A
      (fun _ => actualCoordinateDerivativeTensor (fun d => if d=a then 1 else 0) E) hA continuousOn_const
  · exact actualOrdinaryJetPairing_locallyL2 S circle0 side anchor q hS U hUc hUtail A
      (fun z => actualOrdinaryLowerTensorOperator S q z E) hA
        (((actualOrdinaryLowerTensorOperator_contDiffOn S q).clm_apply contDiffOn_const).continuousOn.mono hUc)
  · exact actualOrdinaryValuePairing_locallyL2 S circle0 side anchor q hS U hUc hUtail G
      (fun _ => E) hG continuousOn_const

#print axioms actualOrdinaryJetPairingOperator_apply
#print axioms actualOrdinaryFrame_tensor_inner_locallyL2
#print axioms actualOrdinaryTranspose_coefficients_locallyL2
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryTransposePairings
end
