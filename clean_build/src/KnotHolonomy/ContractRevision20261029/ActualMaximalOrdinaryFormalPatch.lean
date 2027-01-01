import KnotHolonomy.ContractRevision20261029.ActualOrdinaryRowSourcePairing
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryTransposeTestGerms
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryCompactCoefficients
import KnotHolonomy.ContractRevision20261029.ActualCompactOrdinaryRowTests
import KnotHolonomy.ContractRevision20261029.ActualMaximalNormalFormalPatch

/-! The original maximal boundary graph supplies its genuine ordinary
formal weak equation. The physical/coordinate patch precedes all frozen
points, original maximal pairs and tests. No ordinary H1 is an input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualMaximalOrdinaryFormalPatch
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeFredholm NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryMaximalL2 ActualOrdinaryLowerRows
open ActualOrdinaryRowFormalIdentification ActualOrdinaryTransposeScalarKernel
open ActualOrdinaryTransposeCompactSupport ActualOrdinaryTransposeTestGerms
open ActualOrdinaryReferenceGreen ActualOrdinaryMaximalWeakIntegral ActualOrdinaryRowSourcePairing
open ActualOrdinaryCompactCoefficients ActualCompactOrdinaryRowTests ActualMaximalNormalFormalPatch
open ActualSupportedEndSuspension ActualSupportedEndSource ActualScalarTestCovariantReadout
open ActualFiniteFormalAdjointIdentification ActualCoefficientDualTests

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem exists_actualMaximalOrdinaryFormalPatch
    (q : ASDGeometry.Complement S.completion) (hqtail : q ∈ actualPhysicalTailSet S side) :
    ∃ U : Set (Model 4), IsOpen U ∧ extChartAt (𝓡 4) q q ∈ U ∧
      U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      (∀ z ∈ U, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side) ∧
      ∀ (z0 : Model 4), z0 ∈ (extChartAt (𝓡 4) q).target →
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        ∀ (r : Fin 4) (out : Fin ASDDomains.coefficientDimension)
          (psi : Model 4 → ℝ), ContDiff ℝ ∞ psi → HasCompactSupport psi → tsupport psi ⊆ U →
          (∫ x, ∑ i : Fin 4 × Fin ASDDomains.coefficientDimension,
            actualOrdinaryFrozenScalarValue S q z0
              (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi) i.1 i.2 x *
              finiteFormalTranspose (actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
                (actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2) psi
                (EuclideanSpace.basisFun (Fin 4) ℝ) x) =
            ∫ x, actualOrdinaryScalarSourceRows S q z0
              (actualSignedEndScalarSource S (if side then 1 else -1) side anchor u w chi chiTime)
              (actualSignedEndTwoSource S (if side then 1 else -1) circle0 side anchor u w chi chiTime)
              r out x * psi x := by
  obtain ⟨Z,hZ,V,hV,hqV,hVtail,hZV,U,hU,hqU,hUQ,hUV,hrow⟩ :=
    exists_actualCompactOrdinaryRowTests S circle0 side anchor q hqtail
  refine ⟨U,hU,hqU,hUQ,(fun z hz => hVtail (hUV z hz)),?_⟩
  intro z0 hz0 u w chi chiTime hchi hchiTime hcchi huw hschi r out psi hpsi hpc hps
  let vpsi := actualScalarCoefficientTest out psi
  have hvpsi : ContDiff ℝ ∞ vpsi := actualScalarCoefficientTest_contDiff out psi hpsi
  have hvpsic : HasCompactSupport vpsi := actualScalarCoefficientTest_compact out psi hpc
  have hvps : tsupport vpsi ⊆ tsupport psi := actualScalarCoefficientTest_support out psi
  obtain ⟨f,hf,F,hF,hself,C,hC,hCV,hfC,hFC,himage,hread⟩ :=
    hrow z0 r vpsi hvpsi hvpsic (hvps.trans hps)
  have hCP : C ⊆ (extChartAt (𝓡 4) q).symm '' tsupport psi := by
    rw [himage]
    exact image_mono hvps
  have hfP : ∀ x ∉ (extChartAt (𝓡 4) q).symm '' tsupport psi, f x = 0 :=
    fun x hx => hfC x (fun hh => hx (hCP hh))
  have hFP : ∀ x ∉ (extChartAt (𝓡 4) q).symm '' tsupport psi, F x = 0 :=
    fun x hx => hFC x (fun hh => hx (hCP hh))
  let f0 := actualSectionZeroTensor S.bundle f
  let F2 : CovariantTensor S.bundle 2 := fun x => (F x).toContinuousMultilinearMap
  have hf0P : ∀ x ∉ (extChartAt (𝓡 4) q).symm '' tsupport psi, f0 x = 0 := by
    intro x hx
    apply ContinuousMultilinearMap.ext
    intro v
    change f x = 0
    exact hfP x hx
  have hF2P : ∀ x ∉ (extChartAt (𝓡 4) q).symm '' tsupport psi, F2 x = 0 := by
    intro x hx
    change (F x).toContinuousMultilinearMap = 0
    rw [hFP x hx]
    rfl
  let eta := actualOrdinaryCompactCoefficient S q (tsupport psi) f0 Fin.elim0
  let Theta := fun c d => actualOrdinaryCompactCoefficient S q (tsupport psi) F2 ![c,d]
  have hPQ := hps.trans hUQ
  have heta := actualOrdinaryCompactCoefficient_smooth_compact S q (tsupport psi) hpc hPQ f0
    (actualSectionZeroTensor_smooth S.bundle S.adjoint f hf) hf0P Fin.elim0
  have hTheta (c d : Fin 4) := actualOrdinaryCompactCoefficient_smooth_compact S q (tsupport psi)
    hpc hPQ F2 hF hF2P ![c,d]
  have hetas : tsupport eta ⊆ tsupport psi := heta.2.2
  have hThetas (c d : Fin 4) : tsupport (Theta c d) ⊆ tsupport psi := (hTheta c d).2.2
  have hetaRead (x : Model 4) (hx : x ∈ U) : eta x = ordinaryTensorCoefficient S q f0 Fin.elim0 x :=
    actualOrdinaryCompactCoefficient_eq S q (tsupport psi) hPQ f0 hf0P Fin.elim0 x (hUQ hx)
  have hThetaRead (x : Model 4) (hx : x ∈ U) (c d : Fin 4) :
      Theta c d x = ordinaryTensorCoefficient S q F2 ![c,d] x :=
    actualOrdinaryCompactCoefficient_eq S q (tsupport psi) hPQ F2 hF2P ![c,d] x (hUQ hx)
  have hformal (j : Fin 4) (input : Fin ASDDomains.coefficientDimension) :=
    actualOrdinaryRowKernel_formalTranspose S q z0 U hU hUQ r out psi hpsi hpc hps f F eta Theta
      heta.1 (fun c d => (hTheta c d).1) hetas hThetas hetaRead hThetaRead hread j input
  have hw := actualMaximalGraph_ordinary_compact_integral S hS circle0 side anchor q (tsupport psi)
    hpc hPQ Z hZ V hVtail hZV (fun z hz => hUV z (hps hz)) f hf F hF hself hfP hFP
    u w chi chiTime hchi hchiTime hcchi huw hschi
  let A := actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi
  let value := fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) x =>
    actualOrdinaryFrozenScalarValue S q z0 A i.1 i.2 x
  let formal := fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
    finiteFormalTranspose (actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
      (actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2) psi (EuclideanSpace.basisFun (Fin 4) ℝ)
  let source := actualOrdinaryScalarSourceRows S q z0
    (actualSignedEndScalarSource S (if side then 1 else -1) side anchor u w chi chiTime)
    (actualSignedEndTwoSource S (if side then 1 else -1) circle0 side anchor u w chi chiTime) r out
  have hLzero : ∀ x, x ∉ tsupport psi → (∑ i, value i x * formal i x) = 0 := by
    intro x hx
    simp only [formal,finiteFormalTranspose_zero_of_notMem_tsupport _ _ psi _ x hx,mul_zero,Finset.sum_const_zero]
  have hRzero : ∀ x, x ∉ tsupport psi → source x * psi x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]
  have hleft (x : Model 4) (hx : x ∈ tsupport psi) :
      (∑ i, value i x * formal i x) = actualOrdinaryEndTranspose S circle0 side anchor q u chi f F x := by
    have hxQ := hPQ hx
    let v := fun b => ordinaryTensorCoefficient S q A (fun _ => b)
    have hg := actualOrdinaryWeightedTranspose_test_germ S q v eta
      (ordinaryTensorCoefficient S q f0 Fin.elim0) Theta
      (fun c d => ordinaryTensorCoefficient S q F2 ![c,d]) x
      (actualOrdinaryCompactCoefficient_germ S q (tsupport psi) hPQ f0 hf0P Fin.elim0 x hxQ)
      (fun c d => actualOrdinaryCompactCoefficient_germ S q (tsupport psi) hPQ F2 hF2P ![c,d] x hxQ)
    change _ = actualOrdinaryWeightedTranspose S q v
      (ordinaryTensorCoefficient S q f0 Fin.elim0) (fun c d => ordinaryTensorCoefficient S q F2 ![c,d]) x
    rw [← hg,actualOrdinaryWeightedTranspose_frozen_expansion S q z0 hz0,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro input _
    rw [actualOrdinaryFrozenArray_repr S q z0 x hxQ A j input,hformal j input (hps hx)]
  change (∫ x, ∑ i, value i x * formal i x) = ∫ x, source x * psi x
  calc
    _ = ∫ x in tsupport psi, ∑ i, value i x * formal i x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hLzero).symm
    _ = ∫ x in tsupport psi, actualOrdinaryEndTranspose S circle0 side anchor q u chi f F x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hpc.isCompact.measurableSet] with x hx
      exact hleft x hx
    _ = ∫ x in tsupport psi, actualOrdinaryEndSource S circle0 side anchor q u w chi chiTime f F x := hw.2.2
    _ = ∫ x in tsupport psi, source x * psi x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hpc.isCompact.measurableSet] with x hx
      exact actualOrdinaryEndSource_row S hS circle0 side anchor q z0 x (hPQ hx)
        (hVtail (hUV x (hps hx))) u w chi chiTime f F r out psi (hread x (hPQ hx) (hps hx)).1
        (hread x (hPQ hx) (hps hx)).2
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hRzero

#print axioms exists_actualMaximalOrdinaryFormalPatch
end KnotHolonomy.ContractRevision20261029.ActualMaximalOrdinaryFormalPatch
end
