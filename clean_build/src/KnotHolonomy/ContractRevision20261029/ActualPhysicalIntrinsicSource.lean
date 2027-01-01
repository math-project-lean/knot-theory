import KnotHolonomy.ContractRevision20261029.ActualPhysicalTargetTransposeContraction
import KnotHolonomy.ContractRevision20261029.ActualNormalFullSourcePairing

/-! Decode the SAME full source of the maximal weak pairing into the
original physical scalar and selfdual two-form. The scalar sign and
one-half electric inverse are explicit. The target-dual test then has
the original scalar-plus-ORDERED-two-tensor pairing, without a new source. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalIntrinsicSource
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndSmoothOneForm NativeEndParameterGeometry NativeEndTranslation
open NativeProductEndAdjointFrame NativeProductEndTangentBasis
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2
open ActualPhysicalTargetTestConstruction ActualPhysicalTargetTransposeContraction
open ActualSelfDualNativeFirstJet ActualParallelTimeSelfDualAlgebra
open ActualPhysicalMaximalWeakPairing ActualNormalFullSourcePairing ActualSupportedEndSuspension
open ActualProductEndTargetInverse ActualEndSmoothTestReadout ActualEndSignedL2Readback

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool)

def actualFullSourceScalarAt
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (p : NativeEndProduct K side) : Fiber S.bundle (nativeProductEndPoint S.completion side p) :=
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  (nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp).symm
    (actualScalarSignCoordinates (if side then 1 else -1)
      (actualConeProductSource _ u w chi chiTime (if side then 1 else -1) (p.1,p.2.val)) 0)

def actualFullSourceTwoFormAt
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    TangentSpace (𝓡 4) (nativeProductEndPoint S.completion side p) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle (nativeProductEndPoint S.completion side p) :=
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  actualProductEndSelfDualFromElectric S.completion nu z0 side (p.1.val,p.2) hp S.bundle
    S.metricData hS.metric ht
    (actualScalarSignCoordinates (if side then 1 else -1)
      (actualConeProductSource _ u w chi chiTime (if side then 1 else -1) (p.1,p.2.val)))

theorem actualFullSourceTwoFormAt_selfDual
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    ASDGeometry.hodgeAt S.completion S.metricData.metric (nativeProductEndPoint S.completion side p)
      (actualFullSourceTwoFormAt S hS z0 side u w chi chiTime p ht) =
        actualFullSourceTwoFormAt S hS z0 side u w chi chiTime p ht :=
  actualProductEndSelfDualFromElectric_selfDual S.completion nu z0 side (p.1.val,p.2)
    ((nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property)
    S.bundle S.metricData hS.metric ht _

include hS in
theorem actualFullSourceEncoding_targetDualCoefficients
    (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) (i : Fin 4) :
    let q := nativeProductEndPoint S.completion side p
    let e := fun j => actualParallelEndFrame S.completion nu z0 side anchor j q
    actualPhysicalFullSourceEncoding S z0 side anchor u w chi chiTime q (fun _ : Fin 1 => e i) =
      (if i = 0 then (1 : ℝ) else 0) • actualFullSourceScalarAt S side u w chi chiTime p +
        (2 : ℝ) • actualFullSourceTwoFormAt S hS z0 side u w chi chiTime p ht ![e 0,e i] := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let H := nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
  let c : ℝ := if side then 1 else -1
  have hc : c*c=1 := by cases side <;> norm_num [c]
  let v := actualScalarSignCoordinates c
    (actualConeProductSource _ u w chi chiTime c (p.1,p.2.val))
  have hv (j : Fin 4) : actualPhysicalFullSourceEncoding S z0 side anchor u w chi chiTime
      (nativeProductEndPoint S.completion side p)
      (fun _ : Fin 1 => actualParallelEndFrame S.completion nu z0 side anchor j
        (nativeProductEndPoint S.completion side p)) = H.symm (v j) := by
    apply H.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    simp only [actualParallelEndFrame_atPoint]
    exact actualSignedReconstruction_endCoefficient S hS z0 side anchor c hc
      (fun p => actualConeProductSource _ u w chi chiTime c (p.1,p.2.val)) p ht j
  dsimp only
  rw [hv]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [if_pos rfl,one_smul,actualTwoForm_diagonal,smul_zero,add_zero]
    rfl
  · simp only [Fin.succ_ne_zero,if_false,zero_smul,zero_add]
    simp only [actualFullSourceTwoFormAt,actualParallelEndFrame_atPoint]
    erw [actualProductEndSelfDualFromElectric_electric]
    rw [smul_smul,show (2 : ℝ)*(1/2)=1 by norm_num,one_smul]

include hS in
theorem actualPhysicalSourcePairing_targetDual
    (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val)
    (Z : ASDConfiguration.VectorField (G := S.completion))
    (heZ : Z (nativeProductEndPoint S.completion side p) =
      actualParallelEndFrame S.completion nu z0 side anchor 0 (nativeProductEndPoint S.completion side p))
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle)
    (hself : ASDGeometry.hodgeAt S.completion S.metricData.metric
      (nativeProductEndPoint S.completion side p) (F (nativeProductEndPoint S.completion side p)) =
        F (nativeProductEndPoint S.completion side p)) :
    let q := nativeProductEndPoint S.completion side p
    let e := fun j => actualParallelEndFrame S.completion nu z0 side anchor j q
    actualPhysicalSourcePairing S z0 side anchor
      (actualTargetDualTestOneForm S.bundle S.metricData.metric Z f F) u w chi chiTime q =
      inner ℝ (actualFullSourceScalarAt S side u w chi chiTime p) (f q) +
        ∑ d : Fin 4, ∑ i : Fin 4,
          inner ℝ (actualFullSourceTwoFormAt S hS z0 side u w chi chiTime p ht ![e d,e i])
            (F q ![e d,e i]) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  let q := nativeProductEndPoint S.completion side p
  let e := fun j => actualParallelEndFrame S.completion nu z0 side anchor j q
  let B := actualFullSourceTwoFormAt S hS z0 side u w chi chiTime p ht
  have hm (i : Fin 4) : S.metricData.metric.tensor q (e 0) (e i) =
      (if i = 0 then (1 : ℝ) else 0) := by
    simpa only [eq_comm] using
      (actualParallelEndFrame_metric_germ S.completion nu z0 side anchor S.metricData hS.metric p ht 0 i).self_of_nhds
  have ha (i : Fin 4) : actualTargetDualTestOneForm S.bundle S.metricData.metric Z f F q
      (fun _ : Fin 1 => e i) =
      (if i = 0 then (1 : ℝ) else 0) • f q + (2 : ℝ) • F q ![e 0,e i] := by
    rw [actualTargetDualTestOneForm_apply,heZ,hm]
  have hBself := actualFullSourceTwoFormAt_selfDual S hS z0 side u w chi chiTime p ht
  have hB := actualPhysicalSelfDualFrame_highRows S hS z0 side anchor p ht B hBself
  have hF := actualPhysicalSelfDualFrame_highRows S hS z0 side anchor p ht (F q) hself
  rw [actualPhysicalSourcePairing_originalFiber S hS z0 side anchor _ u w chi chiTime q ⟨p,ht,rfl⟩]
  trans ∑ i : Fin 4, inner ℝ
    ((if i = 0 then (1 : ℝ) else 0) • actualFullSourceScalarAt S side u w chi chiTime p +
      (2 : ℝ) • B ![e 0,e i])
    ((if i = 0 then (1 : ℝ) else 0) • f q + (2 : ℝ) • F q ![e 0,e i])
  · apply Finset.sum_congr rfl
    intro i _
    have hb := actualFullSourceEncoding_targetDualCoefficients S hS z0 side anchor u w chi chiTime p ht i
    dsimp only at hb
    erw [hb]
    rw [ha]
  exact actualParallelTimeSelfDual_pairing_of_rows (if side then 1 else -1)
    (by cases side <;> norm_num) (actualFullSourceScalarAt S side u w chi chiTime p) (f q)
    (fun d i => B ![e d,e i]) (fun d i => F q ![e d,e i])
    (fun i => actualTwoForm_diagonal B (e i)) (fun i j => actualTwoForm_skew B (e i) (e j))
    hB.1 hB.2.1 hB.2.2
    (fun i => actualTwoForm_diagonal (F q) (e i)) (fun i j => actualTwoForm_skew (F q) (e i) (e j))
    hF.1 hF.2.1 hF.2.2

#print axioms actualFullSourceTwoFormAt_selfDual
#print axioms actualFullSourceEncoding_targetDualCoefficients
#print axioms actualPhysicalSourcePairing_targetDual
end KnotHolonomy.ContractRevision20261029.ActualPhysicalIntrinsicSource
end
