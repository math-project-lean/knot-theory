import KnotHolonomy.ContractRevision20261029.ActualNormalTransposeCovariantPairing
import KnotHolonomy.ContractRevision20261029.ActualRoughEndNormalL2

/-! The entire original source has the SAME exact normal-coordinate
pairing and local L2 carrier. The rank-one object below is only the
already used signed four-coordinate encoding of that source. The
original rank-zero/rank-two target and its selfdual factor one half
are unchanged. In particular this file does not identify an arbitrary
one-form source with the original target without its readout. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalFullSourcePairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndSmoothOneForm NativeEndTranslation
open NativeEndParameterGeometry NativeProductEndTangentBasis NativeProductEndAdjointFrame
open NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndOneFormReadout
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2
open ActualEndSmoothTestReadout ActualEndSignedL2Readback ActualEndSuspensionTensor
open ActualSupportedEndSuspension ActualPhysicalMaximalWeakPairing ActualRoughEndNormalL2
open ActualNormalTransposeCovariantPairing

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

def actualPhysicalFullSourceEncoding
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ) :
    CovariantTensor S.bundle 1 :=
  actualEndTailZeroExtension S side (actualEndReconstructedTensor S z₀ side anchor
    (fun p => actualScalarSignCoordinates (if side then 1 else -1)
      (actualConeProductSource _ u w chi chiTime (if side then 1 else -1) (p.1,p.2.val))))

include hS in
theorem actualSignedReconstruction_endCoefficient
    (c : ℝ) (hc : c*c=1) (v : NativeEndProduct K side → RealForm)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) (i : Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
    nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
      ((actualEndTailZeroExtension S side (actualEndReconstructedTensor S z₀ side anchor
          (fun r => actualScalarSignCoordinates c (v r))))
        (ASDGeometry.endPoint S.completion side (p.1.val,p.2) hp)
        (fun _ : Fin 1 => actualProductEndFrame S.completion nu z₀ side (p.1.val,p.2) hp i)) =
      actualScalarSignCoordinates c (v p) i := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let T := actualEndReconstructedTensor S z₀ side anchor (fun r => actualScalarSignCoordinates c (v r))
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  have h := congrArg (actualScalarSignCoordinates c)
    (actualEndSignedReconstructedTensor_readback S hS c hc z₀ side anchor v p ht)
  change actualScalarSignCoordinates c (actualScalarSignCoordinates c
    (actualOneFormCoordinates S.completion nu z₀ side (p.1.val,p.2) hp S.bundle
      (oneFormLinear T (nativeProductEndPoint S.completion side p)))) = _ at h
  rw [actualScalarSignCoordinates_involutive c hc] at h
  have hi := congrArg (fun v : RealForm => v i) h
  simp only [actualOneFormCoordinates,PiLp.toLp_apply] at hi
  erw [oneFormLinear_apply] at hi
  dsimp only
  erw [actualEndTailZeroExtension_atPoint S side _ p ht]
  exact hi

include hS in
theorem actualPhysicalSourcePairing_atPoint_originalFiber
    (a : CovariantTensor S.bundle 1)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
    let q := ASDGeometry.endPoint S.completion side (p.1.val,p.2) hp
    let e := actualProductEndFrame S.completion nu z₀ side (p.1.val,p.2) hp
    actualPhysicalSourcePairing S z₀ side anchor a u w chi chiTime q =
      ∑ i : Fin 4, inner ℝ
        (actualPhysicalFullSourceEncoding S z₀ side anchor u w chi chiTime q (fun _ : Fin 1 => e i))
        (a q (fun _ : Fin 1 => e i)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  let c : ℝ := if side then 1 else -1
  have hc : c*c=1 := by cases side <;> norm_num [c]
  erw [actualPhysicalSourcePairing_atPoint S hS z₀ side anchor a u w chi chiTime p ht]
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let v := actualOneFormCoordinates S.completion nu z₀ side (p.1.val,p.2) hp S.bundle
    (oneFormLinear a (nativeProductEndPoint S.completion side p))
  change inner ℝ (actualConeProductSource _ u w chi chiTime c (p.1,p.2.val))
    (actualScalarSignCoordinates c v) = _
  rw [← actualScalarSignCoordinates_inner c hc _ (actualScalarSignCoordinates c v),
    actualScalarSignCoordinates_involutive c hc v,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← actualSignedReconstruction_endCoefficient S hS z₀ side anchor c hc
    (fun p => actualConeProductSource _ u w chi chiTime c (p.1,p.2.val)) p ht i]
  dsimp only [v,actualOneFormCoordinates]
  erw [oneFormLinear_apply]
  rw [LinearIsometryEquiv.inner_map_map]
  rfl

include hS in
theorem actualPhysicalSourcePairing_originalFiber
    (a : CovariantTensor S.bundle 1)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ actualPhysicalTailSet S side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let e := fun i => actualParallelEndFrame S.completion nu z₀ side anchor i q
    actualPhysicalSourcePairing S z₀ side anchor a u w chi chiTime q =
      ∑ i : Fin 4, inner ℝ
        (actualPhysicalFullSourceEncoding S z₀ side anchor u w chi chiTime q (fun _ : Fin 1 => e i))
        (a q (fun _ : Fin 1 => e i)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨p,ht,rfl⟩ := hq
  dsimp only
  simp only [actualParallelEndFrame_atPoint]
  exact actualPhysicalSourcePairing_atPoint_originalFiber S hS z₀ side anchor a u w chi chiTime p ht

include hS in
theorem actualPhysicalSourcePairing_normal
    (s : Completion.Surface disk) (a : CovariantTensor S.bundle 1)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) :
    let L := actualNormalEndFrameVector S hS s z₀ side anchor z
    actualPhysicalSourcePairing S z₀ side anchor a u w chi chiTime
        (coverPoint nu (S.atlas.charts s).chart z) =
      ∑ i : Fin 4, inner ℝ
        (nativeNormalTensorPullback S s (actualPhysicalFullSourceEncoding S z₀ side anchor u w chi chiTime)
          z.val (fun _ : Fin 1 => L i))
        (nativeNormalTensorPullback S s a z.val (fun _ : Fin 1 => L i)) := by
  dsimp only
  rw [actualPhysicalSourcePairing_originalFiber S hS z₀ side anchor a u w chi chiTime _ hztail]
  apply Finset.sum_congr rfl
  intro i hi
  exact (actualNormalTensorPullback_inner_preimage S hS s
    (actualPhysicalFullSourceEncoding S z₀ side anchor u w chi chiTime) a z
    (fun _ : Fin 1 => actualParallelEndFrame S.completion nu z₀ side anchor i
      (coverPoint nu (S.atlas.charts s).chart z))
    (fun _ : Fin 1 => actualParallelEndFrame S.completion nu z₀ side anchor i
      (coverPoint nu (S.atlas.charts s).chart z))).symm

include hS in
theorem actualPhysicalFullSourceEncoding_normal_compact_memLp
    (s : Completion.Surface disk)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    MemLp (nativeNormalTensorPullback S s
      (actualPhysicalFullSourceEncoding S z₀ side anchor u w chi chiTime)) 2
        (volume.restrict P) :=
  actualSignedFullSource_normal_compact_memLp S hS s (if side then 1 else -1)
    (by cases side <;> norm_num) z₀ side anchor u w chi chiTime hchi hchiTime hcchi P hP hsub

#print axioms actualSignedReconstruction_endCoefficient
#print axioms actualPhysicalSourcePairing_normal
#print axioms actualPhysicalFullSourceEncoding_normal_compact_memLp
end KnotHolonomy.ContractRevision20261029.ActualNormalFullSourcePairing
end
