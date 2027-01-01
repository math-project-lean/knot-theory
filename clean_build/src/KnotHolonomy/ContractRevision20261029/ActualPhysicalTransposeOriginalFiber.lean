import KnotHolonomy.ContractRevision20261029.ActualPhysicalTransposeFluxPairing

set_option maxRecDepth 8192

/-! Remove the actual end Hilbert frame from the finite weak pairing.
Both factors are literal values in the SAME original physical fiber:
the original signed rough suspension and the genuine smooth-test first
jet. The statement requires no derivative of the rough suspension. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalTransposeOriginalFiber
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndSmoothOneForm NativeEndTranslation
open NativeEndParameterGeometry NativeProductEndTangentBasis NativeProductEndAdjointFrame
open NativeFirstJetCurvature NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndOneFormReadout
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2
open ActualPhysicalEndTranspose ActualPhysicalEndWeakTest ActualEndSmoothTestReadout
open ActualEndSignedL2Readback ActualPhysicalTransposeJetMatrix ActualSupportedEndSuspension
open ActualPhysicalMaximalWeakPairing ActualPhysicalTransposeFluxPairing

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

include hS in
theorem actualSignedBoundarySuspension_endCoefficient
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) (i : Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
    nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
      (actualSignedBoundarySuspension S (if side then 1 else -1) z₀ side anchor u chi
        (ASDGeometry.endPoint S.completion side (p.1.val,p.2) hp)
        (fun _ : Fin 1 => actualProductEndFrame S.completion nu z₀ side (p.1.val,p.2) hp i)) =
      actualScalarSignCoordinates (if side then 1 else -1)
        (actualConeProductField _ u chi (p.1,p.2.val)) i := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let c : ℝ := if side then 1 else -1
  have hc : c*c=1 := by cases side <;> norm_num [c]
  let alpha := actualSignedBoundarySuspension S c z₀ side anchor u chi
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  have h := congrArg (actualScalarSignCoordinates c)
    (actualSignedBoundarySuspension_readback S hS c hc z₀ side anchor u chi p ht)
  change actualScalarSignCoordinates c (actualScalarSignCoordinates c
    (actualOneFormCoordinates S.completion nu z₀ side (p.1.val,p.2) hp S.bundle
      (oneFormLinear alpha (nativeProductEndPoint S.completion side p)))) = _ at h
  rw [actualScalarSignCoordinates_involutive c hc] at h
  have hi := congrArg (fun v : RealForm => v i) h
  simp only [actualOneFormCoordinates,PiLp.toLp_apply] at hi
  erw [oneFormLinear_apply] at hi
  exact hi

theorem actualPhysicalTransposePairing_atPoint_originalFiber
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen S.completion side) (hsupp : ∀ q, q ∉ C → a q = 0)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
    let q := ASDGeometry.endPoint S.completion side (p.1.val,p.2) hp
    let e := actualProductEndFrame S.completion nu z₀ side (p.1.val,p.2) hp
    let alpha := actualSignedBoundarySuspension S (if side then 1 else -1) z₀ side anchor u chi
    let J := actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis a
    actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi q =
      -(∑ r : Fin 4, ∑ d : Fin 4, ∑ i : Fin 4,
        actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d *
          inner ℝ (alpha q (fun _ : Fin 1 => e i)) (J q ![e d,e r])) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  erw [actualPhysicalTransposePairing_atPoint_finite S hS z₀ side anchor a ha C hC hCend hsupp u chi p ht]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro i hi
  rw [← actualSignedBoundarySuspension_endCoefficient S hS z₀ side anchor u chi p ht i]
  dsimp only [actualEndFirstJetArray]
  rw [LinearIsometryEquiv.inner_map_map]

theorem actualPhysicalTransposePairing_originalFiber
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen S.completion side) (hsupp : ∀ q, q ∉ C → a q = 0)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ actualPhysicalTailSet S side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let e := fun i => actualParallelEndFrame S.completion nu z₀ side anchor i q
    let alpha := actualSignedBoundarySuspension S (if side then 1 else -1) z₀ side anchor u chi
    let J := actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis a
    actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi q =
      -(∑ r : Fin 4, ∑ d : Fin 4, ∑ i : Fin 4,
        actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d *
          inner ℝ (alpha q (fun _ : Fin 1 => e i)) (J q ![e d,e r])) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨p,ht,rfl⟩ := hq
  dsimp only
  simp only [actualParallelEndFrame_atPoint]
  exact actualPhysicalTransposePairing_atPoint_originalFiber S hS z₀ side anchor a ha C hC hCend hsupp u chi p ht

#print axioms actualSignedBoundarySuspension_endCoefficient
#print axioms actualPhysicalTransposePairing_atPoint_originalFiber
#print axioms actualPhysicalTransposePairing_originalFiber
end KnotHolonomy.ContractRevision20261029.ActualPhysicalTransposeOriginalFiber
end
