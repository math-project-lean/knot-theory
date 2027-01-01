import KnotHolonomy.ContractRevision20261029.ActualPhysicalTransposeOriginalFiber
import KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalTestJets

set_option maxRecDepth 8192

/-! Exact normal-coordinate transport of the actual weak transpose
integrand. The rough factor is the SAME canonical zero-on-axis normal
pullback. The smooth-test derivative is the SAME original reference/LC
covariant derivative. The end-frame vectors are explicitly pulled back
by the inverse of the actual covering differential; they are not new
freely selected frames or regularity hypotheses. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalTransposeCovariantPairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndSmoothOneForm NativeEndTranslation
open NativeEndParameterGeometry NativeFirstJetCurvature NativeWeakCurvatureConstruction
open NativeCanonicalNormalTensor NativeNormalCoverTangentBasis NativeNormalCoverCovariantTensor
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open ActualPhysicalEndTranspose ActualPhysicalEndWeakTest ActualSupportedEndSuspension
open ActualPhysicalTransposeJetMatrix ActualPhysicalMaximalWeakPairing
open ActualPhysicalTransposeOriginalFiber ActualNormalFirstJetCoordinates ActualNormalPhysicalTestJets

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface disk)

def actualNormalVectorPreimage
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (v : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z)) : Model 4 :=
  (LinearEquiv.ofBijective (coverTangent nu (S.atlas.charts s).chart z).toLinearMap
    (actualAtlasCoverTangent_bijective S hS s z)).symm v

theorem actualNormalVectorPreimage_apply
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (v : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z)) :
    coverTangent nu (S.atlas.charts s).chart z (actualNormalVectorPreimage S hS s z v) = v :=
  (LinearEquiv.ofBijective (coverTangent nu (S.atlas.charts s).chart z).toLinearMap
    (actualAtlasCoverTangent_bijective S hS s z)).apply_symm_apply v

theorem actualNormalTensorPullback_preimage {p : ℕ}
    (T : CovariantTensor S.bundle p)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (v : Fin p → TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z)) :
    nativeNormalTensorPullback S s T z.val
        (fun j => actualNormalVectorPreimage S hS s z (v j)) =
      (S.atlas.charts s).fiberIsometry z (T (coverPoint nu (S.atlas.charts s).chart z) v) := by
  rw [nativeNormalTensorPullback_offAxis]
  simp only [actualNormalVectorPreimage_apply]

theorem actualNormalTensorPullback_inner_preimage {p r : ℕ}
    (T : CovariantTensor S.bundle p) (F : CovariantTensor S.bundle r)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (v : Fin p → TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z))
    (w : Fin r → TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z)) :
    inner ℝ (nativeNormalTensorPullback S s T z.val
        (fun j => actualNormalVectorPreimage S hS s z (v j)))
      (nativeNormalTensorPullback S s F z.val
        (fun j => actualNormalVectorPreimage S hS s z (w j))) =
      inner ℝ (T (coverPoint nu (S.atlas.charts s).chart z) v)
        (F (coverPoint nu (S.atlas.charts s).chart z) w) := by
  rw [actualNormalTensorPullback_preimage,actualNormalTensorPullback_preimage,
    LinearIsometryEquiv.inner_map_map]

variable (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

def actualNormalEndFrameVector
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (i : Fin 4) : Model 4 :=
  actualNormalVectorPreimage S hS s z
    (actualParallelEndFrame S.completion nu z₀ side anchor i (coverPoint nu (S.atlas.charts s).chart z))

theorem actualPhysicalTransposePairing_normalCovariant
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen S.completion side) (hsupp : ∀ q, q ∉ C → a q = 0)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let L := actualNormalEndFrameVector S hS s z₀ side anchor z
    let alpha := actualSignedBoundarySuspension S (if side then 1 else -1) z₀ side anchor u chi
    actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi
        (coverPoint nu (S.atlas.charts s).chart z) =
      -(∑ r : Fin 4, ∑ d : Fin 4, ∑ i : Fin 4,
        actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d *
          inner ℝ (nativeNormalTensorPullback S s alpha z.val (fun _ : Fin 1 => L i))
            (actualReferenceCoverCovariantTensor S hS s (nativeNormalTensorPullback S s a) z.val ![L d,L r])) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  rw [actualPhysicalTransposePairing_originalFiber S hS z₀ side anchor a ha C hC hCend hsupp u chi _ hztail]
  rw [← actualFirstJet_normal_model_covariant S hS s a ha z]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  have h := actualNormalTensorPullback_inner_preimage S hS s
    (actualSignedBoundarySuspension S (if side then 1 else -1) z₀ side anchor u chi)
    (actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis a)
    z (fun _ : Fin 1 => actualParallelEndFrame S.completion nu z₀ side anchor i
      (coverPoint nu (S.atlas.charts s).chart z))
    ![actualParallelEndFrame S.completion nu z₀ side anchor d (coverPoint nu (S.atlas.charts s).chart z),
      actualParallelEndFrame S.completion nu z₀ side anchor r (coverPoint nu (S.atlas.charts s).chart z)]
  have hv : (fun j : Fin 2 => actualNormalVectorPreimage S hS s z
      (![actualParallelEndFrame S.completion nu z₀ side anchor d (coverPoint nu (S.atlas.charts s).chart z),
        actualParallelEndFrame S.completion nu z₀ side anchor r (coverPoint nu (S.atlas.charts s).chart z)] j)) =
      ![actualNormalEndFrameVector S hS s z₀ side anchor z d,
        actualNormalEndFrameVector S hS s z₀ side anchor z r] := by
    funext j
    fin_cases j <;> rfl
  rw [hv] at h
  exact h.symm

#print axioms actualNormalTensorPullback_inner_preimage
#print axioms actualPhysicalTransposePairing_normalCovariant
end KnotHolonomy.ContractRevision20261029.ActualNormalTransposeCovariantPairing
end
