import KnotHolonomy.ContractRevision20261030.ActualNormalDualReconstruction
import KnotHolonomy.ContractRevision20261030.ActualNormalAdjointScalarData

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Only the needed inverse coordinate direction. The original scalar and
rank-two canonical H0 coefficients are recovered from exactly the
density-weighted actual dual values. Self-duality and alternation come
from the same genuine target closure. All sixteen ordered entries use
the original six-pair expansion; no new Hodge projection is defined.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualNormalTargetCoefficientReconstruction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261021.ActualHodgeSmoothTensor
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalChartLinear ActualCanonicalCoverLinear ActualNormalRowTestModels
open KnotHolonomy.ContractRevision20261030
open ActualOriginalLowerClosure ActualAuxiliaryTargetZeroOrder ActualGenuineTargetSelfDualL2
open ActualCanonicalH0CoverPhysical ActualNormalTargetDualRows ActualNormalDualRowsL2
open ActualNormalAdjointPairingReadout ActualNormalDualReconstruction ActualNormalAdjointScalarData

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The same six-pair weights reconstruct an arbitrary ordered slot. -/
def actualNormalOrderedDualCoefficient
    (s : Completion.Surface disk) (z0 : Model 4) (i j r : Fin 4) (z : Model 4) : ℝ :=
  ∑ k : Fin 6, pairEntryWeight i j k * actualNormalDualReconstructionCoefficient S s z0 r k z

/-- The only scalar multiplier used after the local H1 gain. -/
def actualNormalTargetRecoveryCoefficient
    (s : Completion.Surface disk) (z0 : Model 4) (index : Fin 2 → Fin 4)
    (r : Fin 4) (z : Model 4) : ℝ :=
  actualNormalOrderedDualCoefficient S s z0 (index 0) (index 1) r z *
    (actualNormalFullDensity S s z)⁻¹

include hS in
theorem actualNormalTargetRecoveryCoefficient_contDiffOn
    (s : Completion.Surface disk) (z0 : Model 4) (index : Fin 2 → Fin 4) (r : Fin 4) :
    ContDiffOn ℝ ∞ (actualNormalTargetRecoveryCoefficient S s z0 index r)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  apply ContDiffOn.mul
  · apply ContDiffOn.sum
    intro k _
    exact contDiffOn_const.mul
      (actualNormalDualReconstructionCoefficient_contDiffOn S hS s z0 r k)
  · exact ((actualNormalFullDensity_contDiff S hS s).inv
      (fun z => (actualNormalFullDensity_pos S hS s z).ne')).contDiffOn

include hS in
theorem actualNormalSelfDual_ordered_coefficient_reconstruct
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (p0 : Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z))
    (F : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z))
    (hF : ASDGeometry.hodgeAt S.completion S.metricData.metric
      (coverPoint nu (S.atlas.charts s).chart z) F = F) (i j : Fin 4) :
    (S.atlas.charts s).fiberIsometry z
      (F ![coverTangent nu (S.atlas.charts s).chart z (EuclideanSpace.basisFun (Fin 4) ℝ i),
        coverTangent nu (S.atlas.charts s).chart z (EuclideanSpace.basisFun (Fin 4) ℝ j)]) =
      ∑ r : Fin 4, actualNormalOrderedDualCoefficient S s z0 i j r z.val •
        actualNormalTargetDualCoordinates S hS s z0 hz0 z p0 F r := by
  let b := fun k => coverTangent nu (S.atlas.charts s).chart z
    (EuclideanSpace.basisFun (Fin 4) ℝ k)
  rw [actualTwoForm_pairExpansion F b i j,map_sum]
  simp only [map_smul,actualTwoFormFrameCoefficient,b,
    actualNormalSelfDual_cover_coefficient_reconstruct S hS s z0 hz0 z p0 F hF,
    Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [←Finset.sum_smul]
  rfl

include hS in
/-- Rank zero is a literal identity, before any almost-everywhere transfer. -/
theorem actualNormalTargetScalar_coefficient_reconstruct
    (s : Completion.Surface disk) (z0 : Model 4) (y : actualAuxiliaryTarget S)
    (index : Fin 0 → Fin 4) (out : Fin ASDDomains.coefficientDimension) (z : Model 4) :
    canonicalCoverScalarCoefficient S hS s 0 0 (actualLowerTargetScalarH0 S y) 0 index out z =
      -(actualNormalFullDensity S s z)⁻¹ *
        actualReferenceNormalAdjointValue S hS s z0 y out 0 z := by
  have he : (fun j : Fin 0 => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) = Fin.elim0 :=
    Subsingleton.elim _ _
  let C : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel :=
    canonicalCoverTensor S hS s 0 0 (actualLowerTargetScalarH0 S y) 0 z
  change ASDDomains.coefficientBasis.repr
    (C (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))) out = _
  refine (congrArg (fun v : AdjointModel => ASDDomains.coefficientBasis.repr v out)
    (congrArg C he)).trans ?_
  change ASDDomains.coefficientBasis.repr (C Fin.elim0) out =
    -(actualNormalFullDensity S s z)⁻¹ * (actualNormalFullDensity S s z *
      ASDDomains.coefficientBasis.repr (-(C Fin.elim0)) out)
  simp only [map_neg,Finsupp.neg_apply]
  have hd := (actualNormalFullDensity_pos S hS s z).ne'
  field_simp [hd] <;> ring

private theorem actualNormalTargetRecovery_dualField_eq_physical_at
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (A : CovariantTensor S.bundle 0) (F : ASDClosedGraph.TwoForm S.bundle)
    (y : actualAuxiliaryTarget S)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hA : canonicalCoverTensor S hS s 0 0 (actualLowerTargetScalarH0 S y) 0 =
      nativeNormalTensorPullback S s A)
    (hF : canonicalCoverTensor S hS s 2 0 (actualLowerTargetTwoH0 S y) 0 z.val =
      nativeNormalTensorPullback S s (fun q => (F q).toContinuousMultilinearMap) z.val)
    (r : Fin 4) :
    actualNormalTargetDualCoordinates S hS s z0 hz0 z
      (A (coverPoint nu (S.atlas.charts s).chart z) Fin.elim0)
      (F (coverPoint nu (S.atlas.charts s).chart z)) r =
      actualNormalTargetDualField S hS s z0 y r z.val := by
  refine (actualNormalDualModelRows_physical S hS s z0 hz0 A F z r).trans ?_
  refine Fin.cases ?_ (fun i => ?_) r
  · change -(nativeNormalTensorPullback S s A z.val Fin.elim0) =
      -(canonicalCoverTensor S hS s 0 0 (actualLowerTargetScalarH0 S y) 0 z.val Fin.elim0)
    exact congrArg
      (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel =>
        -(f Fin.elim0)) (congrFun hA z.val).symm
  · change actualNormalDualTwoOperator S s z0 i z.val
        (nativeNormalTensorPullback S s (fun q => (F q).toContinuousMultilinearMap) z.val) =
      actualNormalDualTwoOperator S s z0 i z.val
        (canonicalCoverTensor S hS s 2 0 (actualLowerTargetTwoH0 S y) 0 z.val)
    exact congrArg (actualNormalDualTwoOperator S s z0 i z.val) hF.symm

include hS in
/-- Rank two is the same original canonical representative almost
everywhere. Its SD representative is obtained from the genuine target. -/
theorem actualNormalTargetTwo_coefficient_reconstruct_ae
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface disk)
    (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPU : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (y : actualAuxiliaryTarget S) (index : Fin 2 → Fin 4)
    (out : Fin ASDDomains.coefficientDimension) :
    canonicalCoverScalarCoefficient S hS s 2 0 (actualLowerTargetTwoH0 S y) 0 index out
      =ᵐ[volume.restrict P]
    (fun z => ∑ r : Fin 4, actualNormalTargetRecoveryCoefficient S s z0 index r z *
      actualReferenceNormalAdjointValue S hS s z0 y out r z) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let v0 := actualLowerTargetScalarH0 S y
  let v2 := actualLowerTargetTwoH0 S y
  let A : CovariantTensor S.bundle 0 := actualCanonicalTensor S hS 0 0 0 v0
  obtain ⟨F,hF,hFcoef⟩ := actualAuxiliaryTarget_exists_selfDual_representative S y
  have hFphys : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) v2
      (fun q => (F q).toContinuousMultilinearMap) := by
    filter_upwards [hFcoef] with q hq
    change nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun x => (F x).toContinuousMultilinearMap) q = (1 : ℝ) • v2.val 0 q
    rw [(actualLowerTargetH0_zeroJets S y).2,one_smul]
    exact hq
  have hcoverF := actualCanonicalH0_cover_eq_physical_ae S hS q0 s P hP hPU 2 v2
    (fun q => (F q).toContinuousMultilinearMap) hFphys
  have hcoverCoef := nativeNormalCover_ae_compact S hS q0 s P hP hPU _ hFcoef
  filter_upwards [hcoverF,hcoverCoef] with z hzF hzcoef
  obtain ⟨hz,_⟩ := hzcoef
  let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hz⟩
  let q := coverPoint nu (S.atlas.charts s).chart zz
  have hrows (r : Fin 4) : actualNormalTargetDualCoordinates S hS s z0 hz0 zz
      (A q Fin.elim0) (F q) r = actualNormalTargetDualField S hS s z0 y r z :=
    actualNormalTargetRecovery_dualField_eq_physical_at S hS s z0 hz0 A F y zz rfl hzF r
  have htup : (fun j : Fin 2 => coverTangent nu (S.atlas.charts s).chart zz
      (EuclideanSpace.basisFun (Fin 4) ℝ (index j))) =
      ![coverTangent nu (S.atlas.charts s).chart zz
          (EuclideanSpace.basisFun (Fin 4) ℝ (index 0)),
        coverTangent nu (S.atlas.charts s).chart zz
          (EuclideanSpace.basisFun (Fin 4) ℝ (index 1))] := by
    funext j; fin_cases j <;> rfl
  change ASDDomains.coefficientBasis.repr
    (canonicalCoverTensor S hS s 2 0 v2 0 z
      (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))) out = _
  rw [hzF,nativeNormalTensorPullback_offAxis S s _ zz]
  change ASDDomains.coefficientBasis.repr
    ((S.atlas.charts s).fiberIsometry zz ((F q)
      (fun j : Fin 2 => coverTangent nu (S.atlas.charts s).chart zz
        (EuclideanSpace.basisFun (Fin 4) ℝ (index j))))) out = _
  rw [htup,
    actualNormalSelfDual_ordered_coefficient_reconstruct S hS s z0 hz0 zz
      (A q Fin.elim0) (F q) (hF q),map_sum]
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul,Finsupp.smul_apply,hrows]
  change _ = actualNormalOrderedDualCoefficient S s z0 (index 0) (index 1) r z *
    (actualNormalFullDensity S s z)⁻¹ * (actualNormalFullDensity S s z *
      ASDDomains.coefficientBasis.repr (actualNormalTargetDualField S hS s z0 y r z) out)
  have hd := (actualNormalFullDensity_pos S hS s z).ne'
  simp only [smul_eq_mul]
  field_simp [hd] <;> ring

#print axioms actualNormalTargetRecoveryCoefficient_contDiffOn
#print axioms actualNormalSelfDual_ordered_coefficient_reconstruct
#print axioms actualNormalTargetScalar_coefficient_reconstruct
#print axioms actualNormalTargetTwo_coefficient_reconstruct_ae
end KnotHolonomy.ContractRevision20261030.ActualNormalTargetCoefficientReconstruction
end
