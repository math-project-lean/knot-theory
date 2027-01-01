import KnotHolonomy.ContractRevision20261029.ActualSignedEndSupportZero
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverAEGlobal

/-!
The original zero element of the boundary L2 space is only zero almost
everywhere as a representative. Transfer that exact assertion through
the original product-end measure and actual normal covering, then use
the literal source formula on a patch where the cutoff derivative is
zero. No pointwise convention for Lp zero or replacement source is used.
SOURCE ONLY until matching native and recursive-axiom verification.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261031.ActualScalarNormalZeroForcing
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261020
open NativeCanonicalNormalTensor NativeEndParameterGeometry NativeProductEndSmoothOneForm
open NativeProductEndAdjointFrame NativeProductEndInverse NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2
open KnotHolonomy.ContractRevision20261029
open ActualSignedEndSupportZero ActualSupportedEndSuspension ActualSupportedEndSource
open ActualEndTargetTensor ActualEndSignedL2Readback ActualNormalFourSourceL2

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS

/-- The source vanishes at an actual tail point whenever its two literal
summands vanish. This statement makes no claim that Lp zero is pointwise zero. -/
theorem actualSignedEndSources_zero_of_forcing
    (c : ℝ) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val)
    (hct : chiTime p.2.val = 0) (hw : w p.1 = 0) :
    actualSignedEndScalarSource S c side anchor u w chi chiTime
        (nativeProductEndPoint S.completion side p) = 0 ∧
      actualSignedEndTwoSource S c circle0 side anchor u w chi chiTime
        (nativeProductEndPoint S.completion side p) = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hz : actualSignedEndSourceCoordinates c side u w chi chiTime p = 0 := by
    simp only [actualSignedEndSourceCoordinates, actualConeProductSource, hct, hw,
      zero_smul, smul_zero, zero_add, actualScalarSignCoordinates_zero]
  have ha := actualSignedEndSource_atPoint S c circle0 side anchor u w chi chiTime p ht
  constructor
  · rw [ha.1, actualEndTargetScalarTensor_atPoint, hz]
    apply ContinuousMultilinearMap.ext
    intro v
    change (nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2)
      ((nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr
        p.1.property)).symm 0 = 0
    exact map_zero _
  · rw [ha.2, actualEndTargetTwoTensor_atPoint S hS circle0 side anchor _ p ht, hz,
      actualProductEndSelfDualFromElectric_zero S hS circle0 side (p.1.val,p.2) _ ht]
    rfl

/-- Transport a boundary assertion through exactly the original product
measure. This direction is also needed for the same scalar's constant
diagonal and root norm; it requires no new representative convention. -/
theorem actualBoundary_tail_ae
    (circle0 : Circle) (side : Bool)
    (P : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) → Prop)
    (hP : ∀ᵐ p ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ), P p) :
    ∀ᵐ q ∂S.measure, q ∈ actualPhysicalTailSet S side →
      ∀ p : NativeEndProduct K side, nativeProductEndPoint S.completion side p = q →
        P p.1 := by
  have hz : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side, P p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hP
  have he := (nativeProductEndPoint_isOpenEmbedding S.completion side).measurableEmbedding
  have hm := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData
    hS.metric S.measure hS.volume circle0 side
  apply ae_imp_of_ae_restrict
  change ∀ᵐ q ∂S.measure.restrict (nativeProductEndPoint S.completion side ''
      nativeProductEndTail K side), ∀ p : NativeEndProduct K side,
      nativeProductEndPoint S.completion side p = q →
        P p.1
  rw [← hm.map_eq]
  apply he.ae_map_iff.mpr
  filter_upwards [hz] with p hp
  intro p' hpp
  have hp' : p' = p := he.injective hpp
  simpa only [hp'] using hp

/-- In particular, the original Hilbert zero is zero on the actual
physical tail almost everywhere, without changing its representative. -/
theorem actualBoundaryZero_tail_ae
    (circle0 : Circle) (side : Bool) :
    ∀ᵐ q ∂S.measure, q ∈ actualPhysicalTailSet S side →
      ∀ p : NativeEndProduct K side, nativeProductEndPoint S.completion side p = q →
        (0 : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) p.1 = 0 :=
  actualBoundary_tail_ae S hS circle0 side _ (Lp.coeFn_zero RealForm 2 _)

/-- On a genuine actual tail patch with zero cutoff derivative, the
same four-row forcing is zero almost everywhere, including the axis. -/
theorem actualSignedEndNormalFourSource_zero_ae
    (s : Completion.Surface disk) (z0 : Model 4)
    (c : ℝ) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hpatch : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → ∃ p : NativeEndProduct K side, 1 < p.2.val ∧
        nativeProductEndPoint S.completion side p = coverPoint nu (S.atlas.charts s).chart z ∧
        chiTime p.2.val = 0) :
    ∀ (r : Fin 4) (out : Fin ASDDomains.coefficientDimension),
      (fun z => ASDDomains.coefficientBasis.repr
        (actualSignedEndNormalFourSource S s z0 c circle0 side anchor u 0 chi chiTime r z) out)
        =ᵐ[volume.restrict U] (fun _ => 0) := by
  have hb := actualBoundaryZero_tail_ae S hS circle0 side
  have hn := nativeNormalCover_ae_source S hS anchor.val s _ hb
  intro r out
  apply (ae_restrict_iff' hU.measurableSet).mpr
  filter_upwards [hn] with z hz
  intro hzU
  obtain ⟨hzA, hzero⟩ := hz (hUc hzU)
  let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hzA⟩
  obtain ⟨p, hp, hbase, hct⟩ := hpatch zz hzU
  have hw := hzero (show coverPoint nu (S.atlas.charts s).chart zz ∈ actualPhysicalTailSet S side
    from ⟨p,hp,hbase⟩) p hbase
  have hs := actualSignedEndSources_zero_of_forcing S hS c circle0 side anchor u 0 chi chiTime
    p hp hct hw
  rw [hbase] at hs
  have hpull {d : ℕ} (T : CovariantTensor S.bundle d)
      (hT : T (coverPoint nu (S.atlas.charts s).chart zz) = 0) :
      nativeNormalTensorPullback S s T z = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    change nativeNormalTensorPullback S s T zz.val v = 0
    rw [nativeNormalTensorPullback_offAxis, hT]
    simp
  have hb0 := hpull _ hs.1
  have hb2 := hpull _ hs.2
  have hfour : actualSignedEndNormalFourSource S s z0 c circle0 side anchor u 0 chi chiTime r z = 0 := by
    fin_cases r <;> simp only [actualSignedEndNormalFourSource, actualNormalTensorSourceRows,
      hb0, hb2, ContinuousMultilinearMap.zero_apply, neg_zero, smul_zero, Fin.cases_zero,
      Fin.cases_succ] <;> rfl
  rw [hfour, map_zero]
  rfl

#print axioms actualSignedEndSources_zero_of_forcing
#print axioms actualBoundary_tail_ae
#print axioms actualBoundaryZero_tail_ae
#print axioms actualSignedEndNormalFourSource_zero_ae
end KnotHolonomy.ContractRevision20261031.ActualScalarNormalZeroForcing
end
