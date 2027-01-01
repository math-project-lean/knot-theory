import KnotHolonomy.ContractRevision20261030.ActualReferencePairingSupport
import KnotHolonomy.ContractRevision20261030.ActualNormalOriginalCoreTests
import KnotHolonomy.ContractRevision20261030.ActualNormalAdjointScalarData
import KnotHolonomy.ContractRevision20261029.ActualNormalSheetIntegral
import KnotHolonomy.ContractRevision20261029.ActualNormalTransposeCompactSupport

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The actual original-core annihilator supplies the local normal integral
identity. Geometry selects an injective sheet before every target and
test. Integration uses the original physical measure, original degree
and surface density. The actual logarithmic adjoint source is retained.
No weak transpose equation or target H1 regularity is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualNormalAnnihilatorSheet
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeCoverCoordinateDifferential
open NativeOrbifoldBaseDifferential NativeNormalCoverHodge NativeNormalSurfaceDensityBounds
open NativeNormalCoverCovariantTensor NativeNormalChartVolume
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261029
open ActualNormalPhysicalFourRowDictionary ActualNormalCoulombCoefficients
open ActualCanonicalChartLinear ActualCanonicalCoverLinear ActualNormalRowTestModels
open ActualNormalCoordinateLocalInverse ActualNormalSheetIntegral ActualNormalPhysicalTestJets
open ActualNormalTransposeCompactSupport
open KnotHolonomy.ContractRevision20261030
open ActualOriginalLowerClosure ActualRegularBackgroundDifference
open ActualReferenceCorePhysicalPairing ActualReferenceUnweightedCorePairing
open ActualReferenceLogAdjointSource ActualReferencePairingSupport ActualNormalOriginalCoreTests
open ActualNormalAdjointPairingReadout ActualNormalAdjointScalarData

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

local instance modelTensorNormedGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualNormalAdjointTestPairing
    (s : Completion.Surface disk) (z0 : Model 4) (y : actualAuxiliaryTarget S)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) : ℝ :=
  actualNormalFullDensity S s z * ∑ r : Fin 4, inner ℝ
    (actualCoulombTargetSign r • normalFourJetReadout S s z0 z
      (fun i j => actualReferenceCoverCovariantTensor S hS s T z
        ![normalFrozenCoverFrame S s z0 i,normalFrozenCoverFrame S s z0 j]) r)
    (actualNormalTargetDualField S hS s z0 y r z)

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

def actualNormalAdjointLogTestPairing
    (s : Completion.Surface disk) (y : actualAuxiliaryTarget S)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) : ℝ :=
  actualNormalFullDensity S s z * actualNormalOneModelPairing S s (T z)
    (canonicalCoverTensor S hS s 1 0 (actualReferenceLogAdjointSourceMap S hS hphi y) 0 z) z

theorem actualNormalAdjointTestPairings_zero_off_support
    (s : Completion.Surface disk) (z0 : Model 4) (y : actualAuxiliaryTarget S)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) (hz : z ∉ tsupport T) :
    actualNormalAdjointTestPairing S hS s z0 y T z = 0 ∧
      actualNormalAdjointLogTestPairing S hS hphi s y T z = 0 := by
  have hd := actualReferenceCoverCovariantTensor_zero_of_notMem_tsupport S hS s T z hz
  have hv := image_eq_zero_of_notMem_tsupport hz
  have hr (r : Fin 4) : normalFourJetReadout S s z0 z
      (fun _ _ : Fin 4 => (0 : AdjointModel)) r = 0 := by
    refine Fin.cases ?_ (fun r => ?_) r
    all_goals
    simp [normalFourJetReadout,alternatingJetCoefficients,nativeCoefficientMatrixAction]
  constructor
  · simp only [actualNormalAdjointTestPairing,hd,ContinuousMultilinearMap.zero_apply,
      hr,smul_zero,inner_zero_left,Finset.sum_const_zero,mul_zero]
  · simp only [actualNormalAdjointLogTestPairing,actualNormalOneModelPairing,hv,
      ContinuousMultilinearMap.zero_apply,inner_zero_left,mul_zero,Finset.sum_const_zero]

include hS hphi in
/-- The sheet and its injectivity are chosen by actual geometry before
the original annihilator or compact test is supplied. -/
theorem exists_actualNormalAnnihilatorSheet_integral
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (zstar : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ U : Set (Model 4), IsOpen U ∧ zstar.val ∈ U ∧
      U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart ∧
      ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
        actualGraphRealizes S (fun _ => 0) D0 →
        ∀ (y : actualAuxiliaryTarget S), actualReferenceCoreOutputAnnihilator S D0 y →
        ∀ T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel,
          ContDiff ℝ ∞ T → HasCompactSupport T → tsupport T ⊆ U →
          Integrable (actualNormalAdjointTestPairing S hS s z0 y T) ∧
          Integrable (actualNormalAdjointLogTestPairing S hS hphi s y T) ∧
          (∫ z, actualNormalAdjointTestPairing S hS s z0 y T z) =
            -(∫ z, actualNormalAdjointLogTestPairing S hS hphi s y T z) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨W,hW,hzW,hWoff,hcore⟩ := exists_actualNormalOriginalCoreTests S hS s zstar
  obtain ⟨e,he,hze,hes,_heC,_heI⟩ := exists_actualNormalCoordinateDiffeomorph S hS s zstar
  let U := W ∩ e.source
  let q0 := coverPoint nu (S.atlas.charts s).chart zstar
  let base := coverBaseExtension S.bundle (S.atlas.charts s) q0
  have hUoff : U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
    fun z hz => hWoff hz.1
  have hinjC : InjOn (coverCoordinates S.bundle (S.atlas.charts s) q0) U := by
    rw [←he]
    exact e.injOn.mono inter_subset_right
  have hinj := actualNormalUniformizing_injOn_of_coverCoordinates S hS s q0 U hUoff hinjC
  refine ⟨U,hW.inter e.open_source,⟨hzW,hze⟩,hUoff,?_⟩
  intro D0 hD0 y hy T hT hTc hTU
  let P := tsupport T
  have hP : IsCompact P := hTc.isCompact
  have hPoff : P ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
    hTU.trans hUoff
  have hPc : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart :=
    fun z hz => (hPoff hz).1
  have hPinj := hinj.mono hTU
  obtain ⟨b,hC,hbzero,hread⟩ := hcore T hT hTc (hTU.trans inter_subset_left)
  let C := base '' P
  let f := actualReferenceUnweightedPhysicalPairing S b.val.val b.val.property.1 y
  let g := actualReferenceLogSourcePhysicalPairing S hS hphi b.val.val y
  let B := nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
    b.val.val b.val.property.1
  have hphys := actualReferenceCore_annihilator_unweighted_integral S hS hphi D0 hD0 y hy b
  have hzero (q : ASDGeometry.Complement S.completion) (hq : q ∉ C) : f q = 0 ∧ g q = 0 :=
    actualReferencePairings_zero_off_closed S hS hphi b.val.val b.val.property.1
      C hC.isClosed hbzero y q hq
  have hfC : (∫ q in C, f q ∂S.measure) = ∫ q, f q ∂S.measure :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq => (hzero q hq).1)
  have hgC : (∫ q in C, g q ∂S.measure) = ∫ q, g q ∂S.measure :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq => (hzero q hq).2)
  have hfread : (fun z => actualNormalFullDensity S s z * f (base z)) =ᵐ[volume.restrict P]
      actualNormalAdjointTestPairing S hS s z0 y T := by
    have hpair := actualTensorTargetPhysicalPairing_normal_ae S hS q0 s z0 hz0 P hP hPc B y
    filter_upwards [hpair,ae_restrict_mem hP.measurableSet] with z hzpair hzP
    let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hPoff hzP⟩
    have hd := (hread zz (hTU hzP).1).2
    change actualTensorTargetPhysicalPairing S B y (base z) = _ at hzpair
    change actualNormalFullDensity S s z * actualTensorTargetPhysicalPairing S B y (base z) = _
    rw [hzpair]
    unfold actualNormalAdjointTestPairing normalFrozenTensorArray
    rw [hd]
  have hgread : (fun z => actualNormalFullDensity S s z * g (base z)) =ᵐ[volume.restrict P]
      actualNormalAdjointLogTestPairing S hS hphi s y T := by
    filter_upwards [ae_restrict_mem hP.measurableSet] with z hzP
    let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hPoff hzP⟩
    have hv := (hread zz (hTU hzP).1).1
    change actualNormalFullDensity S s z *
      actualReferenceLogSourcePhysicalPairing S hS hphi b.val.val y (base z) = _
    rw [show base z = coverPoint nu (S.atlas.charts s).chart zz from
      coverBaseExtension_apply S.bundle (S.atlas.charts s) q0 zz]
    unfold actualReferenceLogSourcePhysicalPairing
    rw [actualNativeOneTensorCoefficient_inner_normal S hS s]
    unfold actualNormalAdjointLogTestPairing actualNormalOneModelPairing
    rw [hv]
    rfl
  have hfSheet := actualAtlasNormalSheet_integral S hS s q0 P hP.measurableSet hPoff hPinj f
  have hgSheet := actualAtlasNormalSheet_integral S hS s q0 P hP.measurableSet hPoff hPinj g
  have hfP : IntegrableOn (actualNormalAdjointTestPairing S hS s z0 y T) P := by
    have hh := (actualAtlasNormalSheet_integrable_iff S hS s q0 P hP.measurableSet
      hPoff hPinj f).mp hphys.1.integrableOn
    exact hh.congr hfread
  have hgP : IntegrableOn (actualNormalAdjointLogTestPairing S hS hphi s y T) P := by
    have hh := (actualAtlasNormalSheet_integrable_iff S hS s q0 P hP.measurableSet
      hPoff hPinj g).mp hphys.2.1.integrableOn
    exact hh.congr hgread
  have hlocal : (∫ z in P, actualNormalAdjointTestPairing S hS s z0 y T z) =
      -(∫ z in P, actualNormalAdjointLogTestPairing S hS hphi s y T z) := by
    rw [←integral_congr_ae hfread,←integral_congr_ae hgread]
    change (∫ z in P, (nu : ℝ) * actualNormalSurfaceDensity nu
      (S.metricData.surfaceMetrics s) z * f (base z)) =
      -(∫ z in P, (nu : ℝ) * actualNormalSurfaceDensity nu
        (S.metricData.surfaceMetrics s) z * g (base z))
    rw [←hfSheet,←hgSheet,hfC,hgC]
    exact hphys.2.2
  have hfzero (z : Model 4) (hz : z ∉ P) :=
    (actualNormalAdjointTestPairings_zero_off_support S hS hphi s z0 y T z hz).1
  have hgzero (z : Model 4) (hz : z ∉ P) :=
    (actualNormalAdjointTestPairings_zero_off_support S hS hphi s z0 y T z hz).2
  refine ⟨hfP.integrable_of_forall_notMem_eq_zero hfzero,
    hgP.integrable_of_forall_notMem_eq_zero hgzero,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hfzero,
    setIntegral_eq_integral_of_forall_compl_eq_zero hgzero] at hlocal
  exact hlocal

#print axioms actualNormalAdjointTestPairings_zero_off_support
#print axioms exists_actualNormalAnnihilatorSheet_integral
end KnotHolonomy.ContractRevision20261030.ActualNormalAnnihilatorSheet
end
