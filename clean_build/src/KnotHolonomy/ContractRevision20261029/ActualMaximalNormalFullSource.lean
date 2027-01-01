import KnotHolonomy.ContractRevision20261029.ActualNormalFourRowsFullSource
import KnotHolonomy.ContractRevision20261029.ActualMaximalNormalRoughGreen

/-! The SAME genuine normal covariant derivative of an original maximal
field has the FULL original scalar and selfdual two-tensor source almost
everywhere. The patch is chosen before all maximal pairs and cutoffs.
Both actual weak coordinate data and full-axis rough Green identities are
retained. No source identity, H1 regularity, or domain equality is input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualMaximalNormalFullSource
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeNormalCoverAlmostEverywhere
open NativeEndParameterGeometry NativeFredholm
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open ActualNormalPhysicalFourRowDictionary ActualNormalPhysicalTensorInverse ActualNormalFourRowsFullSource
open ActualNormalFrozenWeakTensor ActualNormalCoulombCoefficients ActualNormalFourSourceL2 ActualNormalDualRowTests
open ActualSupportedEndSuspension ActualSupportedEndSource ActualNormalWeakGreenData ActualMaximalNormalRoughGreen

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualNormalTensorSourceRows_at (s : Completion.Surface disk) (z0 : Model 4)
    (b : CovariantTensor S.bundle 0) (T : CovariantTensor S.bundle 2)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (B : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z))
    (hBT : B.toContinuousMultilinearMap = T (coverPoint nu (S.atlas.charts s).chart z)) (r : Fin 4) :
    actualNormalTensorSourceRows S s z0 (nativeNormalTensorPullback S s b) (nativeNormalTensorPullback S s T) r z.val =
      actualNormalSourceFourRows S s z0 z (b (coverPoint nu (S.atlas.charts s).chart z) ![]) B r := by
  refine Fin.cases ?_ (fun k => ?_) r
  · simp only [actualNormalTensorSourceRows,actualNormalSourceFourRows,Fin.cases_zero,
      nativeNormalTensorPullback_offAxis]
    congr 2
    congr 1
    exact Subsingleton.elim _ _
  · simp only [actualNormalTensorSourceRows,actualNormalSourceFourRows,Fin.cases_succ,
      nativeNormalTensorPullback_offAxis,← hBT,map_smul]
    congr 2
    apply congrArg B
    funext i
    fin_cases i <;> rfl

def actualSignedNormalFullSourceAt
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (s : Completion.Surface disk)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel) : Prop :=
    (∑ i : Fin 4, actualNormalPointTensor S hS s z D
      ![metricFrame S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z) i,
        metricFrame S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z) i]) =
      actualSignedEndScalarSource S (if side then 1 else -1) side anchor u w chi chiTime
        (coverPoint nu (S.atlas.charts s).chart z) ![] ∧
    (actualNormalPointSelfDual S hS s z D).toContinuousMultilinearMap =
      actualSignedEndTwoSource S (if side then 1 else -1) circle0 side anchor u w chi chiTime
        (coverPoint nu (S.atlas.charts s).chart z)

theorem actualSignedNormalFullSourceAt_of_rows
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hrows : ∀ r, actualSignedEndNormalFourSource S s z0 (if side then 1 else -1)
      circle0 side anchor u w chi chiTime r z.val = actualCoulombTargetSign r •
        normalFourJetReadout S s z0 z.val (actualNormalTensorFrozenArray S s z0 D) r) :
    actualSignedNormalFullSourceAt S hS circle0 side anchor s u w chi chiTime z D := by
  obtain ⟨B,hBT,hB⟩ := actualSignedEndTwoSource_selfDualAt_all S hS circle0 side anchor
    u w chi chiTime (coverPoint nu (S.atlas.charts s).chart z)
  have h := actualNormal_full_source_of_rows S hS s z0 hz0 z D
    (actualSignedEndScalarSource S (if side then 1 else -1) side anchor u w chi chiTime
      (coverPoint nu (S.atlas.charts s).chart z) ![]) B hB (fun r => ?_)
  · exact ⟨h.1,(congrArg ContinuousAlternatingMap.toContinuousMultilinearMap h.2).trans hBT⟩
  · rw [← actualNormalTensorSourceRows_at S s z0 _ _ z B hBT]
    exact hrows r

theorem actualMaximalNormalFullCover_full_source
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (s : Completion.Surface disk) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) (hz0 : z0 ∈ U) :
    ∃ V : Set (Model 4), IsOpen V ∧ z0 ∈ V ∧ V ⊆ U ∧
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        let T := nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
          circle0 side anchor u chi)
        ∃ D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel,
          (∀ P, IsCompact P → P ⊆ V → MemLp D 2 (volume.restrict P)) ∧
          actualNormalOneWeakGreenData S hS s V T D ∧
          actualNormalScalarGreenTests S hS s V T D ∧ actualNormalRankTwoGreenTests S hS s V T D ∧
          ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ V →
            ∃ hz : z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
              actualSignedNormalFullSourceAt S hS circle0 side anchor s u w chi chiTime ⟨z,hz⟩ (D z) := by
  obtain ⟨V,hV,hzV,hVU,hdata⟩ := actualMaximalNormalFullCover_weak_Green_data S hS s
    circle0 side anchor z0 U hU hUc hz0
  refine ⟨V,hV,hzV,hVU,?_⟩
  intro u w chi chiTime hchi hchiTime hcompact huw hs
  dsimp only
  obtain ⟨D,hD,hd,hsource⟩ := hdata u w chi chiTime hchi hchiTime hcompact huw hs
  have hgreen := actualNormalWeakGreen_of_data S hS s V hV (hVU.trans hUc) _ D hd
  refine ⟨D,hD,hd,hgreen.1,hgreen.2,?_⟩
  filter_upwards [ae_all_iff.mpr hsource,actualNormalProjection_ne_zero_ae] with z hz hn
  intro hzV
  let hza := actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu (S.atlas.charts s).chart
    z (hUc (hVU hzV)) hn
  refine ⟨hza,?_⟩
  exact actualSignedNormalFullSourceAt_of_rows S hS circle0 side anchor s z0 (hUc hz0)
    u w chi chiTime ⟨z,hza⟩ (D z) (fun r => hz r hzV)

#print axioms actualSignedNormalFullSourceAt_of_rows
#print axioms actualMaximalNormalFullCover_full_source
end KnotHolonomy.ContractRevision20261029.ActualMaximalNormalFullSource
end
