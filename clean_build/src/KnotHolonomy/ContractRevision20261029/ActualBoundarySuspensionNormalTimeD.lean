import KnotHolonomy.ContractRevision20261029.ActualNormalMetricWeakUniqueness
import KnotHolonomy.ContractRevision20261029.ActualNormalTimeLiftBounds

set_option synthInstance.maxHeartbeats 1000000

/-! Identify the actual time contraction of the SAME maximal normal weak
covariant tensor. The physical weak time equation and genuine normal
Green data are compared through the literal metric pairing. No new weak
derivative, H1, axis smoothness, or domain hypothesis is introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionNormalTimeD
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeNormalCoverLeviCivita NativeFredholm
open NativeCoverCoefficientCurvature NativeEndParameterGeometry NativeNormalCoverAlmostEverywhere
open ActualSupportedEndSuspension ActualRoughEndNormalL2 ActualNormalCovariantMaximalWeak
open ActualNormalWeakGreenData ActualMaximalNormalRoughGreen ActualNormalLowerL2
open ActualNormalTimeGreen ActualNormalMetricWeakUniqueness ActualParallelTimeTestAlgebra
open ActualNormalTimeLiftGeometry ActualNormalTimeLiftBounds ActualMetricGreenLowerCoefficients
open ActualBoundarySuspensionNormalTimeIntegral ActualNormalFourSourceL2 ActualNormalFrozenWeakTensor
open ActualNormalCoulombCoefficients
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions) (s : Completion.Surface disk)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualNormalTimeContraction_compact_memLp
    (U : Set (Model 4))
    (hUoff : U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (P : Set (Model 4)) (hP : IsCompact P) (hPU : P ⊆ U)
    (hD : MemLp D 2 (volume.restrict P)) (b : Fin 4) :
    MemLp (fun z => D z ![actualNormalEndFrameExtension S hS s circle0 side anchor z 0,
      EuclideanSpace.basisFun (Fin 4) ℝ b]) 2 (volume.restrict P) := by
  have he : (fun z => D z ![actualNormalEndFrameExtension S hS s circle0 side anchor z 0,
      EuclideanSpace.basisFun (Fin 4) ℝ b]) = fun z =>
      ∑ a : Fin 4, actualNormalEndFrameExtension S hS s circle0 side anchor z 0 a •
        D z ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b] :=
    funext (fun z => modelTwoTensor_firstSlot_basis (D z) _ _)
  rw [he]
  apply memLp_finsetSum
  intro a _
  let f := fun z => D z ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]
  have hf : MemLp f 2 (volume.restrict P) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Model 4) AdjointModel
      ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]).comp_memLp' hD
  have hX : ContinuousOn (fun z => actualNormalEndFrameExtension S hS s circle0 side anchor z 0 a) P := by
    intro z hz
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) a).continuous.continuousAt.comp
      (actualNormalTimeLift_contDiffAt S hS s circle0 side anchor ⟨z,hUoff (hPU hz)⟩
        (hUtail ⟨z,hUoff (hPU hz)⟩ (hPU hz))).continuousAt).continuousWithinAt
  exact actualCompactContinuous_clm_memLp P hP
    (fun z => (actualNormalEndFrameExtension S hS s circle0 side anchor z 0 a) •
      ContinuousLinearMap.id ℝ AdjointModel) f (hX.smul continuousOn_const) hf

private theorem weakData_mono
    (U V : Set (Model 4)) (hVU : V ⊆ U)
    (A : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (h : actualNormalOneWeakGreenData S hS s U A D) :
    actualNormalOneWeakGreenData S hS s V A D := by
  refine ⟨?_,?_,?_⟩
  · exact fun b out P hP hPV => h.1 b out P hP (hPV.trans hVU)
  · exact fun a b out P hP hPV => h.2.1 a b out P hP (hPV.trans hVU)
  · exact fun a b out test ht hc hs => h.2.2 a b out test ht hc (hs.trans hVU)

/-- The local comparison consumes the already proved genuine time tests;
the original caller below supplies them internally from the physical end. -/
theorem actualBoundarySuspension_timeD_of_tests
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUoff : U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hc : HasCompactSupport chi) (hs : tsupport chi ⊆ Ioi (1 : ℝ))
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hD : ∀ P, IsCompact P → P ⊆ U → MemLp D 2 (volume.restrict P))
    (hdata : actualNormalOneWeakGreenData S hS s U
      (nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
        circle0 side anchor u chi)) D)
    (htime : ∀ T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel,
      ContDiff ℝ ∞ T → HasCompactSupport T → tsupport T ⊆ U →
      Integrable (actualNormalSuspensionTimeValueIntegrand S circle0 side anchor s u chiTime T) ∧
      Integrable (actualNormalSuspensionTimeTestIntegrand S hS circle0 side anchor s u chi T) ∧
        (∫ z, actualNormalSuspensionTimeValueIntegrand S circle0 side anchor s u chiTime T z) =
          -(∫ z, actualNormalSuspensionTimeTestIntegrand S hS circle0 side anchor s u chi T z)) :
    ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ U → ∀ b : Fin 4,
      D z ![actualNormalEndFrameExtension S hS s circle0 side anchor z 0,
        EuclideanSpace.basisFun (Fin 4) ℝ b] =
      nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
        circle0 side anchor u chiTime) z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b) := by
  let A := nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
    circle0 side anchor u chi)
  let beta := nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
    circle0 side anchor u chiTime)
  let M := fun b z => D z ![actualNormalEndFrameExtension S hS s circle0 side anchor z 0,
    EuclideanSpace.basisFun (Fin 4) ℝ b]-beta z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)
  have hcTime : HasCompactSupport chiTime := by
    have he : deriv chi=chiTime := funext (fun t => (hchi t).deriv)
    exact he ▸ hc.deriv
  have hsign : (if side then (1 : ℝ) else -1)*(if side then (1 : ℝ) else -1)=1 := by
    cases side <;> norm_num
  have hM (b P) (hP : IsCompact P) (hPU : P ⊆ U) : MemLp (M b) 2 (volume.restrict P) := by
    apply MemLp.sub
    · exact actualNormalTimeContraction_compact_memLp S hS s circle0 side anchor U hUoff hUtail
        D P hP hPU (hD P hP hPU) b
    · exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) AdjointModel
        (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)).comp_memLp'
        (actualSignedBoundarySuspension_normal_compact_memLp S hS s _ hsign circle0 side anchor u
          chiTime hchiTime hcTime P hP (fun z hz => (hUoff (hPU hz)).1))
  have hweak (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
      (hT : ContDiff ℝ ∞ T) (hTc : HasCompactSupport T) (hTs : tsupport T ⊆ U) :
      (∫ z, ∑ i : Fin 4, ∑ j : Fin 4, modelScalarGreenWeight (actualAtlasCoverSmoothMetric S hS s) i j z *
        inner ℝ (M i z) (actualNormalOneValue T j z))=0 := by
    have hg := actualNormalWeakData_timeGreen S hS s circle0 side anchor U hU hUoff hUtail A D hdata T hT hTc hTs
    have ht := htime T hT hTc hTs
    have he (z) : (∑ i : Fin 4, ∑ j : Fin 4,
        modelScalarGreenWeight (actualAtlasCoverSmoothMetric S hS s) i j z *
          inner ℝ (M i z) (actualNormalOneValue T j z)) =
        actualNormalTimeGreenPairing S hS s circle0 side anchor A D T z -
          (actualNormalSuspensionTimeValueIntegrand S circle0 side anchor s u chiTime T z +
            actualNormalSuspensionTimeTestIntegrand S hS circle0 side anchor s u chi T z) := by
      simp only [actualNormalTimeGreenPairing,actualNormalSuspensionTimeValueIntegrand,
        actualNormalSuspensionTimeTestIntegrand,actualNormalScalarGreenWeight_eq,
        actualNormalOneValue,M,A,beta,inner_sub_left,mul_sub,mul_add,
        Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
      ring
    simp_rw [he]
    calc
      _ = (∫ z, actualNormalTimeGreenPairing S hS s circle0 side anchor A D T z) -
          (∫ z, actualNormalSuspensionTimeValueIntegrand S circle0 side anchor s u chiTime T z +
            actualNormalSuspensionTimeTestIntegrand S hS circle0 side anchor s u chi T z) :=
        integral_sub hg.1 (ht.1.add ht.2.1)
      _ = (∫ z, actualNormalTimeGreenPairing S hS s circle0 side anchor A D T z) -
          ((∫ z, actualNormalSuspensionTimeValueIntegrand S circle0 side anchor s u chiTime T z) +
            (∫ z, actualNormalSuspensionTimeTestIntegrand S hS circle0 side anchor s u chi T z)) :=
        congrArg (fun r => (∫ z, actualNormalTimeGreenPairing S hS s circle0 side anchor A D T z)-r)
          (integral_add ht.1 ht.2.1)
      _ = 0 := by rw [hg.2,ht.2.2]; ring
  have hz := actualNormalMetric_weak_zero (actualAtlasCoverSmoothMetric S hS s) U hU M hM hweak
  filter_upwards [hz] with z hz
  intro hzU b
  exact sub_eq_zero.mp (hz hzU b)

/-- Local original injective-sheet time tests cover the whole tail patch.
The one null set also removes the original normal axis, without assuming
any smoothness on it or choosing a different weak derivative tensor. -/
theorem actualBoundarySuspension_normal_timeD
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hc : HasCompactSupport chi) (hs : tsupport chi ⊆ Ioi (1 : ℝ))
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hD : ∀ P, IsCompact P → P ⊆ U → MemLp D 2 (volume.restrict P))
    (hdata : actualNormalOneWeakGreenData S hS s U
      (nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
        circle0 side anchor u chi)) D) :
    ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ U → ∀ b : Fin 4,
      D z ![actualNormalEndFrameExtension S hS s circle0 side anchor z 0,
        EuclideanSpace.basisFun (Fin 4) ℝ b] =
      nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
        circle0 side anchor u chiTime) z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let W := U ∩ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
  have hW : IsOpen W := hU.inter (S.atlas.charts s).offAxis_open
  let good := fun z : Model 4 => ∀ b : Fin 4,
    D z ![actualNormalEndFrameExtension S hS s circle0 side anchor z 0,
      EuclideanSpace.basisFun (Fin 4) ℝ b] =
    nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
      circle0 side anchor u chiTime) z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)
  let bad := {z | z ∈ W ∧ ¬ good z}
  have hbad : badᶜ ∈ ae (volume : Measure (Model 4)) := by
    apply (HereditarilyLindelofSpace.isLindelof bad).compl_mem_sets_of_nhdsWithin
    intro z hz
    obtain ⟨V,hV,hzV,hVoff,hvt⟩ := exists_actualBoundarySuspension_normal_weakTime S hS
      circle0 side anchor s ⟨z,hz.1.2⟩ (hUtail ⟨z,hz.1.2⟩ hz.1.1)
    let P := V ∩ W
    have hP : IsOpen P := hV.inter hW
    have hPoff : P ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := fun y hy => hy.2.2
    have hPU : P ⊆ U := fun y hy => hy.2.1
    have hp := actualBoundarySuspension_timeD_of_tests S hS s circle0 side anchor P hP hPoff
      (fun y hy => hUtail y hy.2.1) u chi chiTime hchi hchiTime hc hs D
      (fun Q hQ hQP => hD Q hQ (hQP.trans hPU)) (weakData_mono S hS s U P hPU _ D hdata)
      (fun T hT hTc hTs => hvt T hT hTc (hTs.trans inter_subset_left) u chi chiTime hchi hchiTime hc hs)
    refine ⟨P ∩ bad,inter_mem (mem_nhdsWithin_of_mem_nhds (hP.mem_nhds ⟨hzV,hz.1⟩))
      self_mem_nhdsWithin,?_⟩
    filter_upwards [hp] with y hy
    exact fun h => h.2.2 (hy h.1)
  filter_upwards [hbad,actualNormalProjection_ne_zero_ae] with z hz hn
  intro hzU
  by_contra hh
  exact hz ⟨⟨hzU,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
    (S.atlas.charts s).chart z (hUc hzU) hn⟩,hh⟩

/-- Original maximal-graph caller. Geometry chooses V before every
maximal pair and time cutoff; the SAME D retains its original full source
rows and gains the actual covariant time equation on one a.e. set. -/
theorem actualMaximalNormalFullCover_timeD
    (z0 : Model 4) (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) (hz0 : z0 ∈ U)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) :
    ∃ V : Set (Model 4), IsOpen V ∧ z0 ∈ V ∧ V ⊆ U ∧
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        let A := nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
          circle0 side anchor u chi)
        ∃ D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel,
          (∀ P, IsCompact P → P ⊆ V → MemLp D 2 (volume.restrict P)) ∧
          actualNormalOneWeakGreenData S hS s V A D ∧
          (∀ row, ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ V →
            actualSignedEndNormalFourSource S s z0 (if side then 1 else -1)
              circle0 side anchor u w chi chiTime row z =
              actualCoulombTargetSign row • normalFourJetReadout S s z0 z
                (actualNormalTensorFrozenArray S s z0 (D z)) row) ∧
          (∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ V → ∀ b : Fin 4,
            D z ![actualNormalEndFrameExtension S hS s circle0 side anchor z 0,
              EuclideanSpace.basisFun (Fin 4) ℝ b] =
            nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
              circle0 side anchor u chiTime) z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)) := by
  obtain ⟨V,hV,hzV,hVU,hdata⟩ := actualMaximalNormalFullCover_weak_Green_data S hS s
    circle0 side anchor z0 U hU hUc hz0
  refine ⟨V,hV,hzV,hVU,?_⟩
  intro u w chi chiTime hchi hchiTime hc huw hs
  dsimp only
  obtain ⟨D,hD,hd,hrows⟩ := hdata u w chi chiTime hchi hchiTime hc huw hs
  exact ⟨D,hD,hd,hrows,actualBoundarySuspension_normal_timeD S hS s circle0 side anchor
    V hV (hVU.trans hUc) (fun z hz => hUtail z (hVU hz))
    u chi chiTime hchi hchiTime hc hs D hD hd⟩

#print axioms actualNormalTimeContraction_compact_memLp
#print axioms actualBoundarySuspension_timeD_of_tests
#print axioms actualBoundarySuspension_normal_timeD
#print axioms actualMaximalNormalFullCover_timeD
end KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionNormalTimeD
end
