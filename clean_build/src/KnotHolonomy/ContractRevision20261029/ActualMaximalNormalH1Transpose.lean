import KnotHolonomy.ContractRevision20261029.ActualNormalTransposeH1Tests
import KnotHolonomy.ContractRevision20261029.ActualMaximalNormalTransposeFlux
import KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionTransposeSource

/-! Direct original maximal/maximal normal Green caller. Geometry
chooses the patch before BOTH original maximal pairs and their genuine
temporal cutoffs. The SAME second covariant tensor carries its actual
transpose source and is admitted as an H1 oneform test in the first
maximal equation. No weak, H1, density, symmetry or domain-equality
assumption is added to either original boundary graph. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualMaximalNormalH1Transpose
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFredholm NativeEndParameterGeometry NativeCanonicalNormalTensor
open ActualSupportedEndSuspension ActualNormalFullSourcePairing ActualRoughEndNormalL2
open ActualNormalCovariantMaximalWeak ActualPhysicalTransposeJetMatrix ActualNormalWeakGreenData
open ActualNormalTransposeScalarFlux ActualNormalTransposePairingOperators ActualNormalTransposeH1Tests
open ActualMaximalNormalTransposeFlux ActualBoundarySuspensionTransposeSource

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

local instance tensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance tensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualMaximalNormalFullCover_H1_transpose
    (s : Completion.Surface disk) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (hz0 : z0 ∈ U) :
    ∃ V : Set (Model 4), IsOpen V ∧ z0 ∈ V ∧ V ⊆ U ∧
      ∀ (u w v y : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
        (chi chiTime psi psiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (∀ t, HasDerivAt psi (psiTime t) t) → Continuous psiTime → HasCompactSupport psi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        (v,y) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) → tsupport psi ⊆ Ioi (1 : ℝ) →
        let A := nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
          circle0 side anchor u chi)
        let G := nativeNormalTensorPullback S s (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime)
        let T := nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
          circle0 side anchor v psi)
        ∃ D : Model 4 → NormalTwoTensor,
          (∀ P, IsCompact P → P ⊆ V → MemLp D 2 (volume.restrict P)) ∧
          actualNormalOneWeakGreenData S hS s V T D ∧
          (∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ V → ∀ i : Fin 4,
            let L := actualNormalEndFrameExtension S hS s circle0 side anchor z;
            -(∑ r : Fin 4, ∑ d : Fin 4, actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d •
              D z ![L d,L r]) =
              nativeNormalTensorPullback S s
                (actualPhysicalFullSourceEncoding S circle0 side anchor v y psi psiTime) z (fun _ => L i) -
              (2 : ℝ) • nativeNormalTensorPullback S s
                (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor v psiTime)
                  z (fun _ => L i)) ∧
          ∀ eta : Model 4 → ℝ, ContDiff ℝ ∞ eta → HasCompactSupport eta → tsupport eta ⊆ V →
            Integrable (fun z => actualNormalValuePairingOperator S hS s circle0 side anchor G z (eta z • T z)) ∧
            Integrable (fun z => actualNormalJetPairingOperator S hS s circle0 side anchor A z
              (actualNormalCovariantCutoffTensor eta T D z)) ∧
            (∫ z, actualNormalJetPairingOperator S hS s circle0 side anchor A z
              (actualNormalCovariantCutoffTensor eta T D z)) =
              -(∫ z, actualNormalValuePairingOperator S hS s circle0 side anchor G z (eta z • T z)) := by
  obtain ⟨V,hV,hzV,hVU,hall⟩ := actualMaximalNormalFullCover_transpose_source S hS circle0 side anchor
    s z0 U hU hUc hUtail hz0
  refine ⟨V,hV,hzV,hVU,?_⟩
  intro u w v y chi chiTime psi psiTime hchi hchiTime hcchi hpsi hpsiTime hcpsi huw hvy hschi hspsi
  dsimp only
  obtain ⟨D,hD,hdata,hsource,htranspose⟩ := hall v y psi psiTime hpsi hpsiTime hcpsi hvy hspsi
  refine ⟨D,hD,hdata,htranspose,?_⟩
  intro eta heta hceta hseta
  have hVc := hVU.trans hUc
  have hVtail := fun z hz => hUtail z (hVU hz)
  apply actualNormalTranspose_prescribed_tensor_test S hS s circle0 side anchor V hV hVc hVtail
    _ _ ?_ ?_ ?_ _ D hdata eta heta hceta hseta
  · intro P hP hPV
    exact actualSignedBoundarySuspension_normal_compact_memLp S hS s (if side then 1 else -1)
      (by cases side <;> norm_num) circle0 side anchor u chi
      (continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)) hcchi P hP (hPV.trans hVc)
  · intro P hP hPV
    exact actualPhysicalFullSourceEncoding_normal_compact_memLp S hS circle0 side anchor s
      u w chi chiTime hchi hchiTime hcchi P hP (hPV.trans hVc)
  · intro E
    exact (actualMaximalNormalTranspose_full_flux S hS s circle0 side anchor V hVc hVtail
      u w chi chiTime hchi hchiTime hcchi huw hschi E).2.2

#print axioms actualMaximalNormalFullCover_H1_transpose
end KnotHolonomy.ContractRevision20261029.ActualMaximalNormalH1Transpose
end
