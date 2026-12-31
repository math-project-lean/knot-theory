import KnotHolonomy.ProofExecution20261113.OriginalRegularPositiveNormalHasASmoothTangentLift
import KnotHolonomy.ProofExecution20261113.OriginalCorePhysicalNormalCoordinatesVarySmoothly

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 32000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Module Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientLocalRegularity
open CompletionOrientedNormalFrame OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
attribute [local instance] CompletionNormalQuotientLocalRegularity.ambientFiberBundle
open OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform
open OriginalRegularPositiveNormalHasASmoothTangentLift
open OriginalCorePhysicalNormalCoordinatesVarySmoothly
open private goodCorePatch_open from KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes

namespace KnotHolonomy.ProofExecution20261113.OriginalRegularPositiveNormalHasSmoothCoreCoordinates

universe u

private theorem complex_readout {P : Type} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace 2) P] (U : Set P) (w : P → E2)
    (hw : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,E2) ∞ w U) :
    ∃ f : P → ℂ, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ f U ∧
      (∀ p, Complex.orthonormalBasisOneI.repr (f p) = w p) ∧
      ∀ p, f p = 0 ↔ w p = 0 := by
  let L := Complex.orthonormalBasisOneI.repr
  have hs : ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,ℂ) ∞ L.symm :=
    L.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff
  refine ⟨L.symm ∘ w,hs.comp_contMDiffOn hw,fun p => L.apply_symm_apply (w p),?_⟩
  intro p
  exact map_eq_zero_iff _ L.symm.injective

theorem the_actual_regular_positive_normal_has_smooth_core_coordinates :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let U := goodCorePatch d a ∩ {p : PuncturedSource d | d.map (p : E2) ∉ doubleImages d.map}
    IsOpen U ∧ ∃ f : PuncturedSource d → ℂ,
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ f U ∧
      (∀ p : PuncturedSource d, d.map (p : E2) ∈ doubleImages d.map → f p = 0) ∧
      ∀ p ∈ U, f p ≠ 0 ∧ ∀ hp : d.map (p : E2) ∉ doubleImages d.map,
        Complex.orthonormalBasisOneI.repr (f p) =
          normalCoordinates d a (Completion.surfaceCore d p)
            (coreNormalTransport d p (actualPositiveNormal d p hp)) ∧
        normalVector d a (Completion.surfaceCore d p) (Complex.orthonormalBasisOneI.repr (f p)) =
          coreNormalTransport d p (actualPositiveNormal d p hp) := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let R := {p : PuncturedSource d | d.map (p : E2) ∉ doubleImages d.map}
  let U := goodCorePatch d a ∩ R
  obtain ⟨ho,v,hv,hz,hn⟩ := the_actual_regular_positive_normal_has_a_smooth_tangent_lift d
  have hread := the_core_physical_coordinates_recover_the_normal_and_vary_smoothly d a
  have hc : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,E2) ∞ (fun p => corePhysicalCoordinates d a p (v p)) U :=
    hread.2 (𝓡∂ 2) U id v (fun _ hp => hp.1) contMDiffOn_id (hv.mono inter_subset_right)
  obtain ⟨f,hf,he,hzero⟩ := complex_readout U (fun p => corePhysicalCoordinates d a p (v p)) hc
  refine ⟨(goodCorePatch_open d a).inter ho,f,hf,?_,?_⟩
  · intro p hp
    apply (hzero p).mpr
    rw [hz p (fun h => h hp),map_zero]
  · intro p hp
    have hpU : p ∈ U := hp
    have hQ : (compactTangentImage d p).mkQ (v p) = actualPositiveNormal d p hpU.2 :=
      (hn p hpU.2).2.1
    have hV : normalVector d a (Completion.surfaceCore d p) (corePhysicalCoordinates d a p (v p)) =
        coreNormalTransport d p ((compactTangentImage d p).mkQ (v p)) :=
      (hread.1 p hpU.1 (v p)).2.1
    have hC : corePhysicalCoordinates d a p (v p) =
        normalCoordinates d a (Completion.surfaceCore d p)
          (coreNormalTransport d p ((compactTangentImage d p).mkQ (v p))) :=
      (hread.1 p hpU.1 (v p)).1
    rw [hQ] at hC hV
    constructor
    · intro h
      have h0 : corePhysicalCoordinates d a p (v p) = 0 := (hzero p).mp h
      rw [h0,map_zero] at hV
      apply (hn p hpU.2).2.2
      apply (coreNormalTransport d p).injective
      rw [map_zero]
      exact hV.symm
    · intro hp'
      rw [he p]
      exact ⟨hC,hV⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let U := goodCorePatch d a ∩ {p : PuncturedSource d | d.map (p : E2) ∉ doubleImages d.map}
    IsOpen U ∧ ∃ f : PuncturedSource d → ℂ,
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ f U ∧
      (∀ p : PuncturedSource d, d.map (p : E2) ∈ doubleImages d.map → f p = 0) ∧
      ∀ p ∈ U, f p ≠ 0 ∧ ∀ hp : d.map (p : E2) ∉ doubleImages d.map,
        Complex.orthonormalBasisOneI.repr (f p) =
          normalCoordinates d a (Completion.surfaceCore d p)
            (coreNormalTransport d p (actualPositiveNormal d p hp)) ∧
        normalVector d a (Completion.surfaceCore d p) (Complex.orthonormalBasisOneI.repr (f p)) =
          coreNormalTransport d p (actualPositiveNormal d p hp) := the_actual_regular_positive_normal_has_smooth_core_coordinates

end KnotHolonomy.ProofExecution20261113.OriginalRegularPositiveNormalHasSmoothCoreCoordinates
