import KnotHolonomy.ProofExecution20261113.OriginalOrderedBranchSuppliesItsPositiveCoreTransition
import KnotHolonomy.ProofExecution20261113.OriginalAllBranchCutoffsShareOneDisjointRadius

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
open OriginalOrderedBranchSuppliesItsPositiveCoreTransition OriginalAllBranchCutoffsShareOneDisjointRadius
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalHasItsFilledPositiveFrameTransition
open KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalCircleReadsItsActualSignedPeriods
open KnotHolonomy.ProofExecution20261113.OriginalUniqueGlobalRegularNormalHasItsActualTwoBranchWinding
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalBlowdownReadsItsActualOrderedCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame
open KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCorrectionPullsBackToTheActualSmallCircles
open KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductHasItsExactSimpleZeros
open KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductCancelsInItsActualCutoffFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalDisjointBranchCutoffsRecoverTheSameRegularNormal

theorem the_actual_core_branch_cutoffs_recover_the_same_regular_normal :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let Idx := ActualDoublePoint d × Bool
    let c := fun a : Idx => sourceSheetComplexChart d a.1 a.2
    let g := fun a : Idx => orderedBranchInverse d a.1 a.2
    let f := fun a : Idx => actualNumerator d a.1 a.2
    let U := fun p : PuncturedSource d => ∏ a : Idx, c a p
    let A := fun a : Idx => Completion.surfaceCore d ((c a).symm 0)
    ∃ (B : Idx → ℂ → ℂ →L[ℝ] ℂ) (ρ : ℝ), 0 < ρ ∧
      (∀ a, 0 < (B a 0).det ∧ ρ < (disjointDoublePointSites d a.1).radius ∧
        ∀ u z : ℂ,
          let p := (c a).symm u
          let E := mfderiv 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) (g a) (u,0)
          B a u z = Complex.orthonormalBasisOneI.repr.symm
            (normalCoordinates d (A a) (Completion.surfaceCore d p)
              (coreNormalTransport d p ((compactTangentImage d p).mkQ (E (0,z)))))) ∧
      let Ω := fun a : Idx => {p : PuncturedSource d | p ∈ (c a).source ∧ ‖c a p‖ < ρ}
      (∀ a, IsOpen (Ω a) ∧ globalIncidenceSource d a.1 a.2 ∈ Ω a ∧
        Ω a ⊆ goodCorePatch d (A a) ∧
        Disjoint (Ω a) (range (outerSourceCircle d) ∪ range (innerSourceCircle d))) ∧
      Pairwise (fun a b => Disjoint (Ω a) (Ω b)) ∧
      (IsEmpty Idx → (⋃ a, Ω a) = ∅ ∧ ∀ p, U p = 1) ∧
      ∀ r : ℝ, 0 < r → r < ρ →
      ∃ T : Idx → PuncturedSource d → ℂ, ∀ a, ∀ p ∈ Ω a,
        let u := c a p
        ContMDiffAt (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (T a) p ∧ T a p ≠ 0 ∧
        ContDiffAt ℝ ∞ (B a) u ∧
        (r ≤ ‖u‖ → U p ≠ 0 ∧ T a p = B a u (u⁻¹ * f a u) * U p ∧
          ∃ hp : d.map (p : E2) ∉ doubleImages d.map,
            Complex.orthonormalBasisOneI.repr (T a p / U p) =
              normalCoordinates d (A a) (Completion.surfaceCore d p)
                (coreNormalTransport d p (actualPositiveNormal d p hp)) ∧
            normalVector d (A a) (Completion.surfaceCore d p)
              (Complex.orthonormalBasisOneI.repr (T a p / U p)) =
                coreNormalTransport d p (actualPositiveNormal d p hp)) := by
  intro K d G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  intro Idx c g f U A
  have hbranch := fun a : Idx =>
    the_actual_ordered_branch_supplies_a_positive_core_transition d a.1 a.2
  choose B hB using hbranch
  have hradius := fun a : Idx => Metric.mem_nhds_iff.mp (hB a).2.2
  choose R hR using hradius
  have hsm (a : Idx) : ∀ᶠ u in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (B a) u := by
    filter_upwards [(hB a).2.2] with u hu using hu.2.2.2.1
  obtain ⟨ρ,hρ,hsmall,hopen,hdisj,hempty,hcut⟩ :=
    all_actual_branch_cutoffs_share_one_disjoint_radius d R B
      (fun a => (hR a).1) hsm (fun a => (hB a).2.1)
  refine ⟨B,ρ,hρ,fun a => ⟨(hB a).2.1,(hsmall a).2,fun u z => (hB a).1 u z⟩,?_⟩
  intro Ω
  have hin (a : Idx) (p : PuncturedSource d) (hp : p ∈ Ω a) :
      c a p ∈ Metric.ball (0 : ℂ) (R a) := by
    rw [Metric.mem_ball,dist_zero_right]
    exact lt_trans hp.2 (hsmall a).1
  refine ⟨?_,hdisj,hempty,?_⟩
  · intro a
    refine ⟨(hopen a).1,(hopen a).2,?_,?_⟩
    · intro p hp
      have hm : (c a).symm (c a p) ∈ goodCorePatch d (A a) :=
        ((hR a).2 (hin a p hp)).2.1
      rwa [(c a).left_inv hp.1] at hm
    · rw [source_boundary_parametrizations]
      apply Set.disjoint_left.mpr
      intro p hp hb
      have hi : (𝓡∂ 2).IsInteriorPoint p :=
        (puncturedSource_isInteriorPoint_iff d p).mpr
          (properTransformSheet_source_interior d a ⟨p,hp.1⟩)
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).mp hi hb
  · intro r hr hrρ
    obtain ⟨_,T,hT⟩ := hcut r hr hrρ
    refine ⟨T,?_⟩
    intro a p hp u
    have heq : (sourceSheetComplexChart d a.1 a.2).symm u = p := (c a).left_inv hp.1
    have hloc := (hR a).2 (hin a p hp)
    obtain ⟨ht,hn,_,_,hoff,hann⟩ := hT a p hp
    refine ⟨ht,hn,hloc.2.2.2.1,?_⟩
    intro h
    have hne : u ≠ 0 := norm_pos_iff.mp (hr.trans_le h)
    have hu : U p ≠ 0 := (hoff hne).1
    obtain ⟨_,hprod,hv,hreg,_,hq,_⟩ := hann h
    let w := u⁻¹ * f a u
    let E := mfderiv 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) (g a) (u,0)
    have hw : (compactTangentImage d p).mkQ (E (0,w)) = actualPositiveNormal d p hreg := by
      change (B a u).inverse (T a p / U p) = w at hv
      rw [← hv]
      exact hq
    have hdiv : T a p / U p = B a u w := (div_eq_iff hu).mpr hprod
    have hval := (hB a).1 u w
    have hrec := (hloc.2.2.2.2.2 w).1
    change normalVector d (A a) (Completion.surfaceCore d ((c a).symm u))
        (Complex.orthonormalBasisOneI.repr (B a u w)) =
        coreNormalTransport d ((c a).symm u)
          ((compactTangentImage d ((c a).symm u)).mkQ (E (0,w))) at hrec
    change B a u w = Complex.orthonormalBasisOneI.repr.symm
        (normalCoordinates d (A a) (Completion.surfaceCore d ((c a).symm u))
          (coreNormalTransport d ((c a).symm u)
            ((compactTangentImage d ((c a).symm u)).mkQ (E (0,w))))) at hval
    have hpoint : (c a).symm u = p := heq
    rw [hpoint,hw] at hval hrec
    refine ⟨hu,hprod,hreg,?_,?_⟩
    · rw [hdiv,hval,LinearIsometryEquiv.apply_symm_apply]
    · rw [hdiv]
      exact hrec

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let Idx := ActualDoublePoint d × Bool
    let c := fun a : Idx => sourceSheetComplexChart d a.1 a.2
    let g := fun a : Idx => orderedBranchInverse d a.1 a.2
    let f := fun a : Idx => actualNumerator d a.1 a.2
    let U := fun p : PuncturedSource d => ∏ a : Idx, c a p
    let A := fun a : Idx => Completion.surfaceCore d ((c a).symm 0)
    ∃ (B : Idx → ℂ → ℂ →L[ℝ] ℂ) (ρ : ℝ), 0 < ρ ∧
      (∀ a, 0 < (B a 0).det ∧ ρ < (disjointDoublePointSites d a.1).radius ∧
        ∀ u z : ℂ,
          let p := (c a).symm u
          let E := mfderiv 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) (g a) (u,0)
          B a u z = Complex.orthonormalBasisOneI.repr.symm
            (normalCoordinates d (A a) (Completion.surfaceCore d p)
              (coreNormalTransport d p ((compactTangentImage d p).mkQ (E (0,z)))))) ∧
      let Ω := fun a : Idx => {p : PuncturedSource d | p ∈ (c a).source ∧ ‖c a p‖ < ρ}
      (∀ a, IsOpen (Ω a) ∧ globalIncidenceSource d a.1 a.2 ∈ Ω a ∧
        Ω a ⊆ goodCorePatch d (A a) ∧
        Disjoint (Ω a) (range (outerSourceCircle d) ∪ range (innerSourceCircle d))) ∧
      Pairwise (fun a b => Disjoint (Ω a) (Ω b)) ∧
      (IsEmpty Idx → (⋃ a, Ω a) = ∅ ∧ ∀ p, U p = 1) ∧
      ∀ r : ℝ, 0 < r → r < ρ →
      ∃ T : Idx → PuncturedSource d → ℂ, ∀ a, ∀ p ∈ Ω a,
        let u := c a p
        ContMDiffAt (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ (T a) p ∧ T a p ≠ 0 ∧
        ContDiffAt ℝ ∞ (B a) u ∧
        (r ≤ ‖u‖ → U p ≠ 0 ∧ T a p = B a u (u⁻¹ * f a u) * U p ∧
          ∃ hp : d.map (p : E2) ∉ doubleImages d.map,
            Complex.orthonormalBasisOneI.repr (T a p / U p) =
              normalCoordinates d (A a) (Completion.surfaceCore d p)
                (coreNormalTransport d p (actualPositiveNormal d p hp)) ∧
            normalVector d (A a) (Completion.surfaceCore d p)
              (Complex.orthonormalBasisOneI.repr (T a p / U p)) =
                coreNormalTransport d p (actualPositiveNormal d p hp)) := the_actual_core_branch_cutoffs_recover_the_same_regular_normal

end KnotHolonomy.ProofExecution20261113.OriginalDisjointBranchCutoffsRecoverTheSameRegularNormal
