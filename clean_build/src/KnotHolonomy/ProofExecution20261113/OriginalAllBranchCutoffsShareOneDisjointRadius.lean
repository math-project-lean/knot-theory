import KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductCancelsInItsActualCutoffFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Manifold Topology MeasureTheory
open scoped Topology ContDiff Manifold ComplexConjugate unitInterval
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalHasItsFilledPositiveFrameTransition
open KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalCircleReadsItsActualSignedPeriods
open KnotHolonomy.ProofExecution20261113.OriginalUniqueGlobalRegularNormalHasItsActualTwoBranchWinding
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalBlowdownReadsItsActualOrderedCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame

open KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod
open KnotHolonomy.ProofExecution20261113.OriginalActualBranchCorrectionHasItsSignedSmallCircleLimit (the_actual_inverse_normal_correction_has_its_signed_small_circle_limit)

open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCorrectionPullsBackToTheActualSmallCircles
open KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductHasItsExactSimpleZeros
open KnotHolonomy.ProofExecution20261113.OriginalGlobalSheetProductCancelsInItsActualCutoffFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalAllBranchCutoffsShareOneDisjointRadius

private theorem commonDisk {ι M : Type} [Fintype ι] [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    (c : ι → OpenPartialHomeomorph M ℂ) (x : ι → M)
    (hs : ∀ i, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (c i))
    (hx : ∀ i, x i ∈ (c i).source) (hz : ∀ i, c i (x i) = 0)
    (hd : Pairwise (fun a b => Disjoint (c a).source (c b).source))
    (q : ι → ℝ) (hq : ∀ i, 0 < q i) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ i, ρ < q i) ∧
      let Ω := fun a : ι => {p : M | p ∈ (c a).source ∧ ‖c a p‖ < ρ}
      (∀ a, IsOpen (Ω a) ∧ x a ∈ Ω a) ∧
      Pairwise (fun a b => Disjoint (Ω a) (Ω b)) ∧
      (IsEmpty ι → (⋃ a, Ω a) = ∅ ∧ ∀ p, (∏ a : ι, c a p) = 1) := by
  have hall : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, r < q i :=
    Filter.eventually_all.mpr fun i => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hq i))
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨ρ,hρ,hlt⟩ := (hpos.and hall).exists
  refine ⟨ρ,hρ,hlt,?_⟩
  intro Ω
  refine ⟨?_,?_,?_⟩
  · intro a
    refine ⟨(c a).open_source.inter (isOpen_lt (hs a).continuous.norm continuous_const), hx a, ?_⟩
    rw [hz, norm_zero]
    exact hρ
  · intro a b hab
    exact (hd hab).mono (fun _ h => h.1) (fun _ h => h.1)
  · intro _he
    exact ⟨by simp, fun _ => by simp⟩

theorem all_actual_branch_cutoffs_share_one_disjoint_radius :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let Idx := ActualDoublePoint d × Bool
    let c := fun a : Idx => sourceSheetComplexChart d a.1 a.2
    let g := fun a : Idx => orderedBranchInverse d a.1 a.2
    let f := fun a : Idx => actualNumerator d a.1 a.2
    let U := fun p : PuncturedSource d => ∏ a : Idx, c a p
    let PT := fun p : PuncturedSource d =>
      LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p).toLinearMap
    let IT := fun p : PuncturedSource d =>
      LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    ∀ (R : Idx → ℝ) (B : Idx → ℂ → ℂ →L[ℝ] ℂ),
    (∀ a, 0 < R a) → (∀ a, ∀ᶠ u in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (B a) u) →
    (∀ a, 0 < (B a 0).det) →
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ a, ρ < R a ∧ ρ < (disjointDoublePointSites d a.1).radius) ∧
      let Ω := fun a : Idx => {p : PuncturedSource d | p ∈ (c a).source ∧ ‖c a p‖ < ρ}
      (∀ a : Idx, IsOpen (Ω a) ∧ globalIncidenceSource d a.1 a.2 ∈ Ω a) ∧
      Pairwise (fun a b => Disjoint (Ω a) (Ω b)) ∧
      (IsEmpty Idx → (⋃ a, Ω a) = ∅ ∧ ∀ p, U p = 1) ∧
      ∀ r : ℝ, 0 < r → r < ρ →
      ∃ (C : Idx → ℂ → ℂ →L[ℝ] ℂ) (T : Idx → PuncturedSource d → ℂ),
        ∀ a, ∀ p ∈ Ω a,
          let u := c a p
          ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (T a) p ∧ T a p ≠ 0 ∧
          ContDiffAt ℝ ∞ (C a) u ∧ 0 < (C a u).det ∧
          (u ≠ 0 → U p ≠ 0 ∧ T a p = C a u (u⁻¹ * f a u) * U p ∧
            (C a u).inverse (T a p / U p) = u⁻¹ * f a u) ∧
          (r ≤ ‖u‖ →
            let E := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (g a) (u,0)
            let v := (B a u).inverse (T a p / U p)
            C a u = B a u ∧ T a p = B a u (u⁻¹ * f a u) * U p ∧ v = u⁻¹ * f a u ∧
            ∃ hp : d.map (p : E2) ∉ doubleImages d.map,
              g a (u,0) = globalProperTransform d p ∧
              (PT p).mkQ (E (0,v)) = actualPositiveNormal d p hp ∧
              normalBlowdown d p hp ((PT p).mkQ (E (0,v))) =
                (IT p).mkQ (F (p : E2) (basis2 0))) := by
  intro K d Idx c g f U PT IT F R B hR hB hd
  have hsel := fun a : Idx =>
    the_global_sheet_product_cancels_in_its_actual_cutoff_frame
      d a.1 a.2 (R a) (hR a) (B a) (hB a) (hd a)
  choose q hq using hsel
  obtain ⟨ρ,hρ,hlt,hopen,hdisj,hempty⟩ :=
    commonDisk c (fun a => globalIncidenceSource d a.1 a.2)
      (fun a => sourceSheetComplexChart_smooth d a.1 a.2)
      (fun a => globalIncidenceSource_mem_sheet d a.1 a.2)
      (fun a => sourceSheetComplexChart_zero d a.1 a.2)
      (properTransformSheetOpen_pairwise d) q (fun a => (hq a).1)
  refine ⟨ρ,hρ,fun a => ⟨(hlt a).trans (hq a).2.1, (hlt a).trans (hq a).2.2.1⟩,?_⟩
  intro Ω
  refine ⟨hopen,hdisj,hempty,?_⟩
  intro r hr hrρ
  have hchoice := fun a : Idx => (hq a).2.2.2 r hr (hrρ.trans (hlt a))
  choose V C W T hs using hchoice
  refine ⟨C,fun a p => T a (c a p),?_⟩
  intro a p hp u
  obtain ⟨_,_,_,_,hout,hloc⟩ := hs a
  have he := hloc u (lt_trans hp.2 (hlt a))
  have heq : (sourceSheetComplexChart d a.1 a.2).symm u = p := (c a).left_inv hp.1
  dsimp only at he
  rw [heq] at he
  obtain ⟨hT,hn,hC,hdet,hoff,hann⟩ := he
  have hsm : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun z => T a (c a z)) p :=
    ContDiffAt.comp_contMDiffAt («I» := 𝓡∂ 2) (g := T a)
      (f := fun z : PuncturedSource d => c a z) (x := p) hT
      (sourceSheetComplexChart_smooth d a.1 a.2 p)
  refine ⟨hsm,hn,hC,hdet,hoff,?_⟩
  intro h E v
  exact ⟨hout u h,hann h⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let Idx := ActualDoublePoint d × Bool
    let c := fun a : Idx => sourceSheetComplexChart d a.1 a.2
    let g := fun a : Idx => orderedBranchInverse d a.1 a.2
    let f := fun a : Idx => actualNumerator d a.1 a.2
    let U := fun p : PuncturedSource d => ∏ a : Idx, c a p
    let PT := fun p : PuncturedSource d =>
      LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p).toLinearMap
    let IT := fun p : PuncturedSource d =>
      LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    ∀ (R : Idx → ℝ) (B : Idx → ℂ → ℂ →L[ℝ] ℂ),
    (∀ a, 0 < R a) → (∀ a, ∀ᶠ u in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (B a) u) →
    (∀ a, 0 < (B a 0).det) →
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ a, ρ < R a ∧ ρ < (disjointDoublePointSites d a.1).radius) ∧
      let Ω := fun a : Idx => {p : PuncturedSource d | p ∈ (c a).source ∧ ‖c a p‖ < ρ}
      (∀ a : Idx, IsOpen (Ω a) ∧ globalIncidenceSource d a.1 a.2 ∈ Ω a) ∧
      Pairwise (fun a b => Disjoint (Ω a) (Ω b)) ∧
      (IsEmpty Idx → (⋃ a, Ω a) = ∅ ∧ ∀ p, U p = 1) ∧
      ∀ r : ℝ, 0 < r → r < ρ →
      ∃ (C : Idx → ℂ → ℂ →L[ℝ] ℂ) (T : Idx → PuncturedSource d → ℂ),
        ∀ a, ∀ p ∈ Ω a,
          let u := c a p
          ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (T a) p ∧ T a p ≠ 0 ∧
          ContDiffAt ℝ ∞ (C a) u ∧ 0 < (C a u).det ∧
          (u ≠ 0 → U p ≠ 0 ∧ T a p = C a u (u⁻¹ * f a u) * U p ∧
            (C a u).inverse (T a p / U p) = u⁻¹ * f a u) ∧
          (r ≤ ‖u‖ →
            let E := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (g a) (u,0)
            let v := (B a u).inverse (T a p / U p)
            C a u = B a u ∧ T a p = B a u (u⁻¹ * f a u) * U p ∧ v = u⁻¹ * f a u ∧
            ∃ hp : d.map (p : E2) ∉ doubleImages d.map,
              g a (u,0) = globalProperTransform d p ∧
              (PT p).mkQ (E (0,v)) = actualPositiveNormal d p hp ∧
              normalBlowdown d p hp ((PT p).mkQ (E (0,v))) =
                (IT p).mkQ (F (p : E2) (basis2 0))) := all_actual_branch_cutoffs_share_one_disjoint_radius

end KnotHolonomy.ProofExecution20261113.OriginalAllBranchCutoffsShareOneDisjointRadius
