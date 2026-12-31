import KnotHolonomy.ProofExecution20261113.OriginalOrderedBranchHasItsPositiveSourceFrame
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalVolumeLocalCoordinates
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 28000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold ComplexConjugate InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalBlowdownReadsItsActualOrderedCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame
open KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalReadsItsActualBlowdownSection

open KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform
open Bundle

open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.OriginalOrderedBranchIsTransverseThroughItsCenter
open KnotHolonomy.ProofExecution20261113.OriginalOrderedBranchHasItsPositiveSourceFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalOrderedBranchProvidesBothPositiveCenterFrames

private theorem chart_readout {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W]
    (χ : OpenPartialHomeomorph W (EuclideanHalfSpace 4))
    (e : OpenPartialHomeomorph W (ℂ × ℂ))
    (A : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ)) (R : E4 ≃L[ℝ] (ℂ × ℂ)) (s : E4)
    (g : ℂ × ℂ → W) (hg : ContMDiffAt 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) ∞ g 0)
    (hinv : ∀ q, g q = e.symm (A q)) (ht : A 0 ∈ e.target)
    (hm : χ ∈ IsManifold.maximalAtlas (𝓡∂ 4) 1 W)
    (hχ : g 0 ∈ χ.source)
    (hcoord : ∀ v ∈ (χ.extend (𝓡∂ 4)).target, R (-s + v) ∈ e.target ∧
      (χ.extend (𝓡∂ 4)).symm v = e.symm (R (-s + v))) :
    ∀ q : ℂ × ℂ, mvfderiv (𝓡∂ 4) (χ.extend (𝓡∂ 4)) (g 0)
      (mfderiv 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) g 0 q) = R.symm (A q) := by
  let X := χ.extend (𝓡∂ 4)
  let L := A.trans R.symm
  have he : X ∘ g =ᶠ[𝓝 0] fun q => s + L q := by
    filter_upwards [hg.continuousAt.eventually (χ.open_source.mem_nhds hχ),
      A.continuous.continuousAt.eventually (e.open_target.mem_nhds ht)] with q hq ha
    have hx : g q ∈ X.source := by
      change g q ∈ (χ.extend (𝓡∂ 4)).source
      rwa [OpenPartialHomeomorph.extend_source]
    obtain ⟨hv,hd⟩ := hcoord _ (X.map_source hx)
    have h : R (-s + X (g q)) = A q := by
      apply e.symm.injOn hv ha
      exact hd.symm.trans ((X.left_inv hx).trans (hinv q))
    have h' : -s + X (g q) = L q := by
      exact R.injective (h.trans (R.apply_symm_apply _).symm)
    change X (g q) = s + L q
    rw [← h', add_neg_cancel_left]
  have hd : fderiv ℝ (X ∘ g) 0 = L.toContinuousLinearMap := by
    rw [he.fderiv_eq]
    exact (L.hasFDerivAt.const_add s).fderiv
  intro q
  have H := mvfderiv_comp_apply 0 (χ.mdifferentiableAt_extend hm hχ)
    (hg.mdifferentiableAt (by simp)) q
  rw [mvfderiv_eq_fderiv] at H
  change fderiv ℝ (X ∘ g) 0 q = _ at H
  rw [hd] at H
  exact H.symm

private theorem transported_det {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] (X : W → E4) (g : ℂ × ℂ → W)
    (z : W) (hz : g 0 = z) (L : ℂ × ℂ → E4)
    (h : ∀ q : ℂ × ℂ, mvfderiv (𝓡∂ 4) X (g 0)
      (mfderiv 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) g 0 q) = L q) :
    let E := mfderiv 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) g (0,0)
    let v : Fin 4 → ℂ × ℂ := ![(1,0),(Complex.I,0),(0,1),(0,Complex.I)]
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (fun i => L (v i)) = 1 →
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (fun i => mvfderiv (𝓡∂ 4) X z
      (![E (1,0), E (Complex.I,0), E (0,1), E (0,Complex.I)] i)) = 1 := by
  subst z
  intro E v hd
  refine Eq.trans (congrArg (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ?_) hd
  funext i
  fin_cases i
  · exact h (1,0)
  · exact h (Complex.I,0)
  · exact h (0,1)
  · exact h (0,Complex.I)

theorem the_ordered_branch_provides_both_positive_center_frames :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let c := sourceSheetComplexChart d y b
    let p := c.symm
    let g := orderedBranchInverse d y b
    let E := mfderiv 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) g (0,0)
    let D := mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) (p 0)
    let T := mfderiv 𝓘(ℝ,ℂ) (𝓡∂ 2) p 0
    ∃ t : Fin 2 → TangentSpace (𝓡∂ 2) (p 0),
      Completion.PositiveSourceFrame d (p 0) t ∧
      Completion.PositiveAmbientFrame d (globalProperTransform d (p 0))
        ![D (t 0), D (t 1), E (0,1), E (0,Complex.I)] ∧
      t = ![T (1 : ℂ), T Complex.I] ∧ D (t 0) = E (1,0) ∧ D (t 1) = E (Complex.I,0) := by
  intro K d y b c p g E D T
  obtain ⟨ht,_,h₀,h₁,hdet,hg0,hg⟩ := the_ordered_branch_has_its_positive_source_frame d y b
  refine ⟨![T (1 : ℂ), T Complex.I],ht,?_,rfl,h₀,h₁⟩
  let x := globalExceptionalLocal d y (siteExceptionalPole b)
  let χ := globalLocalChart d y x
  let e := globalCompactFormNativeChart d y b
  let A := branchOrder d y b
  have hcenter : globalProperTransform d (p 0) = globalLocalSiteInclusion d y x := by
    have h0 := (the_ordered_branch_is_transverse_through_its_center d y b).1
    have hp : p 0 ∈ properTransformSheetOpen d (y, b) := c.map_target h0
    have hcen : (p 0 : E2) = siteSheetCenter (disjointDoublePointSites d y) b := by
      have h := sourceSheetComplexInverse_val d y b (u := 0)
        (by simpa using (disjointDoublePointSites d y).radius_pos)
      exact h.trans (by simp only [siteSheetParameter, map_zero, add_zero])
    rw [globalProperTransform_on_sheet d (y, b) ⟨p 0, hp⟩]
    apply congrArg (globalLocalSiteInclusion d y)
    apply Subtype.ext
    change siteSourceLift (disjointDoublePointSites d y) b (p 0 : E2) = _
    rw [hcen]
    exact siteSourceLift_center _ b
  have hχ : globalProperTransform d (p 0) ∈ χ.source := by
    rw [hcenter]
    exact globalPieceChart_mem_source d (.inr ⟨y,x⟩)
  have hchoice : localVolumeNativeChoice x.val = b := by
    change (if blowupHeight (siteExceptionalPole b) ≠ -1 then false else true) = b
    cases b
    · exact ite_eq_left (northSphere_height_ne_neg_one 0)
    · exact ite_eq_right (not_not.mpr ((southSphere_height_eq_neg_one_iff 0).mpr rfl))
  have htgt : A 0 ∈ e.target := by
    let s := disjointDoublePointSites d y
    have hx : x.val = siteSourceLift s b (siteSheetCenter s b) := (siteSourceLift_center s b).symm
    have hx' : globalLocalSiteInclusion d y x ∈ e.source := by
      refine ⟨x,?_,rfl⟩
      simp only [globalCompactFormRestrictedChart, OpenPartialHomeomorph.subtypeRestr_source,
        mem_preimage]
      change x.val ∈ (sheetComplexChart b).source
      rw [hx]
      exact siteSourceLift_mem_sheetComplexChart _ _ _
    have he : e (globalLocalSiteInclusion d y x) = A 0 := by
      change globalCompactFormNativeChart d y b (globalLocalSiteInclusion d y x) = A 0
      rw [map_zero, globalCompactFormNativeChart_apply, hx]
      change sheetComplexChart b (siteSourceLift s b (siteSheetCenter s b)) = _
      rw [sheetComplexChart_siteSourceLift, siteSheetCoordinate_center]
      exact Prod.ext rfl (map_zero (sheetFiberCorrection s b))
    exact he ▸ e.map_source hx'
  have hm : χ ∈ IsManifold.maximalAtlas (𝓡∂ 4) 1 (GlobalBlowup d) :=
    IsManifold.subset_maximalAtlas (show χ ∈ atlas (EuclideanHalfSpace 4) (GlobalBlowup d) from
      ⟨.inr ⟨y,x⟩, rfl⟩)
  have hgcenter : g 0 = globalProperTransform d (p 0) := hg0
  have hd := chart_readout χ e A complexCoordinates (selectedLocalChartShift x.val)
    g hg (fun _ => rfl) htgt hm (by rw [hgcenter]; exact hχ) (by
      intro v hv
      have H := globalLocalVolume_coordinate_data d y x v hv
      rw [hchoice] at H
      exact H)
  refine ⟨.inr ⟨y,x⟩,hχ,?_⟩
  have hcoef (v : E4) : globalOrientationCoefficient d (.inr ⟨y,x⟩) v = 1 := rfl
  rw [hcoef, one_mul]
  change 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
    (fun i => mvfderiv (𝓡∂ 4) (χ.extend (𝓡∂ 4)) (globalProperTransform d (p 0))
      (![D (T (1 : ℂ)), D (T Complex.I), E (0,1), E (0,Complex.I)] i))
  have h0 : D (T (1 : ℂ)) = E (1,0) := h₀
  have h1 : D (T Complex.I) = E (Complex.I,0) := h₁
  rw [h0,h1]
  exact lt_of_lt_of_eq zero_lt_one
    (transported_det (χ.extend (𝓡∂ 4)) g _ hg0 (fun q => complexFour (A q)) hd hdet).symm

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let c := sourceSheetComplexChart d y b
    let p := c.symm
    let g := orderedBranchInverse d y b
    let E := mfderiv 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) g (0,0)
    let D := mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) (p 0)
    let T := mfderiv 𝓘(ℝ,ℂ) (𝓡∂ 2) p 0
    ∃ t : Fin 2 → TangentSpace (𝓡∂ 2) (p 0),
      Completion.PositiveSourceFrame d (p 0) t ∧
      Completion.PositiveAmbientFrame d (globalProperTransform d (p 0))
        ![D (t 0), D (t 1), E (0,1), E (0,Complex.I)] ∧
      t = ![T (1 : ℂ), T Complex.I] ∧ D (t 0) = E (1,0) ∧ D (t 1) = E (Complex.I,0) := the_ordered_branch_provides_both_positive_center_frames

end KnotHolonomy.ProofExecution20261113.OriginalOrderedBranchProvidesBothPositiveCenterFrames
