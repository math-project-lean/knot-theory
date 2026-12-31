import KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOrderedBranchIsTransverseThroughItsCenter

private theorem transverseSheet {S W : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    (c : OpenPartialHomeomorph S ℂ) (T : S → W) (g : ℂ × ℂ → W)
    (hc : c.MDifferentiable (𝓡∂ 2) 𝓘(ℝ,ℂ))
    (hT : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ T)
    (hval : ∀ u ∈ c.target, g (u,0) = T (c.symm u))
    (u : ℂ) (hu : u ∈ c.target)
    (hg : ContMDiffAt 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) ∞ g (u,0))
    (hi : Injective (mfderiv 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) g (u,0))) :
    let E := mfderiv 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) g (u,0)
    let A := LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) T (c.symm u)).toLinearMap
    (∀ z : ℂ, E (0,z) ∈ A ↔ z = 0) ∧ Injective (fun z : ℂ => A.mkQ (E (0,z))) := by
  intro E A
  let L := ContinuousLinearMap.inl ℝ ℂ ℂ
  have he : g ∘ L =ᶠ[𝓝 u] T ∘ c.symm := by
    filter_upwards [c.open_target.mem_nhds hu] with x hx using hval x hx
  have hL : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ × ℂ) L u :=
    ((show ContDiff ℝ ∞ L from L.contDiff).contMDiff u).mdifferentiableAt (by simp)
  have heq : mfderiv 𝓘(ℝ,ℂ) (𝓡∂ 4) (g ∘ L) u =
      mfderiv 𝓘(ℝ,ℂ) (𝓡∂ 4) (T ∘ c.symm) u := he.mfderiv_eq
  rw [mfderiv_comp u (hg.mdifferentiableAt (by simp)) hL,
    mfderiv_comp u ((hT _).mdifferentiableAt (by simp)) (hc.symm.mdifferentiableAt hu)] at heq
  have hzero (z : ℂ) : E (0,z) ∈ A ↔ z = 0 := by
    constructor
    · rintro ⟨w,hw⟩
      obtain ⟨a,rfl⟩ := hc.symm.mfderiv_surjective hu w
      have h := DFunLike.congr_fun heq a
      have hin : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ × ℂ) L u a = (a,0) := by
        rw [mfderiv_eq_fderiv,L.fderiv]
        rfl
      have hpair : E (a,0) = E (0,z) := by
        rw [← hin]
        exact h.trans hw
      exact (congrArg Prod.snd (hi hpair)).symm
    · rintro rfl
      change E 0 ∈ A
      rw [map_zero]
      exact A.zero_mem
  refine ⟨hzero,?_⟩
  intro z w h
  apply sub_eq_zero.mp
  apply (hzero _).mp
  rw [← Submodule.Quotient.mk_eq_zero]
  change A.mkQ (E (0,z - w)) = 0
  rw [show ((0 : ℂ),z-w) = (0,z) - (0,w) by simp, map_sub, map_sub]
  exact sub_eq_zero.mpr h

private theorem verticalSmooth {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    (g : ℂ × ℂ → W) (S : Set (ℂ × ℂ)) (U : Set ℂ)
    (ho : IsOpen S) (hs : ContMDiffOn 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) ∞ g S)
    (hU : ∀ u ∈ U, (u,(0 : ℂ)) ∈ S) (z : ℂ) :
    ContMDiffOn 𝓘(ℝ,ℂ) (𝓡∂ 4).tangent ∞
      (fun u => (⟨g (u,0),mfderiv 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) g (u,0) (0,z)⟩ :
        TangentBundle (𝓡∂ 4) W)) U := by
  let V := fun u : ℂ => (⟨(u,(0 : ℂ)),((0 : ℂ),z)⟩ :
    TangentBundle 𝓘(ℝ,ℂ × ℂ) (ℂ × ℂ))
  have hV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ × ℂ).tangent ∞ V := by
    have hf : ContDiff ℝ ∞ (fun u : ℂ => ((u,(0 : ℂ)),((0 : ℂ),z))) :=
      (contDiff_id.prodMk contDiff_const).prodMk contDiff_const
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ,ℂ × ℂ))).comp hf.contMDiff
  have ht := hs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) ho.uniqueMDiffOn
  apply (ht.comp hV.contMDiffOn (fun u hu => hU u hu)).congr
  intro u hu
  change _ = (⟨g (u,0),mfderivWithin 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) g S (u,0) (0,z)⟩ :
    TangentBundle (𝓡∂ 4) W)
  rw [mfderivWithin_of_isOpen ho (hU u hu)]

private theorem chartInjective {W X : Type}
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    (U : TopologicalSpace.Opens W)
    (e : Diffeomorph 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) X U ∞)
    (l : OpenPartialHomeomorph X (ℂ × ℂ))
    (hl : l ∈ IsManifold.maximalAtlas 𝓘(ℝ,ℂ × ℂ) ∞ X)
    (a : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ)) (r : ℂ × ℂ) (hr : a r ∈ l.target) :
    let f := fun q => (e (l.symm (a q))).val
    ContMDiffAt 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) ∞ f r ∧
    Injective (mfderiv 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) f r) := by
  intro f
  let J := 𝓘(ℝ,ℂ × ℂ)
  have ha : ContMDiffAt J J ∞ a r := a.contDiff.contMDiff r
  have hi : ContMDiffAt J J ∞ l.symm (a r) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hl).contMDiffAt (l.open_target.mem_nhds hr)
  have he := e.contMDiff (l.symm (a r))
  have hv : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (Subtype.val : U → W) := contMDiff_subtype_val
  have hia : ContMDiffAt J J ∞ (l.symm ∘ a) r := hi.comp r ha
  have heia : ContMDiffAt J (𝓡∂ 4) ∞ (e ∘ l.symm ∘ a) r := he.comp r hia
  refine ⟨(hv _).comp r heia,?_⟩
  have hloc : l.MDifferentiable J J :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hl).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hl).mdifferentiableOn (by simp)⟩
  have hin : Injective (mfderiv J J a r) := by
    rw [mfderiv_eq_fderiv]
    exact (show Injective (fderiv ℝ a r) by rw [a.hasFDerivAt.fderiv]; exact a.injective)
  have hed : Injective (mfderiv J (𝓡∂ 4) e (l.symm (a r))) := by
    rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe e (by simp)]
    exact (e.mfderivToContinuousLinearEquiv (by simp) _).injective
  have hvd := (IsImmersion.of_opens (I := 𝓡∂ 4) (n := ∞) U).mfderiv_injective (by simp)
  change Injective (mfderiv J (𝓡∂ 4) (Subtype.val ∘ e ∘ l.symm ∘ a : ℂ × ℂ → W) r)
  rw [mfderiv_comp r ((hv _).mdifferentiableAt (by simp)) (heia.mdifferentiableAt (by simp)),
      mfderiv_comp r (he.mdifferentiableAt (by simp)) (hia.mdifferentiableAt (by simp)),
      mfderiv_comp r (hi.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp))]
  exact (hvd _).comp (hed.comp ((hloc.symm.mfderiv_injective hr).comp hin))
private theorem sameTangentPoint {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] {q r : W} (h : q = r) (v : E4) :
    (⟨q,v⟩ : TangentBundle (𝓡∂ 4) W) = ⟨r,v⟩ := by
  cases h
  rfl

theorem the_ordered_branch_is_transverse_through_its_center :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let c := sourceSheetComplexChart d y b
    let p := c.symm
    let g := orderedBranchInverse d y b
    let E := fun u : ℂ => mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) g (u,0)
    let v := fun u z : ℂ => E u (0,z)
    (0 : ℂ) ∈ c.target ∧ ContMDiffOn 𝓘(ℝ,ℂ) (𝓡∂ 2) ∞ p c.target ∧
    (∀ u ∈ c.target, g (u,0) = globalProperTransform d (p u) ∧
      ContMDiffAt 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) ∞ g (u,0) ∧
      Injective (E u) ∧
      (∀ z, v u z ∈ properTangentImage d (p u) ↔ z = 0) ∧
      Injective (fun z => (properTangentImage d (p u)).mkQ (v u z))) ∧
    ∀ z : ℂ, ContMDiffOn 𝓘(ℝ,ℂ) (𝓡∂ 4).tangent ∞
      (fun u => (⟨globalProperTransform d (p u),v u z⟩ : TangentBundle (𝓡∂ 4) (GlobalBlowup d)))
      c.target := by
  intro K d y b c p g E v
  have hfwd : ContMDiff (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ c :=
    (siteSheetCoordinate_smooth (disjointDoublePointSites d y) b).comp
      (puncturedSource_inclusion_smooth d)
  have hp : ContMDiffOn 𝓘(ℝ,ℂ) (𝓡∂ 2) ∞ p c.target := by
    let f := siteSheetParameter (disjointDoublePointSites d y) b
    have hparam : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E2) ∞ f :=
      contMDiff_const.add Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contMDiff
    intro u hu
    apply ContMDiffAt.contMDiffWithinAt
    rw [ContMDiffAt.iff_comp_isImmersionAtOfComplement
      (puncturedSource_inclusion_immersion d (p u))]
    have htarget := c.open_target.mem_nhds hu
    refine ⟨c.continuousOn_symm.continuousAt htarget, (hparam u).congr_of_eventuallyEq ?_⟩
    filter_upwards [htarget] with z hz
    change (p z : E2) = f z
    have he : siteSheetCoordinate (disjointDoublePointSites d y) b (p z : E2) = z :=
      c.right_inv hz
    exact (siteSheetParameter_coordinate (disjointDoublePointSites d y) b (p z : E2)).symm.trans
      (congrArg f he)
  have hc : c.MDifferentiable (𝓡∂ 2) 𝓘(ℝ,ℂ) :=
    ⟨hfwd.contMDiffOn.mdifferentiableOn (by simp),
      hp.mdifferentiableOn (by simp)⟩
  have h0 : (0 : ℂ) ∈ c.target := by
    change (0 : ℂ) ∈ Metric.ball 0 (disjointDoublePointSites d y).radius
    exact Metric.mem_ball_self (disjointDoublePointSites d y).radius_pos
  have hval (u : ℂ) (hu : u ∈ c.target) : g (u,0) = globalProperTransform d (p u) :=
    ((the_original_ordered_branch_blowdown_reads_its_physical_normal_differential d y b).2.2 u hu).1
  let a := branchOrder d y b
  let loc := (sheetComplexChart b).subtypeRestr ⟨globalExceptionalLocal d y (northSphere 0)⟩
  have ha : sheetComplexChart b ∈ atlas (ℂ × ℂ) LocalBlowup := by
    change sheetComplexChart b ∈ ({northBlowupChart, southBlowupChart} : Set _)
    cases b <;> simp [sheetComplexChart]
  have hloc : loc ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ × ℂ) ∞ (globalLocalOpen d y) :=
    StructureGroupoid.subtypeRestr_mem_maximalAtlas ha ⟨globalExceptionalLocal d y (northSphere 0)⟩
  let S := a ⁻¹' loc.target
  have hS (u : ℂ) (hu : u ∈ c.target) : (u,(0 : ℂ)) ∈ S := by
    let x := properTransformSheetLocal d (y,b) ⟨p u,c.map_target hu⟩
    have hx : x ∈ loc.source := by
      simp only [loc, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage]
      change siteSourceLift (disjointDoublePointSites d y) b (p u : E2) ∈ (sheetComplexChart b).source
      exact siteSourceLift_mem_sheetComplexChart _ b (p u : E2)
    have he : loc x = a (u,0) := by
      change sheetComplexChart b (siteSourceLift (disjointDoublePointSites d y) b (p u : E2)) = _
      rw [sheetComplexChart_siteSourceLift]
      have hcu : siteSheetCoordinate (disjointDoublePointSites d y) b (p u : E2) = u := c.right_inv hu
      rw [hcu]
      change (0, sheetFiberCorrection (disjointDoublePointSites d y) b u) =
        (sheetFiberCorrection (disjointDoublePointSites d y) b 0,
          sheetFiberCorrection (disjointDoublePointSites d y) b u)
      rw [map_zero]
    change a (u,0) ∈ loc.target
    rw [← he]
    exact loc.map_source hx
  have hf : ContMDiff 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) ∞ (id : globalLocalOpen d y → globalLocalOpen d y) := by
    apply (ContMDiff.subtypeVal_comp_iff (globalLocalOpen d y) _).mp
    have hi : ContMDiff 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,ℂ × ℂ) ∞
        (Subtype.val : globalLocalOpen d y → LocalBlowup) := contMDiff_subtype_val
    exact localBlowup_model_forward_smooth.comp hi
  have hr : ContMDiff (𝓡∂ 4) 𝓘(ℝ,ℂ × ℂ) ∞ (id : globalLocalOpen d y → globalLocalOpen d y) := by
    apply (ContMDiff.subtypeVal_comp_iff (globalLocalOpen d y) _).mp
    have hi : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞
        (Subtype.val : globalLocalOpen d y → LocalBlowup) := contMDiff_subtype_val
    exact localBlowup_model_inverse_smooth.comp hi
  let j : Diffeomorph 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) (globalLocalOpen d y) (globalLocalOpen d y) ∞ :=
    { toEquiv := Equiv.refl _, contMDiff_toFun := hf, contMDiff_invFun := hr }
  let e := j.trans (globalLocalSiteDiffeomorph d y)
  have hchart (r : ℂ × ℂ) (hr : r ∈ S) :
      ContMDiffAt 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) ∞ g r ∧
      Injective (mfderiv 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) g r) :=
    chartInjective (globalLocalSiteImage d y) e loc hloc a r hr
  refine ⟨h0,hp,?_,?_⟩
  · intro u hu
    obtain ⟨hg,hi⟩ := hchart _ (hS u hu)
    exact ⟨hval u hu,hg,hi,transverseSheet c (globalProperTransform d) g hc
      (globalProperTransform_smooth d) hval u hu hg hi⟩
  · intro z
    have ho : IsOpen S := loc.open_target.preimage a.continuous
    have hg : ContMDiffOn 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) ∞ g S :=
      fun r hr => (hchart r hr).1.contMDiffWithinAt
    apply (verticalSmooth g S c.target ho hg hS z).congr
    intro u hu
    exact sameTangentPoint (hval u hu).symm (v u z)

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let c := sourceSheetComplexChart d y b
    let p := c.symm
    let g := orderedBranchInverse d y b
    let E := fun u : ℂ => mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) g (u,0)
    let v := fun u z : ℂ => E u (0,z)
    (0 : ℂ) ∈ c.target ∧ ContMDiffOn 𝓘(ℝ,ℂ) (𝓡∂ 2) ∞ p c.target ∧
    (∀ u ∈ c.target, g (u,0) = globalProperTransform d (p u) ∧
      ContMDiffAt 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) ∞ g (u,0) ∧
      Injective (E u) ∧
      (∀ z, v u z ∈ properTangentImage d (p u) ↔ z = 0) ∧
      Injective (fun z => (properTangentImage d (p u)).mkQ (v u z))) ∧
    ∀ z : ℂ, ContMDiffOn 𝓘(ℝ,ℂ) (𝓡∂ 4).tangent ∞
      (fun u => (⟨globalProperTransform d (p u),v u z⟩ : TangentBundle (𝓡∂ 4) (GlobalBlowup d)))
      c.target := the_ordered_branch_is_transverse_through_its_center

end KnotHolonomy.ProofExecution20261113.OriginalOrderedBranchIsTransverseThroughItsCenter
