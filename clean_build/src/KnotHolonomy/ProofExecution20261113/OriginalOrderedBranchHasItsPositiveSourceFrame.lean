import KnotHolonomy.ProofExecution20261113.OriginalOrderedBranchIsTransverseThroughItsCenter
import KnotHolonomy.FullContracts20261013.Completion
import Mathlib.Tactic.FinCases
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

namespace KnotHolonomy.ProofExecution20261113.OriginalOrderedBranchHasItsPositiveSourceFrame

private theorem positive_source {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    (p : ℂ → S) (inc : S → E2) (hp : ContMDiffAt 𝓘(ℝ,ℂ) (𝓡∂ 2) ∞ p 0)
    (hi : ContMDiff (𝓡∂ 2) 𝓘(ℝ,E2) ∞ inc)
    (hdet : Matrix.det (fun i j : Fin 2 =>
      (![fderiv ℝ (inc ∘ p) 0 1, fderiv ℝ (inc ∘ p) 0 Complex.I] j) i) = 1) :
    let T := mfderiv 𝓘(ℝ,ℂ) (𝓡∂ 2) p 0
    let t : Fin 2 → TangentSpace (𝓡∂ 2) (p 0) := ![T (1 : ℂ), T Complex.I]
    0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => mvfderiv (𝓡∂ 2) inc (p 0) (t i)) := by
  intro T t
  have he (z : ℂ) : mvfderiv (𝓡∂ 2) inc (p 0) (T z) = fderiv ℝ (inc ∘ p) 0 z := by
    have H := mvfderiv_comp_apply 0 ((hi _).mdifferentiableAt (by simp))
      (hp.mdifferentiableAt (by simp)) z
    rw [mvfderiv_eq_fderiv] at H
    exact H.symm
  have ht : (fun i => mvfderiv (𝓡∂ 2) inc (p 0) (t i)) =
      ![fderiv ℝ (inc ∘ p) 0 1, fderiv ℝ (inc ∘ p) 0 Complex.I] := by
    funext i
    fin_cases i
    · exact he 1
    · exact he Complex.I
  rw [ht, Module.Basis.det_apply]
  exact lt_of_lt_of_eq zero_lt_one hdet.symm

private theorem pushed_source {S W : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    (p : ℂ → S) (F : S → W) (g : ℂ × ℂ → W)
    (hp : ContMDiffAt 𝓘(ℝ,ℂ) (𝓡∂ 2) ∞ p 0)
    (hF : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ F)
    (hg : ContMDiffAt 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) ∞ g (0,0))
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), g (z,0) = F (p z)) :
    ∀ z : ℂ, mfderiv (𝓡∂ 2) (𝓡∂ 4) F (p 0) (mfderiv 𝓘(ℝ,ℂ) (𝓡∂ 2) p 0 z) =
      mfderiv 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) g (0,0) (z,0) := by
  let L := ContinuousLinearMap.inl ℝ ℂ ℂ
  have hL := ((show ContDiff ℝ ∞ L from L.contDiff).contMDiff 0).mdifferentiableAt (by simp)
  have hv : g ∘ L =ᶠ[𝓝 (0 : ℂ)] F ∘ p := he
  have hh : mfderiv 𝓘(ℝ,ℂ) (𝓡∂ 4) (g ∘ L) 0 =
      mfderiv 𝓘(ℝ,ℂ) (𝓡∂ 4) (F ∘ p) 0 := hv.mfderiv_eq
  have hgg : MDifferentiableAt 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) g (L 0) := hg.mdifferentiableAt (by simp)
  rw [mfderiv_comp 0 hgg hL,
    mfderiv_comp 0 ((hF _).mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,L.fderiv] at hh
  exact fun z => DFunLike.congr_fun hh.symm z

theorem the_ordered_branch_has_its_positive_source_frame :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let c := sourceSheetComplexChart d y b
    let p := c.symm
    let g := orderedBranchInverse d y b
    let E := mfderiv 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) g (0,0)
    let D := mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) (p 0)
    let T := mfderiv 𝓘(ℝ,ℂ) (𝓡∂ 2) p 0
    let t : Fin 2 → TangentSpace (𝓡∂ 2) (p 0) := ![T (1 : ℂ), T Complex.I]
    let s := disjointDoublePointSites d y
    let A := fun q : ℂ × ℂ => (sheetFiberCorrection s b q.2, sheetFiberCorrection s b q.1)
    let v : Fin 4 → ℂ × ℂ := ![(1,0),(Complex.I,0),(0,1),(0,Complex.I)]
    Completion.PositiveSourceFrame d (p 0) t ∧
    (∀ z : ℂ, D (T z) = E (z,0)) ∧
    D (t 0) = E (1,0) ∧ D (t 1) = E (Complex.I,0) ∧
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (fun i => complexFour (A (v i))) = 1 ∧
    g (0,0) = globalProperTransform d (p 0) ∧
    ContMDiffAt 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) ∞ g (0,0) := by
  intro K d y b c p g E D T t s A v
  obtain ⟨h0,hs,hg,_⟩ := the_ordered_branch_is_transverse_through_its_center d y b
  have hp := hs.contMDiffAt (c.open_target.mem_nhds h0)
  have he := pushed_source p (globalProperTransform d) g hp (globalProperTransform_smooth d)
    (hg 0 h0).2.1 (Filter.eventually_of_mem (c.open_target.mem_nhds h0) fun z hz => (hg z hz).1)
  have hval : (fun v : ℂ => (p v : E2)) =ᶠ[𝓝 0] siteSheetParameter s b := by
    filter_upwards [c.open_target.mem_nhds h0] with v hv
    change v ∈ Metric.ball (0 : ℂ) s.radius at hv
    exact sourceSheetComplexInverse_val d y b
      (by simpa only [Metric.mem_ball, dist_zero_right] using hv)
  have hder : fderiv ℝ (fun v : ℂ => (p v : E2)) 0 =
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [hval.fderiv_eq]
    exact (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.hasFDerivAt.const_add
      (siteSheetCenter s b)).fderiv
  have hdet : Matrix.det (fun i j : Fin 2 =>
      (![fderiv ℝ (fun v : ℂ => (p v : E2)) 0 1,
         fderiv ℝ (fun v : ℂ => (p v : E2)) 0 Complex.I] j) i) = 1 := by
    rw [hder]
    norm_num [Matrix.det_fin_two, Complex.orthonormalBasisOneI_repr_apply]
  refine ⟨positive_source p Subtype.val hp (puncturedSource_inclusion_smooth d)
    hdet, he, he 1, he Complex.I, ?_,
    (hg 0 h0).1, (hg 0 h0).2.1⟩
  rw [Module.Basis.det_apply]
  exact (the_original_ordered_branch_blowdown_reads_its_physical_normal_differential d y b).1

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let c := sourceSheetComplexChart d y b
    let p := c.symm
    let g := orderedBranchInverse d y b
    let E := mfderiv 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) g (0,0)
    let D := mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) (p 0)
    let T := mfderiv 𝓘(ℝ,ℂ) (𝓡∂ 2) p 0
    let t : Fin 2 → TangentSpace (𝓡∂ 2) (p 0) := ![T (1 : ℂ), T Complex.I]
    let s := disjointDoublePointSites d y
    let A := fun q : ℂ × ℂ => (sheetFiberCorrection s b q.2, sheetFiberCorrection s b q.1)
    let v : Fin 4 → ℂ × ℂ := ![(1,0),(Complex.I,0),(0,1),(0,Complex.I)]
    Completion.PositiveSourceFrame d (p 0) t ∧
    (∀ z : ℂ, D (T z) = E (z,0)) ∧
    D (t 0) = E (1,0) ∧ D (t 1) = E (Complex.I,0) ∧
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (fun i => complexFour (A (v i))) = 1 ∧
    g (0,0) = globalProperTransform d (p 0) ∧
    ContMDiffAt 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) ∞ g (0,0) := the_ordered_branch_has_its_positive_source_frame

end KnotHolonomy.ProofExecution20261113.OriginalOrderedBranchHasItsPositiveSourceFrame
