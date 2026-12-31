import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalCompactFormDefinition
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalExceptionalEmbeddings

/-! # Actual global local-piece and exceptional pullback squares -/
noncomputable section
open Set Function Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalTwoFormLocalPullback (d : ImmersedDisk K) (y : ActualDoublePoint d) (α : GlobalBlowupTwoForm d)
    (x : globalLocalOpen d y) : (TangentSpace (𝓡∂ 4) x) [⋀^Fin 2]→L[ℝ] ℝ :=
  (α (globalLocalSiteInclusion d y x)).compContinuousLinearMap
    (mfderiv (𝓡∂ 4) (𝓡∂ 4) (globalLocalSiteInclusion d y) x)

theorem globalSiteCompactTwoForm_local_pullback (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) :
    globalTwoFormLocalPullback d y (globalSiteCompactTwoForm d y) x =
      (localBlowupCompactTwoForm (globalFormCutoffParameter d y) x.val).compContinuousLinearMap
        (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (fun z : globalLocalOpen d y => z.val) x) := by
  have he : globalFormSiteInverse d y ∘ globalLocalSiteInclusion d y =
      (fun z : globalLocalOpen d y => z.val) := funext (globalFormSiteInverse_inclusion d y)
  have hc := mfderiv_comp x
    ((globalFormSiteInverse_smoothAt d y _ (globalLocalSiteInclusion_mem_image d y x)).mdifferentiableAt (by simp))
    ((globalLocalSiteInclusion_smooth d y x).mdifferentiableAt (by simp))
  rw [he] at hc
  apply ContinuousAlternatingMap.ext
  intro v
  rw [globalTwoFormLocalPullback, globalSiteCompactTwoForm_on_image d y _ (globalLocalSiteInclusion_mem_image d y x)]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change localBlowupCompactTwoForm (globalFormCutoffParameter d y)
    (globalFormSiteInverse d y (globalLocalSiteInclusion d y x))
      (fun i => (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (globalFormSiteInverse d y) (globalLocalSiteInclusion d y x))
        ((mfderiv (𝓡∂ 4) (𝓡∂ 4) (globalLocalSiteInclusion d y) x) (v i))) = _
  rw [globalFormSiteInverse_inclusion d y x]
  congr 1
  funext i
  exact (congrArg (fun L => L (v i)) hc).symm

def globalTwoFormExceptionalPullback (d : ImmersedDisk K) (y : ActualDoublePoint d) (α : GlobalBlowupTwoForm d)
    (s : BlowupSphere) : (TangentSpace 𝓘(ℝ, ℂ) s) [⋀^Fin 2]→L[ℝ] ℝ :=
  (α (globalExceptionalMap d y s)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) (globalExceptionalMap d y) s)

theorem globalSiteCompactTwoForm_exceptional_pullback (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (s : BlowupSphere) :
    globalTwoFormExceptionalPullback d y (globalSiteCompactTwoForm d y) s = -exceptionalSphereAreaForm s := by
  have hmem : globalExceptionalMap d y s ∈ globalLocalSiteImage d y :=
    globalLocalSiteInclusion_mem_image d y (globalExceptionalLocal d y s)
  have he : globalFormSiteInverse d y ∘ globalExceptionalMap d y = exceptionalPoint := by
    funext t
    exact globalFormSiteInverse_inclusion d y (globalExceptionalLocal d y t)
  have hc := mfderiv_comp s
    ((globalFormSiteInverse_smoothAt d y _ hmem).mdifferentiableAt (by simp))
    ((globalExceptionalMap_isSmoothEmbedding d y).contMDiff s |>.mdifferentiableAt (by simp))
  rw [he] at hc
  have hp := localBlowupCompactTwoForm_exceptional_pullback (globalFormCutoffParameter d y)
    (globalFormCutoffParameter_pos d y) s
  apply ContinuousAlternatingMap.ext
  intro v
  rw [globalTwoFormExceptionalPullback, globalSiteCompactTwoForm_on_image d y _ hmem]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hx : globalFormSiteInverse d y (globalExceptionalMap d y s) = exceptionalPoint s := congrFun he s
  rw [hx]
  calc
    _ = localBlowupFormExceptionalPullback (localBlowupCompactTwoForm (globalFormCutoffParameter d y)) s v := by
      change localBlowupCompactTwoForm (globalFormCutoffParameter d y) (exceptionalPoint s)
        (fun i => (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (globalFormSiteInverse d y) (globalExceptionalMap d y s))
          ((mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) (globalExceptionalMap d y) s) (v i))) =
        localBlowupCompactTwoForm (globalFormCutoffParameter d y) (exceptionalPoint s)
          (fun i => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) exceptionalPoint s) (v i))
      congr 1
      funext i
      exact (congrArg (fun L => L (v i)) hc).symm
    _ = (-exceptionalSphereAreaForm s) v := congrArg (fun A => A v) hp

theorem globalSiteCompactTwoForm_other_exceptional_pullback (d : ImmersedDisk K) (i j : ActualDoublePoint d)
    (hij : i ≠ j) (s : BlowupSphere) :
    globalTwoFormExceptionalPullback d j (globalSiteCompactTwoForm d i) s = 0 := by
  unfold globalTwoFormExceptionalPullback
  change (globalSiteCompactTwoForm d i (globalLocalSiteInclusion d j (globalExceptionalLocal d j s))).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) (globalExceptionalMap d j) s) = 0
  rw [globalSiteCompactTwoForm_other_site_zero d i j hij (globalExceptionalLocal d j s)]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

/-- The integral is over the actual exceptional sphere, using the genuine global pullback. -/
theorem globalSiteCompactTwoForm_exceptional_integral (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    exceptionalSphereIntrinsicIntegral (globalTwoFormExceptionalPullback d y (globalSiteCompactTwoForm d y)) = -1 := by
  have he : globalTwoFormExceptionalPullback d y (globalSiteCompactTwoForm d y) =
      fun s => (-1 : ℝ) • exceptionalSphereAreaForm s := by
    funext s
    rw [globalSiteCompactTwoForm_exceptional_pullback]
    apply ContinuousAlternatingMap.ext
    intro v
    change -(exceptionalSphereAreaForm s v) = (-1 : ℝ) * exceptionalSphereAreaForm s v
    ring
  rw [he]
  exact exceptionalSphereIntrinsicIntegral_neg_area

theorem globalSiteCompactTwoForm_pairwise_zero (d : ImmersedDisk K) (i j : ActualDoublePoint d)
    (hij : i ≠ j) (q : GlobalBlowup d) :
    globalSiteCompactTwoForm d i q = 0 ∨ globalSiteCompactTwoForm d j q = 0 := by
  classical
  by_cases hi : q ∈ globalLocalSiteImage d i
  · right
    apply globalSiteCompactTwoForm_off_image
    intro hj
    exact Set.disjoint_left.mp (globalLocalSiteImages_disjoint d i j hij) hi hj
  · exact Or.inl (globalSiteCompactTwoForm_off_image d i q hi)

end KnotHolonomy.Dots.Development.ImmersedCobordism
