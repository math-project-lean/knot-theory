import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17DeckLinear
import KnotHolonomy.ContractRevision20261109.SourceNativePositiveMeridianLift
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109
open SourceNativePositiveMeridianLift SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

/-- The retained radius-preserving native rotation is the literal original
uniformizer rotation, not merely a conjugate circle action. -/
theorem nativeNormalRotation_original (c : Circle) (v : E2) :
    nativeNormalRotation (c : ℂ) v = normalRotation c v := by
  rfl

theorem original_positive_deckRoot (nu : ℕ) :
    (deckCircle nu 1 : ℂ) = SourceFiniteFourier.deckRoot nu := by
  unfold deckCircle SourceFiniteFourier.deckRoot
  simp only [Int.cast_one,mul_one]
  change Complex.exp (((2*Real.pi/(nu:ℝ)):ℝ)*Complex.I)=_
  congr 1
  push_cast
  ring

theorem original_native_decomposition (z : Model 4) :
    tangentialProjection z + normalInclusion (normalProjection z)=z := by
  ext i
  fin_cases i <;> simp [tangentialProjection,normalInclusion,normalProjection,
    EuclideanSpace.inner_single_left,EuclideanSpace.basisFun_apply]

/-- Literal four-dimensional lift, preserving both tangential coordinates and
normal radius. Its positive endpoint is deck +1, never deck -1. -/
def actualPositiveNativeLift (nu : ℕ) (z : Model 4) (t : ℝ) : Model 4 :=
  tangentialProjection z + normalInclusion
    (nativePositiveLiftValue nu (normalProjection z) t)

theorem actualPositiveNativeLift_initial (nu : ℕ) (z : Model 4) :
    actualPositiveNativeLift nu z 0=z := by
  rw [actualPositiveNativeLift,nativePositiveLiftValue_zero,original_native_decomposition]

theorem actualPositiveNativeLift_terminal (nu : ℕ) (z : Model 4) :
    actualPositiveNativeLift nu z 1=deckCoordinates nu 1 z := by
  rw [actualPositiveNativeLift,nativePositiveLiftValue_one,← original_positive_deckRoot,
    nativeNormalRotation_original]
  rfl

theorem actualPositiveNativeLift_continuous (nu : ℕ) (z : Model 4) :
    Continuous (actualPositiveNativeLift nu z) :=
  continuous_const.add (normalInclusion.continuous.comp
    (nativePositiveLiftValue_continuous nu (normalProjection z)))

def actualPositiveNativeMeridianLift (nu : ℕ) (z : Model 4) :
    Path z (deckCoordinates nu 1 z) where
  toFun t := actualPositiveNativeLift nu z t.val
  continuous_toFun := (actualPositiveNativeLift_continuous nu z).comp continuous_subtype_val
  source' := actualPositiveNativeLift_initial nu z
  target' := actualPositiveNativeLift_terminal nu z

/-- The original q_n, not the polynomial z^n with altered radius, sends this
lift to the literal positively oriented normal meridian. -/
theorem actualPositiveNativeLift_normal_projection (nu : ℕ) (hnu : 0<nu)
    (z : Model 4) (t : unitInterval) :
    coverMap nu (normalProjection (actualPositiveNativeLift nu z t.val)) =
      nativePositiveNormalLoop (coverMap nu (normalProjection z)) t := by
  have he : normalProjection (actualPositiveNativeLift nu z t.val)=
      nativePositiveLiftValue nu (normalProjection z) t.val := by
    ext i
    fin_cases i <;> simp [actualPositiveNativeLift,tangentialProjection,
      normalInclusion,normalProjection,EuclideanSpace.inner_single_left,
      EuclideanSpace.basisFun_apply]
  rw [he]
  exact nativePositiveMeridianLift_projection nu hnu (normalProjection z) t

/-- No branch-axis crossing is hidden in the lifted positive meridian. -/
theorem actualPositiveNativeLift_normal_nonzero (nu : ℕ) (z : Model 4)
    (hz : normalProjection z≠0) (t : unitInterval) :
    normalProjection (actualPositiveNativeLift nu z t.val)≠0 := by
  have he : normalProjection (actualPositiveNativeLift nu z t.val)=
      nativePositiveLiftValue nu (normalProjection z) t.val := by
    ext i
    fin_cases i <;> simp [actualPositiveNativeLift,tangentialProjection,
      normalInclusion,normalProjection,EuclideanSpace.inner_single_left,
      EuclideanSpace.basisFun_apply]
  rw [he]
  exact nativePositiveMeridianLift_nonzero nu (normalProjection z) hz t

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.actualPositiveNativeMeridianLift
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.actualPositiveNativeLift_normal_projection
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.actualPositiveNativeLift_normal_nonzero
