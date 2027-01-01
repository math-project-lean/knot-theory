import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualOrthogonalForm
import KnotHolonomy.ContractRevision20261125.P003.BoundaryNormalPhaseCircle

/-! A literal signed lift formula in the original three-dimensional native
source, retaining the original longitude and normal coordinates. Its deck law
is global, while smoothness and the physical cover square are local statements
on the actual chart domain. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Bundle Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeSignedLift
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open BoundaryNativeEndChart BoundaryNativeEndFullChart BoundaryNativeEndMetricPullback
open BoundaryActualNormalIsometry BoundaryActualOrthogonalForm
open BoundaryNormalOrthogonal BoundaryNormalOrthogonalFamily BoundaryNormalPhaseCircle
open BoundarySignedNormalLift BoundaryLocalRootLift BoundaryNormalReflection

variable {K : Representative} {d : ImmersedDisk K}

def nativeBase (t : Completion.PositiveTime) (x : Source) : normalBase := (x.1,t)

theorem nativeBase_smooth (t : Completion.PositiveTime) :
    ContMDiff sourceModel normalBaseModel ∞ (nativeBase t) :=
  contMDiff_fst.prodMk contMDiff_const

def nativeSignedLift (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) (n : ℕ) (t : Completion.PositiveTime) (c : Circle)
    (O : normalBase → E2 ≃ₗᵢ[ℝ] E2) (reverse : Bool) (x : Source) : Model 4 :=
  assemble (fullEndChartDiffeomorph G C side (axisBasePoint (nativeBase t x)))
    (signedNormalMap reverse
      (localRoot n (phase (O (c,t))) (phase (O (nativeBase t x)))) x.2)

theorem signedNormalMap_smooth (reverse : Bool) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ,E2)) 𝓘(ℝ,E2) ∞
      (fun p : Circle × E2 => signedNormalMap reverse p.1 p.2) := by
  cases reverse with
  | false => exact normalRotation_contMDiff
  | true =>
    change ContMDiff ((𝓡 1).prod 𝓘(ℝ,E2)) 𝓘(ℝ,E2) ∞
      ((fun p : Circle × E2 => normalRotation p.1 p.2) ∘
        (fun p : Circle × E2 => (p.1,normalConjugation p.2)))
    exact normalRotation_contMDiff.comp
      (contMDiff_fst.prodMk (normalConjugation_contDiff.contMDiff.comp contMDiff_snd))

theorem nativeSignedLift_smoothAt (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (n : ℕ)
    (t : Completion.PositiveTime) (c : Circle) (O : normalBase → E2 ≃ₗᵢ[ℝ] E2)
    (reverse : Bool) (x : Source)
    (hx : axisBasePoint (nativeBase t x) ∈ (fullEndChartDiffeomorph G C side).source)
    (hO : ContMDiffAt normalBaseModel 𝓘(ℝ,E2 →L[ℝ] E2) ∞ (linearField O) (nativeBase t x))
    (hr : ContMDiffAt (𝓡 1) (𝓡 1) ∞ (localRoot n (phase (O (c,t))))
      (phase (O (nativeBase t x)))) :
    ContMDiffAt sourceModel 𝓘(ℝ,Model 4) ∞ (nativeSignedLift G C side n t c O reverse) x := by
  have hB := (nativeBase_smooth t).contMDiffAt (x := x)
  have hA := axisBasePoint_smooth.contMDiffAt.comp x hB
  have hF := (fullEndChartDiffeomorph G C side).contMDiffOn.contMDiffAt
    ((fullEndChartDiffeomorph G C side).open_source.mem_nhds hx)
  have hb := hF.comp (f := axisBasePoint ∘ nativeBase t)
    (g := fun p => fullEndChartDiffeomorph G C side p) x hA
  have hp := (phase_circle_contMDiffAt normalBaseModel O (nativeBase t x) hO).comp x hB
  have hroot := hr.comp x hp
  have hz : ContMDiffAt sourceModel 𝓘(ℝ,E2) ∞ (fun p : Source => p.2) x := contMDiffAt_snd
  have hn := (signedNormalMap_smooth reverse).contMDiffAt.comp x (hroot.prodMk hz)
  exact (ASDGeometry.tangentialProjection.contDiff.contMDiff.contMDiffAt.comp x hb).add
    (ASDGeometry.normalInclusion.contDiff.contMDiff.contMDiffAt.comp x hn)

theorem nativeSignedLift_square (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) {n : ℕ} (hn : n ≠ 0)
    (t : Completion.PositiveTime) (c : Circle) (O : normalBase → E2 ≃ₗᵢ[ℝ] E2)
    (reverse : Bool) (x : Source)
    (hform : fullEndChartDiffeomorph G C side (tubeSourceCover n x,t) =
      assemble (fullEndChartDiffeomorph G C side (axisBasePoint (nativeBase t x)))
        (O (nativeBase t x) (coverMap n x.2)))
    (hO : ∀ z, O (nativeBase t x) z =
      signedNormalMap reverse (phase (O (nativeBase t x))) z) :
    ASDGeometry.normalUniformizingCoordinates n (nativeSignedLift G C side n t c O reverse x) =
      endChartCoordinates G C side t (tubeSourceCover n x) := by
  rw [nativeSignedLift,signedLocalRoot_four_square hn]
  rw [hO] at hform
  exact hform.symm

theorem nativeSignedLift_mem_cover (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) {n : ℕ}
    (t : Completion.PositiveTime) (c : Circle) (O : normalBase → E2 ≃ₗᵢ[ℝ] E2)
    (reverse : Bool) {x : Source}
    (hx : tubeSourceCover n x ∈ endChartDomain G C side t)
    (hsquare : ASDGeometry.normalUniformizingCoordinates n
      (nativeSignedLift G C side n t c O reverse x) =
        endChartCoordinates G C side t (tubeSourceCover n x)) :
    nativeSignedLift G C side n t c O reverse x ∈ ASDGeometry.uniformizingSource G n C := by
  change ASDGeometry.normalUniformizingCoordinates n
    (nativeSignedLift G C side n t c O reverse x) ∈ C.chart.source
  rw [hsquare]
  exact endChartCoordinates_mem_source G C side t hx

theorem nativeSignedLift_physical (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) {n : ℕ}
    (t : Completion.PositiveTime) (c : Circle) (O : normalBase → E2 ≃ₗᵢ[ℝ] E2)
    (reverse : Bool) {x : Source}
    (hx : tubeSourceCover n x ∈ endChartDomain G C side t)
    (hsquare : ASDGeometry.normalUniformizingCoordinates n
      (nativeSignedLift G C side n t c O reverse x) =
        endChartCoordinates G C side t (tubeSourceCover n x)) :
    ASDGeometry.uniformizingMap G n C (nativeSignedLift G C side n t c O reverse x) =
      endTubePoint (d := d) side t (tubeSourceCover n x) := by
  change C.chart (ASDGeometry.normalUniformizingCoordinates n
    (nativeSignedLift G C side n t c O reverse x)) = _
  rw [hsquare]
  exact endChartCoordinates_right_inverse G C side t hx

theorem deckCircle_neg (n : ℕ) (k : ℤ) :
    ASDAdjoint.deckCircle n (-k) = (ASDAdjoint.deckCircle n k)⁻¹ := by
  unfold ASDAdjoint.deckCircle
  rw [← Circle.exp_neg]
  congr 1
  simp only [Int.cast_neg,mul_neg,neg_div]

/-- The signed deck equation follows from the literal global lift formula.
No domain-invariance premise is needed for this equality. -/
theorem nativeSignedLift_deck (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (n : ℕ)
    (t : Completion.PositiveTime) (c : Circle) (O : normalBase → E2 ≃ₗᵢ[ℝ] E2)
    (reverse : Bool) (k : ℤ) (x : Source) :
    nativeSignedLift G C side n t c O reverse
      (BoundaryFullCore.rotateSource (ASDAdjoint.deckCircle n k) x) =
    ASDAdjoint.deckCoordinates n (if reverse then -k else k)
      (nativeSignedLift G C side n t c O reverse x) := by
  simp only [nativeSignedLift,BoundaryFullCore.rotateSource,nativeBase,
    ASDAdjoint.deckCoordinates,normalProjection_assemble,tangentialProjection_assemble]
  rw [signedNormalMap_deck]
  cases reverse <;> simp only [Bool.false_eq_true,ite_false,ite_true,deckCircle_neg]
  all_goals rfl

#print axioms nativeSignedLift_smoothAt
#print axioms nativeSignedLift_square
#print axioms nativeSignedLift_deck

end KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeSignedLift
