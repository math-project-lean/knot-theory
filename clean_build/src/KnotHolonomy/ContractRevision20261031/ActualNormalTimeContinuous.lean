import KnotHolonomy.ContractRevision20261031.ActualNormalFiniteContinuity

/-!
The original outward-time vector, pulled back by the actual inverse
covering differential, has its literal geometric deck covariance.
Assemble the already proved finite coordinate representatives into one
continuous vector representative. No frozen time direction is substituted.
SOURCE ONLY until matching native and recursive-axiom verification.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261031.ActualNormalTimeContinuous
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeOrbifoldDeckDifferential NativeNormalCoverTangentBasis
open NativeEndParameterGeometry NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualNormalCovariantMaximalWeak
open ActualNormalTransposeCovariantPairing ActualNormalTimeLiftGeometry
open ActualNormalFiniteContinuity

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface disk) (circle0 : Circle) (side : Bool)
  (anchor : physicalEndOpen S.completion side)

theorem actualNormalTimeLift_apply
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    coverTangent nu (S.atlas.charts s).chart z
      (actualNormalEndFrameExtension S hS s circle0 side anchor z.val 0) =
        actualParallelEndFrame S.completion nu circle0 side anchor 0
          (coverPoint nu (S.atlas.charts s).chart z) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rw [actualNormalEndFrameExtension,dif_pos z.property,actualNormalEndFrameVector,
    actualNormalVectorPreimage_apply]

/-- The same inverse differential transforms under the original deck
map; the right-hand physical time vector is unchanged at the common base. -/
theorem actualNormalTimeLift_deck
    (k : ℤ) (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    actualNormalEndFrameExtension S hS s circle0 side anchor
      (deckCoordinates nu k z.val) 0 =
        actualDeckLinear nu k (actualNormalEndFrameExtension S hS s circle0 side anchor z.val 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let dz := actualDeckOffAxis S.bundle (S.atlas.charts s) k z
  change actualNormalEndFrameExtension S hS s circle0 side anchor dz.val 0 = _
  apply (actualAtlasCoverTangent_bijective S hS s dz).1
  rw [actualNormalTimeLift_apply]
  have hd := actualCoverTangent_deck S.bundle (S.atlas.charts s) anchor.val k z
    (actualNormalEndFrameExtension S hS s circle0 side anchor z.val 0)
  rw [actualDeckCoordinates_fderiv] at hd
  rw [hd,actualNormalTimeLift_apply]
  exact congrArg (actualParallelEndFrame S.completion nu circle0 side anchor 0)
    (actualDeckOffAxis_base S.bundle (S.atlas.charts s) k z)

/-- The coordinate finite gains assemble in the original Euclidean
model, retaining the same AE class of the actual time vector. -/
theorem actualNormalTimeLift_continuous_representative
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) :
    ∃ X : Model 4 → Model 4, ContinuousOn X U ∧
      (fun z => actualNormalEndFrameExtension S hS s circle0 side anchor z 0)
        =ᵐ[volume.restrict U] X := by
  classical
  choose g hgc hge using actualNormalTimeLift_coordinate_continuous_representative
    S hS s circle0 side anchor U hU hUc hUtail
  let X : Model 4 → Model 4 := fun z => WithLp.toLp 2 (fun j => g j z)
  refine ⟨X,?_,?_⟩
  · exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp_continuousOn
      (continuousOn_pi.mpr hgc)
  · have hall := ae_all_iff.mpr hge
    filter_upwards [hall] with z hz
    apply PiLp.ext
    intro j
    exact hz j

#print axioms actualNormalTimeLift_apply
#print axioms actualNormalTimeLift_deck
#print axioms actualNormalTimeLift_continuous_representative
end KnotHolonomy.ContractRevision20261031.ActualNormalTimeContinuous
end
