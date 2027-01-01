import KnotHolonomy.ContractRevision20261029.ActualAxisDiagonalReduction
import KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
Only the generator of the original deck action is needed. Its unchanged
normal rotation is injective, so its actual linear map transports null
sets. A local continuous representative of the SAME canonical physical
tensor lift therefore satisfies the deck law on V ∩ deck⁻¹(V). At an axis
point this gives the original isotropy-fixed value, hence the previously
proved diagonal conclusion. No value of the original zero-on-axis lift is
changed, and no global continuous representative is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261031.ActualLocalContinuousAxisIsotropy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open Completion ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeNormalCoverSections NativeOrbifoldDeckDifferential
open NativeOrbifoldTensorDeck NativeNormalCoverAlmostEverywhere
open NativeNormalCoverScalarEnergy NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261029
open ActualContinuousAxisIsotropy ActualAxisDiagonalReduction

/-- Nondegeneracy is obtained from the original rotation's inverse, not
from an independently substituted matrix or determinant calculation. -/
theorem actualDeckGenerator_injective (nu : ℕ) :
    Function.Injective (actualDeckLinear nu 1) := by
  intro x y hxy
  have ht := congrArg tangentialProjection hxy
  have hn := congrArg normalProjection hxy
  simp only [actualDeckLinear, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, map_add, actualTangentialProjection_idempotent,
    actualTangentialProjection_normalInclusion, add_zero] at ht
  simp only [actualDeckLinear, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, map_add, actualNormalProjection_tangentialProjection,
    actualNormalProjection_normalInclusion, zero_add] at hn
  have hn' : normalProjection x = normalProjection y :=
    (normalRotation (deckCircle nu 1)).injective hn
  calc
    x = tangentialProjection x + normalInclusion (normalProjection x) :=
      (actualNormalCoordinate_decomposition x).symm
    _ = tangentialProjection y + normalInclusion (normalProjection y) := by rw [ht, hn']
    _ = y := actualNormalCoordinate_decomposition y

/-- Only absolute continuity is needed for the local representative.
No numerical determinant or volume-preservation assertion is used. -/
theorem actualDeckGenerator_quasiMeasurePreserving (nu : ℕ) :
    Measure.QuasiMeasurePreserving (deckCoordinates nu 1)
      (volume : Measure (Model 4)) volume := by
  have hker : LinearMap.ker (actualDeckLinear nu 1).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr (actualDeckGenerator_injective nu)
  have hdet : (actualDeckLinear nu 1).det ≠ 0 := by
    intro h
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) hker
  exact Measure.ContinuousLinearMap.quasiMeasurePreserving volume (actualDeckLinear nu 1) hdet

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- The literal original canonical lift already has the generator deck
law almost everywhere on the full uniformizing source. -/
theorem actualCanonicalTensor_generator_deck_ae {p : ℕ}
    (s : Completion.Surface d) (T : CovariantTensor S.bundle p)
    (v : Fin p → Model 4) :
    ∀ᵐ z ∂volume.restrict (uniformizingSource S.completion nu (S.atlas.charts s).chart),
      nativeNormalTensorPullback S s T (deckCoordinates nu 1 z)
          (fun j => actualDeckLinear nu 1 (v j)) =
        (S.atlas.charts s).isotropy 1 (nativeNormalTensorPullback S s T z v) := by
  filter_upwards [actualOffAxisSource_ae S.completion nu (S.atlas.charts s).chart] with z hz
  simpa only [actualDeckCoordinates_fderiv] using
    actualTensorLift_deck_offAxis S.bundle (S.atlas.charts s)
      (coverPoint nu (S.atlas.charts s).chart ⟨z,hz⟩) T
      (nativeNormalTensorPullback S s T)
      (nativeNormalTensorPullback_offAxis S s T) 1 ⟨z,hz⟩ v

/-- A continuous representative of the same actual AE lift is enough at
one axis point. The only comparison region is V ∩ deck⁻¹(V). -/
theorem actualCanonicalTensor_localContinuous_axis_fixed {p : ℕ}
    (s : Completion.Surface d) (T : CovariantTensor S.bundle p)
    (V : Set (Model 4)) (hV : IsOpen V)
    (hVU : V ⊆ uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hF : ContinuousOn F V)
    (hAE : F =ᵐ[volume.restrict V] nativeNormalTensorPullback S s T)
    (z : Model 4) (hz : z ∈ V) (haxis : normalProjection z = 0)
    (v : Fin p → Model 4) (hv : ∀ j, normalProjection (v j) = 0) :
    (S.atlas.charts s).isotropy 1 (F z v) = F z v := by
  let W : Set (Model 4) := V ∩ (deckCoordinates nu 1) ⁻¹' V
  let w : Fin p → Model 4 := fun j => actualDeckLinear nu 1 (v j)
  have hW : IsOpen W := hV.inter (hV.preimage (actualDeckCoordinates_contDiff nu 1).continuous)
  have hWU : W ⊆ uniformizingSource S.completion nu (S.atlas.charts s).chart :=
    fun x hx => hVU hx.1
  have himp : ∀ᵐ x : Model 4,
      x ∈ V → F x = nativeNormalTensorPullback S s T x := ae_imp_of_ae_restrict hAE
  have himpDeck : ∀ᵐ x : Model 4,
      deckCoordinates nu 1 x ∈ V →
        F (deckCoordinates nu 1 x) = nativeNormalTensorPullback S s T (deckCoordinates nu 1 x) :=
    (actualDeckGenerator_quasiMeasurePreserving nu).ae himp
  have hdeck := actualCanonicalTensor_generator_deck_ae S s T v
  have heq : (fun x => F (deckCoordinates nu 1 x) w) =ᵐ[volume.restrict W]
      (fun x => (S.atlas.charts s).isotropy 1 (F x v)) := by
    filter_upwards [ae_restrict_of_ae himp, ae_restrict_of_ae himpDeck,
      ae_restrict_of_ae_restrict_of_subset hWU hdeck,
      ae_restrict_mem hW.measurableSet] with x hx hdx hdeckx hxW
    rw [hdx hxW.2, hx hxW.1]
    exact hdeckx
  have hleft : ContinuousOn (fun x => F (deckCoordinates nu 1 x) w) W :=
    (actualCoverTensorEvaluation w).continuous.comp_continuousOn
      (hF.comp (actualDeckCoordinates_contDiff nu 1).continuous.continuousOn
        (fun x hx => hx.2))
  have hright : ContinuousOn (fun x => (S.atlas.charts s).isotropy 1 (F x v)) W :=
    ((S.atlas.charts s).isotropy 1).continuous.comp_continuousOn
      ((actualCoverTensorEvaluation v).continuous.comp_continuousOn (hF.mono inter_subset_left))
  have hzW : z ∈ W := by
    refine ⟨hz, ?_⟩
    change deckCoordinates nu 1 z ∈ V
    rw [original_deckCoordinates_axis nu 1 z haxis]
    exact hz
  have hpoint := (Measure.eqOn_open_of_ae_eq heq hW hleft hright) hzW
  have hw : w = v := by
    funext j
    change deckCoordinates nu 1 (v j) = v j
    exact original_deckCoordinates_axis nu 1 (v j) (hv j)
  change F (deckCoordinates nu 1 z) w = (S.atlas.charts s).isotropy 1 (F z v) at hpoint
  rw [original_deckCoordinates_axis nu 1 z haxis, hw] at hpoint
  exact hpoint.symm

/-- Consume the original noncentral isotropy theorem on the same actual
continuous lift. No meridian period or replacement frame is an input. -/
theorem actualCanonicalTensor_localContinuous_axis_diagonal {p : ℕ}
    (s : Completion.Surface d) (T : CovariantTensor S.bundle p)
    (V : Set (Model 4)) (hV : IsOpen V)
    (hVU : V ⊆ uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hF : ContinuousOn F V)
    (hAE : F =ᵐ[volume.restrict V] nativeNormalTensorPullback S s T)
    (z : Model 4) (hz : z ∈ V) (haxis : normalProjection z = 0)
    (v : Fin p → Model 4) (hv : ∀ j, normalProjection (v j) = 0)
    (h0 : 0 < omega) (hhalf : omega < 1/2) :
    ∃ a : ℝ, modelMatrix (F z v) = a • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  exact original_isotropy_fixed_diagonal S.bundle (S.atlas.charts s) h0 hhalf (F z v)
    (actualCanonicalTensor_localContinuous_axis_fixed S s T V hV hVU F hF hAE z hz haxis v hv)

#print axioms actualDeckGenerator_injective
#print axioms actualDeckGenerator_quasiMeasurePreserving
#print axioms actualCanonicalTensor_generator_deck_ae
#print axioms actualCanonicalTensor_localContinuous_axis_fixed
#print axioms actualCanonicalTensor_localContinuous_axis_diagonal

end KnotHolonomy.ContractRevision20261031.ActualLocalContinuousAxisIsotropy
end
