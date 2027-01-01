import KnotHolonomy.ContractRevision20261031.ActualNormalTimeContinuous
import KnotHolonomy.ContractRevision20261031.ActualLocalContinuousAxisIsotropy
import KnotHolonomy.ContractRevision20261031.ActualDeckNormalFixed

/-!
The local continuous representative of the actual time lift is tangential
at an actual axis point, by its original deck covariance. Consequently
contraction of the same continuous physical tensor lift in this time
direction is diagonal there. This is local and retains the actual field.
SOURCE ONLY until matching native and recursive-axiom verification.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261031.ActualNormalTimeAxis
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261020
open NativeOrbifoldDeckDifferential NativeNormalCoverAlmostEverywhere NativeCanonicalNormalTensor
open NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261029
open ActualNormalCovariantMaximalWeak ActualContinuousAxisIsotropy
open ActualNormalTimeContinuous ActualLocalContinuousAxisIsotropy ActualDeckNormalFixed

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (s : Completion.Surface disk) (circle0 : Circle) (side : Bool)
  (anchor : physicalEndOpen S.completion side)

theorem actualNormalTimeLift_localContinuous_axis_tangent
    (V : Set (Model 4)) (hV : IsOpen V)
    (hVU : V ⊆ uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (X : Model 4 → Model 4) (hX : ContinuousOn X V)
    (hAE : X =ᵐ[volume.restrict V]
      (fun z => actualNormalEndFrameExtension S hS s circle0 side anchor z 0))
    (z : Model 4) (hz : z ∈ V) (haxis : normalProjection z = 0)
    (h0 : 0 < omega) (hhalf : omega < 1/2) : normalProjection (X z) = 0 := by
  let Y := fun z => actualNormalEndFrameExtension S hS s circle0 side anchor z 0
  let W : Set (Model 4) := V ∩ (deckCoordinates nu 1) ⁻¹' V
  have hW : IsOpen W := hV.inter (hV.preimage (actualDeckCoordinates_contDiff nu 1).continuous)
  have hWU : W ⊆ uniformizingSource S.completion nu (S.atlas.charts s).chart :=
    fun x hx => hVU hx.1
  have himp : ∀ᵐ x : Model 4, x ∈ V → X x = Y x := ae_imp_of_ae_restrict hAE
  have himpDeck : ∀ᵐ x : Model 4,
      deckCoordinates nu 1 x ∈ V → X (deckCoordinates nu 1 x) = Y (deckCoordinates nu 1 x) :=
    (actualDeckGenerator_quasiMeasurePreserving nu).ae himp
  have heq : (fun x => X (deckCoordinates nu 1 x)) =ᵐ[volume.restrict W]
      (fun x => actualDeckLinear nu 1 (X x)) := by
    filter_upwards [ae_restrict_of_ae himp, ae_restrict_of_ae himpDeck,
      ae_restrict_of_ae_restrict_of_subset hWU
        (actualOffAxisSource_ae S.completion nu (S.atlas.charts s).chart),
      ae_restrict_mem hW.measurableSet] with x hx hdx hoff hxW
    rw [hdx hxW.2, hx hxW.1]
    exact actualNormalTimeLift_deck S hS s circle0 side anchor 1 ⟨x,hoff⟩
  have hleft : ContinuousOn (fun x => X (deckCoordinates nu 1 x)) W :=
    hX.comp (actualDeckCoordinates_contDiff nu 1).continuous.continuousOn (fun x hx => hx.2)
  have hright : ContinuousOn (fun x => actualDeckLinear nu 1 (X x)) W :=
    (actualDeckLinear nu 1).continuous.comp_continuousOn (hX.mono inter_subset_left)
  have hzW : z ∈ W := by
    refine ⟨hz,?_⟩
    change deckCoordinates nu 1 z ∈ V
    rw [original_deckCoordinates_axis nu 1 z haxis]
    exact hz
  have hp := (Measure.eqOn_open_of_ae_eq heq hW hleft hright) hzW
  change X (deckCoordinates nu 1 z) = actualDeckLinear nu 1 (X z) at hp
  rw [original_deckCoordinates_axis nu 1 z haxis] at hp
  exact originalDeck_fixed_normal_zero S.bundle (S.atlas.charts s) h0 hhalf (X z) hp.symm

/-- The same original tensor contracted with the actual continuous time
lift is in the actual isotropy-fixed diagonal line at the axis. -/
theorem actualTimeContraction_localContinuous_axis_diagonal
    (T : CovariantTensor S.bundle 1)
    (V : Set (Model 4)) (hV : IsOpen V)
    (hVU : V ⊆ uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (hF : ContinuousOn F V)
    (hFAE : F =ᵐ[volume.restrict V] nativeNormalTensorPullback S s T)
    (X : Model 4 → Model 4) (hX : ContinuousOn X V)
    (hXAE : X =ᵐ[volume.restrict V]
      (fun z => actualNormalEndFrameExtension S hS s circle0 side anchor z 0))
    (z : Model 4) (hz : z ∈ V) (haxis : normalProjection z = 0)
    (h0 : 0 < omega) (hhalf : omega < 1/2) :
    ∃ a : ℝ, modelMatrix (F z (fun _ => X z)) =
      a • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  have ht := actualNormalTimeLift_localContinuous_axis_tangent S hS s circle0 side anchor
    V hV hVU X hX hXAE z hz haxis h0 hhalf
  exact actualCanonicalTensor_localContinuous_axis_diagonal S s T V hV hVU F hF hFAE
    z hz haxis (fun _ => X z) (fun _ => ht) h0 hhalf

#print axioms actualNormalTimeLift_localContinuous_axis_tangent
#print axioms actualTimeContraction_localContinuous_axis_diagonal
end KnotHolonomy.ContractRevision20261031.ActualNormalTimeAxis
end
