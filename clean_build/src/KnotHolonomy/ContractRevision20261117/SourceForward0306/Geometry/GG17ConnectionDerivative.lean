import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConnectionDeck
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17DeckLinear
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConnectionDeck
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverLift
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverNative
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverFirstOrder
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (p : Completion.Surface d)

theorem actual_localLift_deck_derivative (k : ℤ) (T : Section S.bundle)
    (hT : SmoothSection S.bundle S.adjoint T)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) (v : Model 4) :
    fderiv ℝ (localLift S.bundle (S.atlas.charts p) T) (deckCoordinates nu k z.val)
      (deckCoordinateCLM nu k v) =
    (S.atlas.charts p).isotropy k
      (fderiv ℝ (localLift S.bundle (S.atlas.charts p) T) z.val v) := by
  let f := localLift S.bundle (S.atlas.charts p) T
  let I := ((S.atlas.charts p).isotropy k).toContinuousLinearEquiv.toContinuousLinearMap
  have he : f ∘ deckCoordinates nu k =ᶠ[𝓝 z.val] I ∘ f := by
    filter_upwards [(S.atlas.charts p).offAxis_open.mem_nhds z.property] with y hy
    exact actual_localLift_deck S p k T ⟨y,hy⟩
  have hf := (actual_localLift_smoothAt S p T hT z).differentiableAt (by simp)
  have hw := (actual_localLift_smoothAt S p T hT (actualDeckPoint S p k z)).differentiableAt (by simp)
  have hd1 := hw.hasFDerivAt.comp z.val (deckCoordinate_hasFDerivAt nu k z.val)
  have hd2 := I.hasFDerivAt.comp z.val hf.hasFDerivAt
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [hd1.fderiv,hd2.fderiv] at hh
  exact congrArg (fun L => L v) hh

theorem actual_coverCoordinates_deck (k : ℤ) (q : Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) :
    coverCoordinates S p q (deckCoordinates nu k z.val) = coverCoordinates S p q z.val := by
  unfold coverCoordinates
  have h1 := coverBaseExtension_apply S p q (actualDeckPoint S p k z)
  rw [actualDeckPoint_base] at h1
  simp only [actualDeckPoint] at h1
  rw [h1,coverBaseExtension_apply S p q z]

theorem actual_coverCoordinates_deck_derivative (k : ℤ) (q : Complement S.completion)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hz : by letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
             exact coverPoint nu (S.atlas.charts p).chart z ∈ (extChartAt (𝓡 4) q).source)
    (v : Model 4) :
    fderiv ℝ (coverCoordinates S p q) (deckCoordinates nu k z.val) (deckCoordinateCLM nu k v) =
      fderiv ℝ (coverCoordinates S p q) z.val v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hw : coverPoint nu (S.atlas.charts p).chart (actualDeckPoint S p k z) ∈
      (extChartAt (𝓡 4) q).source := by rw [actualDeckPoint_base]; exact hz
  have he : coverCoordinates S p q ∘ deckCoordinates nu k =ᶠ[𝓝 z.val] coverCoordinates S p q := by
    filter_upwards [(S.atlas.charts p).offAxis_open.mem_nhds z.property] with y hy
    exact actual_coverCoordinates_deck S p k q ⟨y,hy⟩
  have hd := ((coverCoordinates_smoothAt S p q (actualDeckPoint S p k z) hw).differentiableAt
    (by simp)).hasFDerivAt.comp z.val (deckCoordinate_hasFDerivAt nu k z.val)
  have he' := he.fderiv_eq (𝕜 := ℝ)
  rw [hd.fderiv] at he'
  exact congrArg (fun L => L v) he'

theorem actual_nativeDirection_deck (hS : S.GeometryConditions) (k : ℤ)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) (v : Model 4) :
    actualCoverDirection (actualReferenceCoverCoefficients S hS p)
      (localLift S.bundle (S.atlas.charts p) T) (deckCoordinateCLM nu k v) (deckCoordinates nu k z.val) =
    (S.atlas.charts p).isotropy k (actualCoverDirection (actualReferenceCoverCoefficients S hS p)
      (localLift S.bundle (S.atlas.charts p) T) v z.val) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let q := coverPoint nu (S.atlas.charts p).chart z
  let w := actualDeckPoint S p k z
  have hzq : coverPoint nu (S.atlas.charts p).chart z ∈ (extChartAt (𝓡 4) q).source :=
    mem_extChartAt_source q
  have hwq : coverPoint nu (S.atlas.charts p).chart w ∈ (extChartAt (𝓡 4) q).source := by
    rw [actualDeckPoint_base]; exact hzq
  let X := fun i : Fin 4 => nativeFixedChartField q i
  have h1 := actual_cover_coordinate_sum S hS p T hT q X w hwq (fun _ => rfl)
    (deckCoordinateCLM nu k v)
  have h2 := actual_cover_coordinate_sum S hS p T hT q X z hzq (fun _ => rfl) v
  simp only [w,actualDeckPoint] at h1
  rw [h1,h2,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul]
  have hg := congrArg (fun a : Model 4 => a i)
    (actual_coverCoordinates_deck_derivative S p k q z hzq v)
  change gradientCoefficient (coverCoordinates S p q) (deckCoordinateCLM nu k v) i
    (deckCoordinates nu k z.val) = gradientCoefficient (coverCoordinates S p q) v i z.val at hg
  rw [hg,actual_localLift_deck S p k]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConnectionDeck
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConnectionDeck.actual_localLift_deck_derivative
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConnectionDeck.actual_coverCoordinates_deck_derivative
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ConnectionDeck.actual_nativeDirection_deck
