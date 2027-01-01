import P012WholeOriginal
import P026RetainedConnectionArrow
import OriginalFrame809RetainedV2

/-! Original reference coefficient pieces for P026. The retained coefficient is
the original choice in hS.coverConnection, and the cap coefficient is literally
zero on the same original initial fibre. Global arrow gluing is added below
using the original chart transitions, without introducing a new connection. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Connection
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open FloerObjects ASDAdjoint ASDSectors ASDGeometry EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020
open NativeCoverCoefficientCurvature NativeCoverCartanCalculus NativeCoverGradientRelation
open Geometry.GG26CanonicalFibre

universe u v

open NativeAdjointDerivationMetric NativeWeakCurvatureConstruction

theorem nativeCrossBracket_matrix_skew_derivation
    (D : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (hD : ∀ i j : Fin 3, D (Pi.single j 1) i + D (Pi.single i 1) j = 0)
    (a b : Fin 3 → ℝ) :
    D (nativeCrossBracket a b) = nativeCrossBracket (D a) b + nativeCrossBracket a (D b) := by
  have hexp (x : Fin 3 → ℝ) (i : Fin 3) :
      D x i = ∑ j : Fin 3, x j * D (Pi.single j 1) i := by
    have hx : x = ∑ j : Fin 3, x j • Pi.single j 1 := by
      funext k
      simp [Pi.single_apply]
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h00 : D (Pi.single 0 1) 0 = 0 := by linarith [hD 0 0]
  have h11 : D (Pi.single 1 1) 1 = 0 := by linarith [hD 1 1]
  have h22 : D (Pi.single 2 1) 2 = 0 := by linarith [hD 2 2]
  have h10 : D (Pi.single 0 1) 1 = -D (Pi.single 1 1) 0 := by linarith [hD 1 0]
  have h20 : D (Pi.single 0 1) 2 = -D (Pi.single 2 1) 0 := by linarith [hD 2 0]
  have h21 : D (Pi.single 1 1) 2 = -D (Pi.single 2 1) 1 := by linarith [hD 2 1]
  funext i
  rw [hexp (nativeCrossBracket a b) i]
  fin_cases i <;>
    norm_num [nativeCrossBracket, hexp a, hexp b, Fin.sum_univ_three,
      h00, h11, h22, h10, h20, h21] <;> ring

/-- For the same original three-dimensional adjoint model, the metric
skewness of a coefficient forces its actual commutator derivation law. -/
theorem nativeAdjoint_skew_derivation
    (D : AdjointModel →ₗ[ℝ] AdjointModel)
    (hD : ∀ a b, inner ℝ (D a) b + inner ℝ a (D b) = 0)
    (a b : AdjointModel) :
    D (actualCommutator SU2Model a b) =
      actualCommutator SU2Model (D a) b + actualCommutator SU2Model a (D b) := by
  let e := nativeAdjointRealCoordinates
  let L := e.toLinearMap.comp (D.comp e.symm.toLinearMap)
  have hL (i j : Fin 3) : L (Pi.single j 1) i + L (Pi.single i 1) j = 0 := by
    have h := hD (e.symm (Pi.single j 1)) (e.symm (Pi.single i 1))
    rw [nativeAdjointRealCoordinates_inner, nativeAdjointRealCoordinates_inner] at h
    change (∑ k : Fin 3, e (D (e.symm (Pi.single j 1))) k *
        e (e.symm (Pi.single i 1)) k) +
      (∑ k : Fin 3, e (e.symm (Pi.single j 1)) k *
        e (D (e.symm (Pi.single i 1))) k) = 0 at h
    simp only [e.apply_symm_apply] at h
    simpa [L, LinearMap.comp_apply, Pi.single_apply] using h
  have hLapply (R : AdjointModel) : L (e R) = e (D R) := by
    change e (D (e.symm (e R))) = e (D R)
    rw [e.symm_apply_apply]
  have h := nativeCrossBracket_matrix_skew_derivation L hL (e a) (e b)
  rw [← nativeAdjointRealCoordinates_commutator, hLapply, hLapply, hLapply] at h
  apply e.injective
  rw [map_add, nativeAdjointRealCoordinates_commutator,
    nativeAdjointRealCoordinates_commutator]
  exact h


abbrev LocalCoefficients (W : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W] :=
  Model 4 → Model 4 →L[ℝ] (W →L[ℝ] W)

def localDerivative {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : LocalCoefficients W) (s : Model 4 → W) (z w : Model 4) : W :=
  fderiv ℝ s z w + A z w (s z)

theorem localDerivative_zero {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (s : Model 4 → W) (z w : Model 4) :
    localDerivative (0 : LocalCoefficients W) s z w = fderiv ℝ s z w := by
  simp [localDerivative]

/-- Change only the constant fibre coordinates, preserving the exact
endomorphism of the original fibre. The isometry points from the new fibre
to the original model. -/
def conjugateEndomorphism {V : Type u} {W : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (e : V ≃ₗᵢ[ℝ] W) :
    (W →L[ℝ] W) →L[ℝ] (V →L[ℝ] V) :=
  ((ContinuousLinearMap.compL ℝ V W V).flip
      e.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousLinearMap.compL ℝ W W V
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem conjugateEndomorphism_apply {V : Type u} {W : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (e : V ≃ₗᵢ[ℝ] W)
    (D : W →L[ℝ] W) (a : V) :
    conjugateEndomorphism e D a = e.symm (D (e a)) := rfl

def conjugateCoefficients {V : Type u} {W : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) (A : LocalCoefficients W) : LocalCoefficients V :=
  fun z => (conjugateEndomorphism e).comp (A z)

theorem conjugateCoefficients_apply {V : Type u} {W : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) (A : LocalCoefficients W) (z w : Model 4) (a : V) :
    conjugateCoefficients e A z w a = e.symm (A z w (e a)) := rfl

theorem conjugateCoefficients_zero {V : Type u} {W : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (e : V ≃ₗᵢ[ℝ] W) :
    conjugateCoefficients e (0 : LocalCoefficients W) = 0 := by
  funext z
  apply ContinuousLinearMap.ext
  intro w
  apply ContinuousLinearMap.ext
  intro a
  simp [conjugateCoefficients_apply]

theorem conjugateCoefficients_smooth {V : Type u} {W : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) (A : LocalCoefficients W)
    (U : Set (Model 4)) (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (conjugateCoefficients e A) U :=
  contDiffOn_const.clm_comp hA

theorem localDerivative_conjugate {V : Type u} {W : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) (A : LocalCoefficients W)
    (s : Model 4 → V) (z w : Model 4) (hs : DifferentiableAt ℝ s z) :
    e (localDerivative (conjugateCoefficients e A) s z w) =
      localDerivative A (e ∘ s) z w := by
  have hd := (e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
    hs.hasFDerivAt).fderiv
  change fderiv ℝ (e ∘ s) z =
    e.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ s z) at hd
  unfold localDerivative
  rw [map_add, hd, conjugateCoefficients_apply, e.apply_symm_apply]
  rfl

/-- Exact coefficient pullback by a constant chosen coordinate frame. The
linear map acts on the tangent slot as well as on the evaluation point. -/
def pullbackCoefficients {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : LocalCoefficients W) (Q : Model 4 ≃L[ℝ] Model 4) : LocalCoefficients W :=
  fun z => (A (Q z)).comp Q.toContinuousLinearMap

theorem pullbackCoefficients_apply {W : Type v}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : LocalCoefficients W) (Q : Model 4 ≃L[ℝ] Model 4)
    (z w : Model 4) (a : W) :
    pullbackCoefficients A Q z w a = A (Q z) (Q w) a := rfl

theorem pullbackCoefficients_smooth {W : Type v}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : LocalCoefficients W) (Q : Model 4 ≃L[ℝ] Model 4)
    (U : Set (Model 4)) (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (pullbackCoefficients A Q) (Q ⁻¹' U) :=
  (hA.comp Q.contDiff.contDiffOn (fun _ hz => hz)).clm_comp contDiffOn_const

theorem localDerivative_pullback {W : Type v}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : LocalCoefficients W) (Q : Model 4 ≃L[ℝ] Model 4)
    (s : Model 4 → W) (z w : Model 4) (hs : DifferentiableAt ℝ s (Q z)) :
    localDerivative (pullbackCoefficients A Q) (s ∘ Q) z w =
      localDerivative A s (Q z) (Q w) := by
  unfold localDerivative
  rw [fderiv_comp z hs Q.differentiableAt]
  rw [Q.fderiv]
  rfl

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)

/-- Exactly the original retained reference coefficients. -/
def retainedCoefficients (p : Completion.Surface d.disk) : LocalCoefficients AdjointModel :=
  referenceCoverCoefficients S hS p

theorem retainedCoefficients_original (p : Completion.Surface d.disk) :
    retainedCoefficients x d S hS p = Classical.choose (hS.coverConnection p) := rfl

theorem retainedCoefficients_smooth (p : Completion.Surface d.disk) :
    ContDiffOn ℝ ∞ (retainedCoefficients x d S hS p)
      (uniformizingSource S.completion n (S.atlas.charts p).chart) :=
  (referenceCoverCoefficients_condition S hS p).1

theorem retainedCoefficients_metric (p : Completion.Surface d.disk)
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion n (S.atlas.charts p).chart)
    (w : Model 4) (a b : AdjointModel) :
    inner ℝ (retainedCoefficients x d S hS p z w a) b +
      inner ℝ a (retainedCoefficients x d S hS p z w b) = 0 :=
  (referenceCoverCoefficients_condition S hS p).2.1 z hz w a b

/-- The same original smooth reference coefficients satisfy the original
finite-deck equation on the full uniformizing source, including its axis. -/
theorem retainedCoefficients_deck (p : Completion.Surface d.disk) (k : ℤ)
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion n (S.atlas.charts p).chart)
    (w : Model 4) (a : AdjointModel) :
    retainedCoefficients x d S hS p (deckCoordinates n k z)
        (Geometry.GG17.deckCoordinateCLM n k w) ((S.atlas.charts p).isotropy k a) =
      (S.atlas.charts p).isotropy k (retainedCoefficients x d S hS p z w a) :=
  Geometry.GG17ConnectionDeck.actualReferenceCoverCoefficients_deck S hS p k z hz w a

/-- Actual original overlap, with its true base derivative in the tangent
slot and the derivative of its actual nonconstant fibre transition. The
law includes every point of the overlap, including the branch axis. -/
theorem retainedCoefficients_transition (p q : Completion.Surface d.disk)
    (F : OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (z : Model 4) (hz : z ∈ F.change.source) (w : Model 4) (a : AdjointModel) :
    retainedCoefficients x d S hS q (F.change z) (fderiv ℝ F.change z w)
        (F.linear z a) =
      F.linear z (retainedCoefficients x d S hS p z w a) -
        fderiv ℝ (fun y => (F.linear y).toContinuousLinearEquiv.toContinuousLinearMap) z w a :=
  P026ReferenceArrow.coefficients_transition S p q F hS z hz w a

/-- Literal original adjoint Lie bracket compatibility, derived from the
same actual metric coefficient law; no new bracket hypothesis is assumed. -/
theorem retainedCoefficients_lie (p : Completion.Surface d.disk)
    (z : Model 4) (hz : z ∈ uniformizingSource S.completion n (S.atlas.charts p).chart)
    (w : Model 4) (a b : AdjointModel) :
    retainedCoefficients x d S hS p z w (actualCommutator SU2Model a b) =
      actualCommutator SU2Model (retainedCoefficients x d S hS p z w a) b +
      actualCommutator SU2Model a (retainedCoefficients x d S hS p z w b) :=
  nativeAdjoint_skew_derivation (retainedCoefficients x d S hS p z w).toLinearMap
    (retainedCoefficients_metric x d S hS p z hz w) a b

open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG02.OriginalFrame809 Geometry.GG06.Rescue809
local instance : TopologicalSpace
    (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment
      x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

/-- The exact inherited normalized retained chart coefficient. Its frame is
the original retained950NativeGauge at the original chart centre. -/
def retained809Coefficients (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p) : LocalCoefficients AdjointModel :=
  pullbackCoefficients (retainedCoefficients x d S hS p)
    (retained950NativeGauge (retained984Weight x d n S p bp.val)).symm

theorem retained809Coefficients_readback (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p) (z w : Model 4) (a : AdjointModel) :
    retained809Coefficients x d S hS p bp z w a =
      retainedCoefficients x d S hS p
        ((retained950NativeGauge (retained984Weight x d n S p bp.val)).symm z)
        ((retained950NativeGauge (retained984Weight x d n S p bp.val)).symm w) a := rfl

theorem retained809Coefficients_smooth (hn : 0 < n) (beta : ℝ)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p) :
    ContDiffOn ℝ ∞ (retained809Coefficients x d S hS p bp)
      (@Registry809.Native949ChartData.domain _ _
        (retained809NormalizedChart x d n S hn beta p bp)) := by
  apply (pullbackCoefficients_smooth _ _ _
    (retainedCoefficients_smooth x d S hS p)).mono
  intro z hz
  exact hz.1.1

theorem retained809Coefficients_metric (hn : 0 < n) (beta : ℝ)
    (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p)
    (z : Model 4) (hz : z ∈ (@Registry809.Native949ChartData.domain _ _
        (retained809NormalizedChart x d n S hn beta p bp)))
    (w : Model 4) (a b : AdjointModel) :
    inner ℝ (retained809Coefficients x d S hS p bp z w a) b +
      inner ℝ a (retained809Coefficients x d S hS p bp z w b) = 0 :=
  retainedCoefficients_metric x d S hS p _ hz.1.1 _ a b

/-- Literal original physical tangent and original native adjoint connection,
with no extra connection-compatibility premise. -/
theorem retainedDerivative_actual (p : Completion.Surface d.disk)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (w : Model 4) :
    localDerivative (retainedCoefficients x d S hS p)
      (localLift S.bundle (S.atlas.charts p) T) z.val w =
      (S.atlas.charts p).fiberIsometry z
        (S.nativeAdjoint.val T (coverPoint n (S.atlas.charts p).chart z)
          (coverTangent n (S.atlas.charts p).chart z w)) :=
  coverDirection_localLift S.bundle (S.atlas.charts p) S.adjoint S.reference
    S.nativeAdjoint (referenceCoverCoefficients S hS p)
    (referenceCoverCoefficients_condition S hS p) T hT z w

variable (hAb : AbelianBoundary S) (anchor : Circle)

/-- Both caps use the same original chosen initial real fibre. -/
def capCoefficients : LocalCoefficients (V S hS hAb anchor) := 0

theorem capCoefficients_zero : capCoefficients x d S hS hAb anchor = 0 := rfl

theorem capCoefficients_smooth (U : Set (Model 4)) :
    ContDiffOn ℝ ∞ (capCoefficients x d S hS hAb anchor) U :=
  contDiffOn_const

theorem capDerivative_actual (s : Model 4 → V S hS hAb anchor) (z w : Model 4) :
    localDerivative (capCoefficients x d S hS hAb anchor) s z w = fderiv ℝ s z w :=
  localDerivative_zero s z w

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Connection
