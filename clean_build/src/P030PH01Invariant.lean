import P030PH01RetainedSignedDensity
import P030GG38RealDictionary

/-! The invariant quarter adjoint polynomial and its real skew recovery
on the very same original D28 fibre. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030PH01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceNativeAdjointTrace
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
  NativeWeakCurvatureConstruction NativeAdjointModelIdentification NativeSharpCommutatorBound
  NativeAdjointCurvatureRecovery
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
open Geometry.GG13Physical P026OriginalContext GG28Construction P026Connection
open P030Original

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "E" => selectedCoordinates x d n S hS hAb anchor hn Q.D7
local notation "ad" => selectedAdjoint x d n S hS hAb pos anchor hn Q hReduction
local notation "k" => quarterAdjointPair x d n S hS hAb pos anchor hn Q hReduction

/-- Trace invariance under a genuine Lie-fibre identification. The actual
arrow and finite-deck instances are proved immediately below. -/
theorem quarter_pair_natural (i j : Q.D7.native.Chart)
    (e : F i ≃ₗ[ℝ] F j)
    (he : ∀ a b, e (((P).D28.model.native hS hAb).bracket i a b) =
      ((P).D28.model.native hS hAb).bracket j (e a) (e b)) (a b : F i) :
    k j (e a) (e b) = k i a b := by
  have had (c : F i) : ad j (e c) = e.conj (ad i c) := by
    apply LinearMap.ext
    intro t
    change ((P).D28.model.native hS hAb).bracket j (e c) t =
      e (((P).D28.model.native hS hAb).bracket i c (e.symm t))
    simpa only [LinearEquiv.apply_symm_apply] using (he c (e.symm t)).symm
  unfold quarterAdjointPair
  rw [had, had, ← e.conj_comp, LinearMap.trace_conj']

theorem quarter_pair_arrow (a : Q.D7.native.Arrow) (z : E4)
    (hz : z ∈ Q.D7.native.arrowDomain a)
    (b c : F (Q.D7.native.sourceChart a)) :
    k (Q.D7.native.targetChart a)
      (((P).D28.model.native hS hAb).transition a z b)
      (((P).D28.model.native hS hAb).transition a z c) =
      k (Q.D7.native.sourceChart a) b c :=
  quarter_pair_natural x d n S hS hAb pos anchor hn Q hReduction _ _
    (((P).D28.model.native hS hAb).transition a z).toLinearEquiv
    (((P).D28.model.native hS hAb).transition_bracket a z hz) b c

theorem quarter_pair_deck (i : Q.D7.native.Chart) (g : ZMod (Q.D7.native.order i))
    (a b : F i) :
    k i (((P).D28.model.native hS hAb).deck i g a)
      (((P).D28.model.native hS hAb).deck i g b) = k i a b :=
  quarter_pair_natural x d n S hS hAb pos anchor hn Q hReduction i i
    (((P).D28.model.native hS hAb).deck i g).toLinearEquiv
    (((P).D28.model.native hS hAb).deck_bracket i g) a b

/-- The unreduced trace has the physical factor four, before the quarter
and the later characteristic normalization by 8 pi squared. -/
theorem trace_ad_factor_four (i : Q.D7.native.Chart) (a b : F i) :
    LinearMap.trace ℝ (F i) ((ad i a).comp (ad i b)) =
      4 * (Matrix.trace (toMatrixLower (P030GG38.actualLowerCoordinates x d n S hS hAb anchor hn Q i a) *
        toMatrixLower (P030GG38.actualLowerCoordinates x d n S hS hAb anchor hn Q i b))).re := by
  have h := quarterAdjointPair_eq_native_matrix x d n S hS hAb pos anchor hn Q hReduction i a b
  unfold quarterAdjointPair at h
  rw [P030GG38.actual_lower_matrix, P030GG38.actual_lower_matrix]
  linarith

/-- The Casimir recovery is constructed from the actual colour fibre via
its accepted original real coordinates. -/
def actualRecovery (i : Q.D7.native.Chart) (R : F i →L[ℝ] F i) : F i :=
  (E i).symm (curvatureRecovery (conjugateEndomorphism (E i).symm R))

def actualGenerator (i : Q.D7.native.Chart) (j : Fin 3) : F i :=
  (E i).symm (nativeGenerator j)

theorem actualRecovery_eighth_sum (i : Q.D7.native.Chart) (R : F i →L[ℝ] F i) :
    actualRecovery x d n S hS hAb anchor hn Q i R =
      (1 / 8 : ℝ) • ∑ j : Fin 3, ((P).D28.model.native hS hAb).bracket i
        (actualGenerator x d n S hS hAb anchor hn Q i j)
        (R (actualGenerator x d n S hS hAb anchor hn Q i j)) := by
  apply (E i).injective
  simp only [actualRecovery, LinearIsometryEquiv.apply_symm_apply, map_smul, map_sum]
  rw [curvatureRecovery_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [(P).D28.model.native_bracket hS hAb, selected_bracket_read]
  simp only [actualGenerator, LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem actualRecovery_adjoint (i : Q.D7.native.Chart) (a : F i) :
    actualRecovery x d n S hS hAb anchor hn Q i
      (((P).D28.model.native hS hAb).bracket i a) = a := by
  have he : conjugateEndomorphism (E i).symm
      (((P).D28.model.native hS hAb).bracket i a) =
      commutatorContinuous SU2Model (E i a) := by
    apply ContinuousLinearMap.ext
    intro b
    change E i (((P).D28.model.native hS hAb).bracket i a ((E i).symm b)) = _
    rw [(P).D28.model.native_bracket hS hAb, selected_bracket_read]
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  unfold actualRecovery
  rw [he, curvatureRecovery_adjoint, LinearIsometryEquiv.symm_apply_apply]

/-- The right inverse is asserted only for real metric-skew operators. -/
theorem actual_adjoint_recovery_skew (i : Q.D7.native.Chart) (R : F i →L[ℝ] F i)
    (hR : ∀ a b, inner ℝ (R a) b + inner ℝ a (R b) = 0) :
    ((P).D28.model.native hS hAb).bracket i
      (actualRecovery x d n S hS hAb anchor hn Q i R) = R := by
  let RN := conjugateEndomorphism (E i).symm R
  have hRN : ∀ a b, inner ℝ (RN a) b + inner ℝ a (RN b) = 0 := by
    intro a b
    have h := hR ((E i).symm a) ((E i).symm b)
    rw [← (E i).inner_map_map, ← (E i).inner_map_map] at h
    simpa only [RN, conjugateEndomorphism_apply, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.apply_symm_apply] using h
  have hr := Geometry.GG32Recovery.adjoint_curvatureRecovery_of_skew RN hRN
  apply ContinuousLinearMap.ext
  intro a
  apply (E i).injective
  rw [(P).D28.model.native_bracket hS hAb, selected_bracket_read]
  simp only [actualRecovery, LinearIsometryEquiv.apply_symm_apply]
  have ha := congrArg (fun T : AdjointModel →L[ℝ] AdjointModel => T (E i a)) hr
  change commutatorContinuous SU2Model
    (curvatureRecovery (conjugateEndomorphism (E i).symm R)) (E i a) = E i (R a)
  simpa only [RN, conjugateEndomorphism_apply, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.symm_apply_apply] using ha

theorem quarterCurvatureSix_cap_zero (i : Q.D7.native.Chart)
    (hi : P026Curvature.isCapIndex x d S (Q.D7.charts.finite.index i))
    (z : E4) (w : Fin 4 → E4) :
    quarterCurvatureSix x d n S hS hAb pos anchor hn Q hReduction i z w = 0 := by
  unfold quarterCurvatureSix
  apply Finset.sum_eq_zero
  intro j _
  exact actual_GG38_quarterAdjoint_pair_cap_zero x d n S hS hAb pos anchor hn Q hReduction i hi z _ _ _ _

/-- The invariant polynomial is evaluated on all four actual arrow
tangent slots, using the true original D32 curvature arrow law. -/
theorem quarterCurvatureSix_arrow (a : Q.D7.native.Arrow) (z : E4)
    (hz : z ∈ Q.D7.native.arrowDomain a) (w : Fin 4 → E4) :
    quarterCurvatureSix x d n S hS hAb pos anchor hn Q hReduction
      (Q.D7.native.targetChart a) (Q.D7.native.arrow a z)
      (fun j => fderiv ℝ (Q.D7.native.arrow a) z (w j)) =
    quarterCurvatureSix x d n S hS hAb pos anchor hn Q hReduction
      (Q.D7.native.sourceChart a) z w := by
  unfold quarterCurvatureSix
  apply Finset.sum_congr rfl
  intro j _
  rw [(P).D32.arrow a z hz, (P).D32.arrow a z hz]
  exact quarter_pair_arrow x d n S hS hAb pos anchor hn Q hReduction a z hz _ _

#print axioms quarter_pair_arrow
#print axioms quarter_pair_deck
#print axioms trace_ad_factor_four
#print axioms actualRecovery_eighth_sum
#print axioms actualRecovery_adjoint
#print axioms actual_adjoint_recovery_skew
#print axioms quarterCurvatureSix_cap_zero
#print axioms quarterCurvatureSix_arrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030PH01
