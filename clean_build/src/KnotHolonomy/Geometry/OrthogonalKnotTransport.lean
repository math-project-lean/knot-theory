import KnotHolonomy.Geometry.OrientedSphereTransport
import KnotHolonomy.Unknotting.DiagramEquivalence.AnyChartUnknot
import KnotHolonomy.Unknotting.DiagramEquivalence.GeometricFiniteness
import KnotHolonomy.Family.DoubleTwistCancelledHeight

/-!
# Actual unsigned knot and crossing-path transport by ambient orthogonal maps

An actual ambient linear isometry restricts to an actual sphere diffeomorphism.
Given ambient isotopies are conjugated, not replaced by an assertion that the
orthogonal map is isotopic to the identity. Actual crossing homotopies have
their family, branch tangents, and velocities transported through the linear
map, preserving their derivative identities and event rank. This yields a
quotient equivalence, exact path and cost preservation, and an explicitly
proved fixed unknot class. No signed crossing or disk transport is asserted.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Geometry.OrthogonalKnotTransport
open KnotHolonomy.Unknotting KnotType
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family

abbrev E4 := AmbientFour
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Genuine restriction of an actual ambient orthogonal map and its inverse to S3. -/
def sphereDiffeomorph (A : E4 ≃ₗᵢ[ℝ] E4) : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3 where
  toEquiv := A.unitSphereEquiv
  contMDiff_toFun := by
    change ContMDiff (𝓡 3) (𝓡 3) ∞ A.toLinearIsometry.unitSphereMap
    exact A.toLinearIsometry.isSmoothEmbedding_unitSphereMap.contMDiff
  contMDiff_invFun := by
    change ContMDiff (𝓡 3) (𝓡 3) ∞ A.symm.toLinearIsometry.unitSphereMap
    exact A.symm.toLinearIsometry.isSmoothEmbedding_unitSphereMap.contMDiff

@[simp] theorem sphereDiffeomorph_coe (A : E4 ≃ₗᵢ[ℝ] E4) (z : S3) :
    (sphereDiffeomorph A z : E4) = A (z : E4) := rfl

/-- Actual postcomposition of a genuine representative by the sphere diffeomorphism. -/
def transportRepresentative (A : E4 ≃ₗᵢ[ℝ] E4) (K : Representative) : Representative :=
  K.transDiffeomorph (sphereDiffeomorph A)

@[simp] theorem transportRepresentative_apply (A : E4 ≃ₗᵢ[ℝ] E4) (K : Representative) (z : Circle) :
    transportRepresentative A K z = sphereDiffeomorph A (K z) := rfl

@[simp] theorem transportRepresentative_coe (A : E4 ≃ₗᵢ[ℝ] E4) (K : Representative) (z : Circle) :
    (transportRepresentative A K z : E4) = A (K z : E4) := rfl

@[simp] theorem transportRepresentative_inverse (A : E4 ≃ₗᵢ[ℝ] E4) (K : Representative) :
    transportRepresentative A.symm (transportRepresentative A K) = K := by
  apply TauCeti.SmoothEmbedding.ext
  intro z
  apply Subtype.ext
  change A.symm (A (K z : E4)) = (K z : E4)
  exact A.symm_apply_apply _

@[simp] theorem transportRepresentative_inverse' (A : E4 ≃ₗᵢ[ℝ] E4) (K : Representative) :
    transportRepresentative A (transportRepresentative A.symm K) = K := by
  apply TauCeti.SmoothEmbedding.ext
  intro z
  apply Subtype.ext
  change A (A.symm (K z : E4)) = (K z : E4)
  exact A.apply_symm_apply _

/-- A given actual ambient isotopy is conjugated by the actual sphere diffeomorphism. -/
theorem ambientEquiv_transport (A : E4 ≃ₗᵢ[ℝ] E4) {K L : Representative}
    (h : AmbientEquiv K L) : AmbientEquiv (transportRepresentative A K) (transportRepresentative A L) := by
  obtain ⟨Φ, hΦ⟩ := h
  let e := sphereDiffeomorph A
  let Ψ := Φ.transDiffeomorph e
  refine ⟨Ψ, ?_⟩
  change Ψ.final '' range (K.transDiffeomorph e) = range (L.transDiffeomorph e)
  rw [TauCeti.SmoothEmbedding.range_transDiffeomorph, TauCeti.SmoothEmbedding.range_transDiffeomorph]
  have he : Ψ.final ∘ e = e ∘ Φ.final := by
    funext x
    simp [Ψ, TauCeti.Diffeotopy.final_apply]
  rw [← Set.image_comp, he, Set.image_comp, hΦ]

/-- The actual orthogonal map acts on the ambient-isotopy quotient. -/
def knotMap (A : E4 ≃ₗᵢ[ℝ] E4) : Knot → Knot :=
  Quotient.map (transportRepresentative A) (fun _ _ h => ambientEquiv_transport A h)

@[simp] theorem knotMap_mk (A : E4 ≃ₗᵢ[ℝ] E4) (K : Representative) :
    knotMap A (mk K) = mk (transportRepresentative A K) := rfl

@[simp] theorem knotMap_inverse (A : E4 ≃ₗᵢ[ℝ] E4) (k : Knot) : knotMap A.symm (knotMap A k) = k := by
  obtain ⟨K, rfl⟩ := mk_surjective k
  rw [knotMap_mk, knotMap_mk, transportRepresentative_inverse]

@[simp] theorem knotMap_inverse' (A : E4 ≃ₗᵢ[ℝ] E4) (k : Knot) : knotMap A (knotMap A.symm k) = k := by
  obtain ⟨K, rfl⟩ := mk_surjective k
  rw [knotMap_mk, knotMap_mk, transportRepresentative_inverse']

/-- An actual equivalence of knot classes, which may act by mirroring. -/
def knotEquiv (A : E4 ≃ₗᵢ[ℝ] E4) : Knot ≃ Knot where
  toFun := knotMap A
  invFun := knotMap A.symm
  left_inv := knotMap_inverse A
  right_inv := knotMap_inverse' A

/-- Actual geometric crossing transport, including the four ordinary derivative identities. -/
def transportCrossingHomotopy (A : E4 ≃ₗᵢ[ℝ] E4) {K L : Representative}
    (h : CrossingHomotopy K L) : CrossingHomotopy (transportRepresentative A K) (transportRepresentative A L) where
  family t z := sphereDiffeomorph A (h.family t z)
  smooth := (sphereDiffeomorph A).contMDiff.comp h.smooth
  source z := congrArg (sphereDiffeomorph A) (h.source z)
  target z := congrArg (sphereDiffeomorph A) (h.target z)
  regular t ht z :=
    ((sphereDiffeomorph A).isLocalDiffeomorph (h.family t z)).isDiffImmersionAt (by simp) |>.comp
      (h.regular t ht z)
  injective_off_event t ht hn := (sphereDiffeomorph A).injective.comp (h.injective_off_event t ht hn)
  first := h.first
  second := h.second
  distinct := h.distinct
  double_point := congrArg (sphereDiffeomorph A) h.double_point
  only_double_pair x y hn he := h.only_double_pair x y hn ((sphereDiffeomorph A).injective he)
  firstCurve := h.firstCurve
  secondCurve := h.secondCurve
  firstCurve_smooth := h.firstCurve_smooth
  secondCurve_smooth := h.secondCurve_smooth
  firstCurve_zero := h.firstCurve_zero
  secondCurve_zero := h.secondCurve_zero
  firstTangent := A h.firstTangent
  secondTangent := A h.secondTangent
  firstVelocity := A h.firstVelocity
  secondVelocity := A h.secondVelocity
  firstTangent_deriv := A.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h.firstTangent_deriv
  secondTangent_deriv := A.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h.secondTangent_deriv
  firstVelocity_deriv := A.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h.firstVelocity_deriv
  secondVelocity_deriv := A.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h.secondVelocity_deriv
  transverse := by
    have hl := h.transverse.map' A.toLinearMap (LinearMap.ker_eq_bot.mpr A.injective)
    convert hl using 1
    funext i
    fin_cases i <;> simp [map_sub]

/-- Either time direction of a real geometric crossing is preserved. -/
theorem representativeCrossing_transport (A : E4 ≃ₗᵢ[ℝ] E4) {K L : Representative}
    (h : RepresentativeCrossing K L) :
    RepresentativeCrossing (transportRepresentative A K) (transportRepresentative A L) := by
  rcases h with h | h
  · rcases h with ⟨hc⟩
    exact Or.inl ⟨transportCrossingHomotopy A hc⟩
  · rcases h with ⟨hc⟩
    exact Or.inr ⟨transportCrossingHomotopy A hc⟩

/-- The saturated actual crossing relation descends through the quotient transport. -/
theorem crossing_transport (A : E4 ≃ₗᵢ[ℝ] E4) {k l : Knot} (h : Crossing k l) :
    Crossing (knotMap A k) (knotMap A l) := by
  obtain ⟨K, L, hK, hL, hc⟩ := h
  refine ⟨transportRepresentative A K, transportRepresentative A L, ?_, ?_, representativeCrossing_transport A hc⟩
  · simpa only [knotMap_mk] using congrArg (knotMap A) hK
  · simpa only [knotMap_mk] using congrArg (knotMap A) hL

/-- Crossing equivalence is proved in both directions by the actual inverse orthogonal map. -/
theorem crossing_transport_iff (A : E4 ≃ₗᵢ[ℝ] E4) (k l : Knot) :
    Crossing (knotMap A k) (knotMap A l) ↔ Crossing k l := by
  constructor
  · intro h
    simpa only [knotMap_inverse] using crossing_transport A.symm h
  · exact crossing_transport A

/-- Exact actual paths keep their event count under orthogonal transport. -/
theorem exactPath_transport (A : E4 ≃ₗᵢ[ℝ] E4) {n : ℕ} {k l : Knot}
    (p : ExactPath Crossing n k l) : ExactPath Crossing n (knotMap A k) (knotMap A l) :=
  p.map (knotMap A) (crossing_transport A)

theorem exactPath_transport_iff (A : E4 ≃ₗᵢ[ℝ] E4) (n : ℕ) (k l : Knot) :
    ExactPath Crossing n (knotMap A k) (knotMap A l) ↔ ExactPath Crossing n k l :=
  exactPath_equiv_iff (knotEquiv A) (fun k l => (crossing_transport_iff A k l).symm)

/-- Minimum actual crossing distance is preserved, including unreachable pairs. -/
theorem crossingDistance_transport (A : E4 ≃ₗᵢ[ℝ] E4) (k l : Knot) :
    crossingDistance (knotMap A k) (knotMap A l) = crossingDistance k l :=
  minCost_equiv (knotEquiv A) (fun k l => (crossing_transport_iff A k l).symm) k l

/-- The image of the standard unknot is an actual isometric great circle. -/
theorem transportRepresentative_unknot (A : E4 ≃ₗᵢ[ℝ] E4) :
    transportRepresentative A unknotRepresentative =
      TauCeti.SmoothCircleEmbedding.greatCircle (n := 3)
        (A.toLinearIsometry.comp TauCeti.complexToEuclideanFour) := by
  apply TauCeti.SmoothEmbedding.ext
  intro z
  apply Subtype.ext
  change A (TauCeti.complexToEuclideanFour (z : ℂ)) =
    (A.toLinearIsometry.comp TauCeti.complexToEuclideanFour) (z : ℂ)
  rfl

/-- Fixing the unknot class uses the proved actual great-circle normalization, not a T-isotopy claim. -/
@[simp] theorem knotMap_unknot (A : E4 ≃ₗᵢ[ℝ] E4) : knotMap A unknot = unknot := by
  change mk (transportRepresentative A unknotRepresentative) = unknot
  rw [transportRepresentative_unknot]
  exact AnyChartUnknot.greatCircle_mk_eq_unknot _

/-- Unsigned extended unknotting cost is invariant under actual orthogonal sphere transport. -/
theorem unknottingCost_transport (A : E4 ≃ₗᵢ[ℝ] E4) (k : Knot) :
    unknottingCost (knotMap A k) = unknottingCost k := by
  calc
    unknottingCost (knotMap A k) = crossingDistance (knotMap A k) (knotMap A unknot) := by
      rw [knotMap_unknot]
      rfl
    _ = crossingDistance k unknot := crossingDistance_transport A k unknot
    _ = unknottingCost k := rfl

/-- The existing natural geometric unknotting number is therefore invariant too. -/
theorem geometricUnknottingNumber_transport (A : E4 ≃ₗᵢ[ℝ] E4) (k : Knot) :
    geometricUnknottingNumber (knotMap A k) = geometricUnknottingNumber k := by
  unfold geometricUnknottingNumber
  rw [unknottingCost_transport]

/-- The specific actual chart transport sends the retained old representative to the retained new one. -/
theorem orientedRepresentative_eq_transport (m : ℕ) :
    transportRepresentative OrientedSphereTransport.ambientTransport (DoubleTwistEmbedding.actualRepresentative m) =
      OrientedDoubleTwistEmbedding.actualRepresentative m := by
  apply TauCeti.SmoothEmbedding.ext
  intro z
  exact OrientedSphereTransport.sphereTransport_actualRepresentative m z

/-- The oriented knot is the image under the genuine quotient equivalence, not asserted equal to the old knot. -/
theorem oriented_actualKnot_eq_map (m : ℕ) :
    OrientedDoubleTwistEmbedding.actualKnot m =
      knotMap OrientedSphereTransport.ambientTransport (DoubleTwistEmbedding.actualKnot m) := by
  change mk (OrientedDoubleTwistEmbedding.actualRepresentative m) =
    mk (transportRepresentative OrientedSphereTransport.ambientTransport (DoubleTwistEmbedding.actualRepresentative m))
  rw [orientedRepresentative_eq_transport]

/-- Actual unsigned cost equality for the old and explicitly oriented families. -/
theorem oriented_actualKnot_unknottingCost (m : ℕ) :
    unknottingCost (OrientedDoubleTwistEmbedding.actualKnot m) =
      unknottingCost (DoubleTwistEmbedding.actualKnot m) := by
  rw [oriented_actualKnot_eq_map, unknottingCost_transport]

theorem oriented_actualKnot_geometricUnknottingNumber (m : ℕ) :
    geometricUnknottingNumber (OrientedDoubleTwistEmbedding.actualKnot m) =
      geometricUnknottingNumber (DoubleTwistEmbedding.actualKnot m) := by
  rw [oriented_actualKnot_eq_map, geometricUnknottingNumber_transport]

/-- Any actually supplied old-family unknotting path transfers with its exact event count. -/
theorem oriented_actualKnot_unknottingPath (m n : ℕ)
    (p : ExactPath Crossing n (DoubleTwistEmbedding.actualKnot m) unknot) :
    ExactPath Crossing n (OrientedDoubleTwistEmbedding.actualKnot m) unknot := by
  have hp := exactPath_transport OrientedSphereTransport.ambientTransport p
  simpa only [← oriented_actualKnot_eq_map, knotMap_unknot] using hp

/-- The transported actual cancellation endpoint remains an independently defined knot. -/
def orientedCancelledKnot (m : ℕ) : Knot :=
  knotMap OrientedSphereTransport.ambientTransport (DoubleTwistCancelledHeight.cancelledKnot m)

/-- The already proved actual m-step path transfers to the new oriented representative. -/
theorem oriented_cancelled_path (m : ℕ) :
    ExactPath Crossing m (OrientedDoubleTwistEmbedding.actualKnot m) (orientedCancelledKnot m) := by
  have hp := exactPath_transport OrientedSphereTransport.ambientTransport (DoubleTwistCancelledHeight.geometric_path m)
  simpa only [← oriented_actualKnot_eq_map, orientedCancelledKnot] using hp

/-- This is the explicit endpoint bound; it does not assume the cancellation endpoint is an unknot. -/
theorem oriented_unknottingCost_le_endpoint (m : ℕ) :
    unknottingCost (OrientedDoubleTwistEmbedding.actualKnot m) ≤
      (m : ℕ∞) + unknottingCost (orientedCancelledKnot m) :=
  (crossingDistance_triangle _ _ unknot).trans
    (add_le_add (crossingDistance_le_of_exactPath (oriented_cancelled_path m)) le_rfl)

end KnotHolonomy.Geometry.OrthogonalKnotTransport

