import KnotHolonomy.Unknotting.DiagramEquivalence.ChartRepresentatives
import KnotHolonomy.Unknotting.DiagramEquivalence.EventCoordinates
import KnotHolonomy.Unknotting.DiagramEquivalence.CircleTangentComparison

/-!
# Actual crossing homotopies in the fixed north-pole chart

A single omitted point for the entire real-time family is moved to north by
an actual identity-starting sphere diffeotopy. Its endpoint is proved to be
an ambient linear isometry, so all four given actual derivatives and their
independence transport to the canonical chart. No equivalence between
arbitrarily chosen sphere charts is assumed.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.FixedChartCrossing
open KnotType SphereChart SphereMotions

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Actual ambient linear endpoints are closed under composition of actual motions. -/
theorem linearEndpoint_trans
    (Φ Ψ : TauCeti.Diffeotopy (𝓡 3) ∞ SphereChart.S3)
    (hΦ : ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ x : SphereChart.S3, (Φ.final x : E4) = O (x : E4))
    (hΨ : ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ x : SphereChart.S3, (Ψ.final x : E4) = O (x : E4)) :
    ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ x : SphereChart.S3, ((Φ.trans Ψ).final x : E4) = O (x : E4) := by
  obtain ⟨O, hO⟩ := hΦ
  obtain ⟨P, hP⟩ := hΨ
  refine ⟨O.trans P, ?_⟩
  intro x
  rw [TauCeti.Diffeotopy.final_trans]
  change (Ψ.final (Φ.final x) : E4) = P (O (x : E4))
  rw [hP, hO]

/-- Both branches of the explicit point-to-north construction have genuine
ambient linear-isometry endpoints. The actual motion, not a chart change,
is what preserves the ambient isotopy class. -/
theorem pointToNorth_linearEndpoint (p : SphereChart.S3) :
    ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ x : SphereChart.S3,
      ((MoveOffPole.pointToNorthDiffeotopy p).final x : E4) = O (x : E4) := by
  classical
  unfold MoveOffPole.pointToNorthDiffeotopy
  split
  · exact ⟨reflectionEndpoint _ _, reflectionDiffeotopy_final_coe _ _ _⟩
  · apply linearEndpoint_trans
    · apply linearEndpoint_trans
      · exact ⟨reflectionEndpoint _ _, reflectionDiffeotopy_final_coe _ _ _⟩
      · exact ⟨reflectionEndpoint _ _, reflectionDiffeotopy_final_coe _ _ _⟩
    · exact ⟨reflectionEndpoint _ _, reflectionDiffeotopy_final_coe _ _ _⟩

variable {K L : Representative} (h : CrossingHomotopy K L)

/-- One actual pole omitted for every real time, obtained from low-dimensional Sard. -/
def omittedPole : SphereChart.S3 := Classical.choose (crossingHomotopy_exists_omitted_point h)

theorem omittedPole_avoids (t : ℝ) (z : Circle) : h.family t z ≠ omittedPole h :=
  Classical.choose_spec (crossingHomotopy_exists_omitted_point h) t z

/-- The same actual sphere motion is applied to the entire crossing movie. -/
def motion : TauCeti.Diffeotopy (𝓡 3) ∞ SphereChart.S3 :=
  MoveOffPole.pointToNorthDiffeotopy (omittedPole h)

def ambientEndpoint : E4 ≃ₗᵢ[ℝ] E4 :=
  Classical.choose (pointToNorth_linearEndpoint (omittedPole h))

theorem motion_final_coe (x : SphereChart.S3) :
    ((motion h).final x : E4) = ambientEndpoint h (x : E4) :=
  Classical.choose_spec (pointToNorth_linearEndpoint (omittedPole h)) x

def sphereFamily (t : ℝ) (z : Circle) : SphereChart.S3 := (motion h).final (h.family t z)

theorem sphereFamily_smooth :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 3) ∞
      (fun q : ℝ × Circle => sphereFamily h q.1 q.2) :=
  (motion h).final.contMDiff.comp h.smooth

theorem sphereFamily_avoids_north (t : ℝ) (z : Circle) : sphereFamily h t z ≠ northPole := by
  intro hz
  apply omittedPole_avoids h t z
  apply (motion h).final.injective
  exact hz.trans (MoveOffPole.pointToNorthDiffeotopy_final (omittedPole h)).symm

/-- The concrete globally smooth family in the canonical north-pole chart. -/
def family (q : ℝ × Circle) : R3 :=
  SphereChart.coordinates northPole (sphereFamily h q.1 q.2)

theorem family_smooth :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, R3) ∞ (family h) := by
  intro q
  have hx : sphereFamily h q.1 q.2 ∈ ChartRepresentatives.chartProjection.source := by
    simpa using sphereFamily_avoids_north h q.1 q.2
  exact (ChartRepresentatives.chartProjection_contMDiffOn.contMDiffAt
    (ChartRepresentatives.chartProjection.open_source.mem_nhds hx)).comp q
      (sphereFamily_smooth h).contMDiffAt

theorem family_slice_smooth (t : ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, R3) ∞ (fun z => family h (t, z)) :=
  (family_smooth h).comp (contMDiff_const.prodMk contMDiff_id)

/-- The fixed inverse chart recovers the exact moved sphere family pointwise. -/
theorem embedding_family (t : ℝ) (z : Circle) :
    embedding (family h (t, z)) = sphereFamily h t z := by
  apply Subtype.ext
  exact ambientMap_coordinates northPole _ (sphereFamily_avoids_north h t z)

theorem family_eq_iff (t : ℝ) (x y : Circle) :
    family h (t, x) = family h (t, y) ↔ h.family t x = h.family t y := by
  constructor
  · intro he
    apply (motion h).final.injective
    change sphereFamily h t x = sphereFamily h t y
    simpa only [embedding_family] using congrArg embedding he
  · exact fun he => congrArg (fun z => SphereChart.coordinates northPole ((motion h).final z)) he

theorem family_regular (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (z : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, R3) (fun x => family h (t, x)) z := by
  have hm : IsDiffImmersionAt (𝓡 1) (𝓡 3) (sphereFamily h t) z :=
    (((motion h).final.isLocalDiffeomorph (h.family t z)).isDiffImmersionAt (by simp)).comp
      (h.regular t ht z)
  have he : (fun x => embedding (family h (t, x))) = sphereFamily h t :=
    funext (embedding_family h t)
  apply IsDiffImmersionAt.of_comp ((family_slice_smooth h t).mdifferentiable (by simp) z)
    (embedding.contMDiff.mdifferentiable (by simp) (family h (t, z)))
  simpa only [Function.comp_def, he] using hm

theorem family_injective_off_event (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (hne : t ≠ 0) :
    Injective (fun z => family h (t, z)) :=
  fun _ _ he => h.injective_off_event t ht hne ((family_eq_iff h t _ _).mp he)

theorem family_double_point : family h (0, h.first) = family h (0, h.second) :=
  (family_eq_iff h 0 _ _).mpr h.double_point

theorem family_only_double_pair (x y : Circle) (hne : x ≠ y)
    (he : family h (0, x) = family h (0, y)) :
    (x = h.first ∧ y = h.second) ∨ (x = h.second ∧ y = h.first) :=
  h.only_double_pair x y hne ((family_eq_iff h 0 x y).mp he)

/-- Actual ambient derivatives transport through the proved linear endpoint. -/
theorem motion_hasDerivAt {c : ℝ → SphereChart.S3} {v : E4} {t : ℝ}
    (hc : HasDerivAt (fun s => (c s : E4)) v t) :
    HasDerivAt (fun s => ((motion h).final (c s) : E4)) (ambientEndpoint h v) t := by
  have hd := (ambientEndpoint h).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t hc
  simpa only [motion_final_coe, Function.comp_def, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] using! hd

/-- One actual linear differential at the common event transports all four vectors. -/
def eventDifferential : E4 →L[ℝ] R3 :=
  (fderiv ℝ (ambientCoordinates northPole) (sphereFamily h 0 h.first : E4)).comp
    (ambientEndpoint h).toContinuousLinearEquiv.toContinuousLinearMap

def firstTangent : R3 := eventDifferential h h.firstTangent
def secondTangent : R3 := eventDifferential h h.secondTangent
def firstVelocity : R3 := eventDifferential h h.firstVelocity
def secondVelocity : R3 := eventDifferential h h.secondVelocity

theorem firstTangent_deriv :
    HasDerivAt (fun s => family h (0, h.firstCurve s)) (firstTangent h) 0 := by
  have hd := motion_hasDerivAt h h.firstTangent_deriv
  have hc := hasDerivAt_coordinates northPole
    (sphereFamily_avoids_north h 0 (h.firstCurve 0)) hd
  simpa only [family, sphereFamily, h.firstCurve_zero, firstTangent,
    eventDifferential, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] using! hc

theorem secondTangent_deriv :
    HasDerivAt (fun s => family h (0, h.secondCurve s)) (secondTangent h) 0 := by
  have hd := motion_hasDerivAt h h.secondTangent_deriv
  have hc := hasDerivAt_coordinates northPole
    (sphereFamily_avoids_north h 0 (h.secondCurve 0)) hd
  simpa only [family, sphereFamily, h.secondCurve_zero, ← h.double_point, secondTangent,
    eventDifferential, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] using! hc

theorem firstVelocity_deriv :
    HasDerivAt (fun t => family h (t, h.first)) (firstVelocity h) 0 := by
  exact hasDerivAt_coordinates northPole (sphereFamily_avoids_north h 0 h.first)
    (motion_hasDerivAt h h.firstVelocity_deriv)

theorem secondVelocity_deriv :
    HasDerivAt (fun t => family h (t, h.second)) (secondVelocity h) 0 := by
  have hc := hasDerivAt_coordinates northPole (sphereFamily_avoids_north h 0 h.second)
    (motion_hasDerivAt h h.secondVelocity_deriv)
  simpa only [family, sphereFamily, ← h.double_point, secondVelocity,
    eventDifferential, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] using! hc

theorem relativeVelocity_deriv :
    HasDerivAt (fun t => family h (t, h.first) - family h (t, h.second))
      (firstVelocity h - secondVelocity h) 0 :=
  (firstVelocity_deriv h).sub (secondVelocity_deriv h)

private theorem recover_firstTangent :
    fderiv ℝ (ambientMap northPole) (family h (0, h.first)) (firstTangent h) =
      ambientEndpoint h h.firstTangent := by
  have hc := ambientMap_fderiv_coordinates northPole
    (sphereFamily_avoids_north h 0 (h.firstCurve 0)) (motion_hasDerivAt h h.firstTangent_deriv)
  simpa only [family, sphereFamily, h.firstCurve_zero, firstTangent,
    eventDifferential, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] using! hc

private theorem recover_secondTangent :
    fderiv ℝ (ambientMap northPole) (family h (0, h.first)) (secondTangent h) =
      ambientEndpoint h h.secondTangent := by
  have hc := ambientMap_fderiv_coordinates northPole
    (sphereFamily_avoids_north h 0 (h.secondCurve 0)) (motion_hasDerivAt h h.secondTangent_deriv)
  simpa only [family, sphereFamily, h.secondCurve_zero, ← h.double_point, secondTangent,
    eventDifferential, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] using! hc

private theorem recover_firstVelocity :
    fderiv ℝ (ambientMap northPole) (family h (0, h.first)) (firstVelocity h) =
      ambientEndpoint h h.firstVelocity := by
  have hc := ambientMap_fderiv_coordinates northPole (sphereFamily_avoids_north h 0 h.first)
    (motion_hasDerivAt h h.firstVelocity_deriv)
  simpa only [family, sphereFamily, firstVelocity, eventDifferential,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] using! hc

private theorem recover_secondVelocity :
    fderiv ℝ (ambientMap northPole) (family h (0, h.first)) (secondVelocity h) =
      ambientEndpoint h h.secondVelocity := by
  have hc := ambientMap_fderiv_coordinates northPole
    (sphereFamily_avoids_north h 0 h.second) (motion_hasDerivAt h h.secondVelocity_deriv)
  simpa only [family, sphereFamily, ← h.double_point, secondVelocity,
    eventDifferential, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] using! hc

/-- Independence of the original actual event vectors survives in the fixed chart. -/
theorem transverse : LinearIndependent ℝ
    ![firstTangent h, secondTangent h, firstVelocity h - secondVelocity h] := by
  apply LinearIndependent.of_comp
    (fderiv ℝ (ambientMap northPole) (family h (0, h.first))).toLinearMap
  have ho := h.transverse.map' (ambientEndpoint h).toLinearEquiv.toLinearMap
    (LinearMap.ker_eq_bot.mpr (ambientEndpoint h).injective)
  convert ho using 1
  ext i
  fin_cases i <;> simp [recover_firstTangent, recover_secondTangent,
    recover_firstVelocity, recover_secondVelocity]

/-- Test-curve parameters are eliminated using the actual one-dimensional circle tangent. -/
theorem angular_transverse : LinearIndependent ℝ
    ![CircleTangentComparison.angularVelocity (fun z => family h (0, z)) h.first,
      CircleTangentComparison.angularVelocity (fun z => family h (0, z)) h.second,
      firstVelocity h - secondVelocity h] := by
  have hv : firstTangent h ≠ 0 := by simpa using (transverse h).ne_zero 0
  have hw : secondTangent h ≠ 0 := by simpa using (transverse h).ne_zero 1
  obtain ⟨a, ha, hva⟩ := CircleTangentComparison.exists_test_curve_scale
    (family_slice_smooth h 0) h.firstCurve_smooth (firstTangent_deriv h) hv
  obtain ⟨b, hb, hwb⟩ := CircleTangentComparison.exists_test_curve_scale
    (family_slice_smooth h 0) h.secondCurve_smooth (secondTangent_deriv h) hw
  rw [h.firstCurve_zero] at hva
  rw [h.secondCurve_zero] at hwb
  apply (LinearIndependent.units_smul_iff _ ![Units.mk0 a ha, Units.mk0 b hb, 1]).mp
  convert transverse h using 1
  ext i
  fin_cases i <;> simp [hva, hwb, Units.smul_def]

private theorem source_avoids (z : Circle) : (move (motion h) K) z ≠ northPole := by
  change (motion h).final (K z) ≠ northPole
  simpa only [sphereFamily, h.source] using sphereFamily_avoids_north h (-1) z

private theorem target_avoids (z : Circle) : (move (motion h) L) z ≠ northPole := by
  change (motion h).final (L z) ≠ northPole
  simpa only [sphereFamily, h.target] using sphereFamily_avoids_north h 1 z

/-- The actual first endpoint embedding in canonical coordinate three-space. -/
def endpointSource : ChartRepresentatives.SpaceRepresentative :=
  ChartRepresentatives.chartRepresentative (move (motion h) K) (source_avoids h)

/-- The actual last endpoint embedding in canonical coordinate three-space. -/
def endpointTarget : ChartRepresentatives.SpaceRepresentative :=
  ChartRepresentatives.chartRepresentative (move (motion h) L) (target_avoids h)

theorem family_source (z : Circle) : family h (-1, z) = endpointSource h z := by
  change SphereChart.coordinates northPole ((motion h).final (h.family (-1) z)) = _
  rw [h.source]
  rfl

theorem family_target (z : Circle) : family h (1, z) = endpointTarget h z := by
  change SphereChart.coordinates northPole ((motion h).final (h.family 1 z)) = _
  rw [h.target]
  rfl

theorem realize_endpointSource :
    ChartRepresentatives.realizeSpace (endpointSource h) = move (motion h) K :=
  ChartRepresentatives.realizeSpace_chartRepresentative _ _

theorem realize_endpointTarget :
    ChartRepresentatives.realizeSpace (endpointTarget h) = move (motion h) L :=
  ChartRepresentatives.realizeSpace_chartRepresentative _ _

/-- Endpoint knot classes are preserved by the actual chosen sphere motion. -/
theorem ambientEquiv_source : AmbientEquiv K (ChartRepresentatives.realizeSpace (endpointSource h)) := by
  rw [realize_endpointSource]
  exact AmbientEquiv.of_diffeotopy (motion h) (fun _ => rfl)

theorem ambientEquiv_target : AmbientEquiv L (ChartRepresentatives.realizeSpace (endpointTarget h)) := by
  rw [realize_endpointTarget]
  exact AmbientEquiv.of_diffeotopy (motion h) (fun _ => rfl)

@[simp] theorem mk_endpointSource : mk (ChartRepresentatives.realizeSpace (endpointSource h)) = mk K := by
  rw [realize_endpointSource, mk_move]

@[simp] theorem mk_endpointTarget : mk (ChartRepresentatives.realizeSpace (endpointTarget h)) = mk L := by
  rw [realize_endpointTarget, mk_move]

end KnotHolonomy.Unknotting.DiagramEquivalence.FixedChartCrossing


