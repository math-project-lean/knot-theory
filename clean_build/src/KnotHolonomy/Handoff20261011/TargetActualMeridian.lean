import KnotHolonomy.Family.KnotExteriorPolarCoordinates
import Mathlib.Tactic.LinearCombination
import KnotHolonomy.Handoff20261011.TargetPositivePushOffOrientation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Order.IntermediateValue
import KnotHolonomy.Handoff20261011.TargetCanonicalMeridian
import KnotHolonomy.Unknotting.DiagramEquivalence.ChartDiffeotopy
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization

/-!
# Actual movie meridian transport: native local tube coordinates

This module keeps the previously accepted endpoint-reflection comparison frozen.
It prepares the actual source movie comparison by applying the target's genuine
native tubular inverse to the actual image of a source normal fiber. An equality
of knot images alone is not a canonical positive-meridian identification.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace KnotHolonomy.Handoff20261011.TargetActualMeridian
open KnotHolonomy.Unknotting KnotHolonomy.Family
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood KnotTubeOrientation
open TargetCanonicalMeridian

/-- Coordinates of the actual mapped source fiber in the unchanged endpoint native tube. -/
def mappedFiberCoordinates (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3,𝓡 3⟯ KnotType.S3) (s : Circle) (v : E2) : Circle × E2 :=
  (tubularHomeomorph L).symm (e (tubeMap K (s, v)))

/-- The actual core maps to the native zero section; the source clock is retained explicitly. -/
theorem mappedFiberCoordinates_zero (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3,𝓡 3⟯ KnotType.S3) (s s' : Circle)
    (hcore : e (K s) = L s') : mappedFiberCoordinates K L e s 0 = (s', 0) := by
  unfold mappedFiberCoordinates
  rw [tubeMap_zero, hcore, ← tubeMap_zero L s']
  change (tubularHomeomorph L).symm ((tubularHomeomorph L) (s', 0)) = (s', 0)
  apply (tubularHomeomorph L).left_inv
  change ‖(0 : E2)‖ < tubeRadius L
  simpa using tubeRadius_pos L

/-- Actual continuity and the native tube image supply a small closed source fiber disk.
No radius-comparison or endpoint-peripheral certificate is assumed. -/
theorem exists_mapped_fiber_radius (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3,𝓡 3⟯ KnotType.S3) (s s' : Circle)
    (hcore : e (K s) = L s') :
    ∃ r : ℝ, 0 < r ∧ r ≤ tubeRadius K ∧
      ∀ v : E2, ‖v‖ ≤ r → e (tubeMap K (s, v)) ∈ (tubeImageOpen L : Set KnotType.S3) := by
  let f : E2 → KnotType.S3 := fun v => e (tubeMap K (s, v))
  have hf : Continuous f := e.contMDiff.continuous.comp
    ((tubeMap_contMDiff K).continuous.comp (continuous_const.prodMk continuous_id))
  have hzero : f 0 ∈ (tubeImageOpen L : Set KnotType.S3) := by
    change e (tubeMap K (s, 0)) ∈ _
    rw [tubeMap_zero, hcore]
    exact knotImage_subset_tubeImage L ⟨s', rfl⟩
  have hopen : IsOpen (f ⁻¹' (tubeImageOpen L : Set KnotType.S3)) :=
    (tubeImageOpen L).isOpen.preimage hf
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  refine ⟨min (ε / 2) (tubeRadius K), lt_min (half_pos hε) (tubeRadius_pos K), min_le_right _ _, ?_⟩
  intro v hv
  apply hball
  change dist v 0 < ε
  rw [dist_zero_right]
  exact lt_of_le_of_lt (hv.trans (min_le_left _ _)) (half_lt_self hε)

/-- Knot image equality gives actual complement membership of every nonzero source tube vector. -/
theorem mapped_fiber_not_mem_knotImage (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3,𝓡 3⟯ KnotType.S3)
    (hImage : e '' Set.range K = Set.range L) (s : Circle) (v : E2)
    (hv : v ≠ 0) (hvr : ‖v‖ ≤ tubeRadius K) :
    e (tubeMap K (s, v)) ∉ Set.range L := by
  have hs := tubeMap_not_mem_knotImage_of_nonzero K s v hv hvr
  intro h
  rw [← hImage] at h
  rcases h with ⟨x, hx, he⟩
  exact hs ((e.injective he) ▸ hx)

/-- The native inverse's actual transverse vector cannot vanish on the actual mapped punctured disk. -/
theorem mappedFiberCoordinates_normal_ne_zero (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3,𝓡 3⟯ KnotType.S3)
    (hImage : e '' Set.range K = Set.range L) (s : Circle) (v : E2)
    (hv : v ≠ 0) (hvr : ‖v‖ ≤ tubeRadius K)
    (hin : e (tubeMap K (s, v)) ∈ (tubeImageOpen L : Set KnotType.S3)) :
    (mappedFiberCoordinates K L e s v).2 ≠ 0 := by
  intro hzero
  have hright := (tubularHomeomorph L).right_inv hin
  change tubeMap L (mappedFiberCoordinates K L e s v) = e (tubeMap K (s, v)) at hright
  have hp : mappedFiberCoordinates K L e s v = ((mappedFiberCoordinates K L e s v).1, 0) :=
    Prod.ext rfl hzero
  rw [hp, tubeMap_zero] at hright
  exact mapped_fiber_not_mem_knotImage K L e hImage s v hv hvr
    ⟨(mappedFiberCoordinates K L e s v).1, hright⟩

end KnotHolonomy.Handoff20261011.TargetActualMeridian
namespace KnotHolonomy.Handoff20261011.TargetActualMeridian
open KnotHolonomy.Unknotting KnotHolonomy.Family
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood KnotTubeOrientation

/-- The actual endpoint native transverse-coordinate function of the actual mapped source fiber. -/
def mappedTransverseCoordinates (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3,𝓡 3⟯ KnotType.S3) (s : Circle) (v : E2) : E2 :=
  (mappedFiberCoordinates K L e s v).2

@[simp] theorem mappedTransverseCoordinates_zero (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3,𝓡 3⟯ KnotType.S3) (s s' : Circle)
    (hcore : e (K s) = L s') : mappedTransverseCoordinates K L e s 0 = 0 :=
  congrArg Prod.snd (mappedFiberCoordinates_zero K L e s s' hcore)

/-- The actual inverse coordinates are genuinely smooth wherever the actual image lies in the native open tube. -/
theorem mappedFiberCoordinates_contMDiffAt_of_mem (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3,𝓡 3⟯ KnotType.S3) (s : Circle) (v : E2)
    (hin : e (tubeMap K (s, v)) ∈ (tubeImageOpen L : Set KnotType.S3)) :
    ContMDiffAt 𝓘(ℝ, E2) sourceModel ∞ (mappedFiberCoordinates K L e s) v := by
  have hi : ContMDiffAt (𝓡 3) sourceModel ∞ (tubularHomeomorph L).symm
      (e (tubeMap K (s, v))) :=
    (tubularHomeomorph_contMDiffOn_symm L _ hin).contMDiffAt
      ((tubularHomeomorph L).open_target.mem_nhds hin)
  exact hi.comp v (e.contMDiff.contMDiffAt.comp v
    ((tubeMap_contMDiff K).contMDiffAt.comp v
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt))

/-- Native inverse smoothness supplies the ordinary Euclidean transverse derivative at the actual core. -/
theorem mappedTransverseCoordinates_contDiffAt_zero (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3,𝓡 3⟯ KnotType.S3) (s s' : Circle)
    (hcore : e (K s) = L s') :
    ContDiffAt ℝ ∞ (mappedTransverseCoordinates K L e s) 0 := by
  have hin : e (tubeMap K (s, 0)) ∈ (tubeImageOpen L : Set KnotType.S3) := by
    rw [tubeMap_zero, hcore]
    exact knotImage_subset_tubeImage L ⟨s', rfl⟩
  have hsnd : ContMDiffAt sourceModel 𝓘(ℝ, E2) ∞ (@Prod.snd Circle E2)
      (mappedFiberCoordinates K L e s 0) := contMDiffAt_snd
  have h := hsnd.comp 0
    (mappedFiberCoordinates_contMDiffAt_of_mem K L e s 0 hin)
  exact h.contDiffAt

/-- The literal derivative of the actual mapped transverse coordinate function, not an orientation certificate. -/
def mappedTransverseDerivative (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3,𝓡 3⟯ KnotType.S3) (s : Circle) : E2 →L[ℝ] E2 :=
  fderiv ℝ (mappedTransverseCoordinates K L e s) 0

/-- Actual smoothness produces HasFDerivAt for that same literal operator. -/
theorem mappedTransverseCoordinates_hasFDerivAt_zero (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3,𝓡 3⟯ KnotType.S3) (s s' : Circle)
    (hcore : e (K s) = L s') :
    HasFDerivAt (mappedTransverseCoordinates K L e s) (mappedTransverseDerivative K L e s) 0 :=
  ((mappedTransverseCoordinates_contDiffAt_zero K L e s s' hcore).differentiableAt (by simp)).hasFDerivAt

end KnotHolonomy.Handoff20261011.TargetActualMeridian
namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.Movie
open KnotHolonomy.Unknotting
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family
open KnotHolonomy.Geometry
open TargetConvention

/-- The native sphere extension of the actual compact Euclidean movie, in the positive chart. -/
def positiveChartDiffeotopy (Φ : TauCeti.Diffeotopy 𝓘(ℝ, SphereChart.R3) ∞ SphereChart.R3)
    (K : Set SphereChart.R3) (hK : IsCompact K)
    (hfix : ∀ (t : unitInterval) (y : SphereChart.R3), y ∉ K → Φ (t, y) = y) :
    TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3 :=
  TauCeti.Diffeotopy.transDiffeomorph OrientedSphereTransport.sphereTransport
    (chartDiffeotopy SphereChart.northPole Φ K hK hfix)

/-- Every actual sphere slice acts by the literal positive-chart embedding of the Euclidean slice. -/
theorem positiveChartDiffeotopy_apply_embedding
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, SphereChart.R3) ∞ SphereChart.R3)
    (K : Set SphereChart.R3) (hK : IsCompact K)
    (hfix : ∀ (t : unitInterval) (y : SphereChart.R3), y ∉ K → Φ (t, y) = y)
    (t : unitInterval) (x : SphereChart.R3) :
    positiveChartDiffeotopy Φ K hK hfix (t, OrientedSphereChart.embedding x) =
      OrientedSphereChart.embedding (Φ (t, x)) := by
  change OrientedSphereTransport.sphereTransport
      (chartDiffeotopy SphereChart.northPole Φ K hK hfix
        (t, OrientedSphereTransport.sphereTransport.symm (OrientedSphereChart.embedding x))) = _
  rw [← OrientedSphereTransport.sphereTransport_frozenEmbedding x,
    OrientedSphereTransport.sphereTransport.symm_apply_apply]
  change OrientedSphereTransport.sphereTransport
    (chartDiffeotopy SphereChart.northPole Φ K hK hfix
      (t, SphereChart.embeddingAt SphereChart.northPole x)) = _
  rw [chartDiffeotopy_apply_embedding]
  exact OrientedSphereTransport.sphereTransport_frozenEmbedding (Φ (t, x))

/-- The final actual sphere diffeomorphism retains the whole-source Euclidean endpoint equation. -/
theorem positiveChartDiffeotopy_final_embedding
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, SphereChart.R3) ∞ SphereChart.R3)
    (K : Set SphereChart.R3) (hK : IsCompact K)
    (hfix : ∀ (t : unitInterval) (y : SphereChart.R3), y ∉ K → Φ (t, y) = y)
    (x : SphereChart.R3) :
    (positiveChartDiffeotopy Φ K hK hfix).final (OrientedSphereChart.embedding x) =
      OrientedSphereChart.embedding (Φ.final x) := by
  exact positiveChartDiffeotopy_apply_embedding Φ K hK hfix 1 x


end KnotHolonomy.Handoff20261011.TargetActualMeridian.Movie

namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.Movie
open KnotHolonomy.Unknotting KnotHolonomy.Family KnotHolonomy.Geometry
open TargetConvention

/-- Choose the actual Euclidean whole movie before any sphere extension. -/
def actualSpaceMovie (m : ℕ) (hm : 2 ≤ m) :
    TauCeti.Diffeotopy 𝓘(ℝ, SphereChart.R3) ∞ SphereChart.R3 :=
  Classical.choose (DoubleTwistConwayIdentification.exists_compact_actual_to_KL_diffeotopy m hm)

/-- The compact support is from that exact chosen whole movie. -/
def actualSpaceMovieSupport (m : ℕ) (hm : 2 ≤ m) : Set SphereChart.R3 :=
  Classical.choose (Classical.choose_spec
    (DoubleTwistConwayIdentification.exists_compact_actual_to_KL_diffeotopy m hm))

theorem actualSpaceMovieSupport_compact (m : ℕ) (hm : 2 ≤ m) :
    IsCompact (actualSpaceMovieSupport m hm) :=
  (Classical.choose_spec (Classical.choose_spec
    (DoubleTwistConwayIdentification.exists_compact_actual_to_KL_diffeotopy m hm))).1

theorem actualSpaceMovie_fixed_off_support (m : ℕ) (hm : 2 ≤ m)
    (t : unitInterval) (y : SphereChart.R3) (hy : y ∉ actualSpaceMovieSupport m hm) :
    actualSpaceMovie m hm (t, y) = y :=
  (Classical.choose_spec (Classical.choose_spec
    (DoubleTwistConwayIdentification.exists_compact_actual_to_KL_diffeotopy m hm))).2.1 t y hy

/-- The exact constructed clock survives in the chosen Euclidean movie endpoint. -/
theorem actualSpaceMovie_final_pointwise (m : ℕ) (hm : 2 ≤ m) (z : Circle) :
    (actualSpaceMovie m hm).final (DoubleTwistCurve.circleCurve m z) =
      KnotHolonomy.Topology.SignedConwayTwoBox.standardCircle .kauffmanLambropoulou m m
        .positive .negative (TwoBoxSourceClock.sourceDiffeomorph m z) :=
  (Classical.choose_spec (Classical.choose_spec
    (DoubleTwistConwayIdentification.exists_compact_actual_to_KL_diffeotopy m hm))).2.2 z

/-- Use the exact chosen Euclidean movie for the actual sphere extension. -/
def actualChartSphereMovie (m : ℕ) (hm : 2 ≤ m) :
    TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3 :=
  positiveChartDiffeotopy (actualSpaceMovie m hm) (actualSpaceMovieSupport m hm)
    (actualSpaceMovieSupport_compact m hm) (actualSpaceMovie_fixed_off_support m hm)

/-- The sphere action remains explicitly linked to the same chosen Euclidean action. -/
theorem actualChartSphereMovie_apply_embedding (m : ℕ) (hm : 2 ≤ m)
    (t : unitInterval) (x : SphereChart.R3) :
    actualChartSphereMovie m hm (t, OrientedSphereChart.embedding x) =
      OrientedSphereChart.embedding (actualSpaceMovie m hm (t, x)) :=
  positiveChartDiffeotopy_apply_embedding _ _ _ _ t x

/-- The actual source clock remains in the explicit whole-sphere pointwise endpoint. -/
theorem actualChartSphereMovie_final_pointwise (m : ℕ) (hm : 2 ≤ m) (z : Circle) :
    (actualChartSphereMovie m hm).final (OrientedDoubleTwistEmbedding.actualRepresentative m z) =
      sourceEndpointRepresentative m (TwoBoxSourceClock.sourceDiffeomorph m z) := by
  rw [OrientedDoubleTwistEmbedding.actualRepresentative_apply]
  change actualChartSphereMovie m hm (1, OrientedSphereChart.embedding (DoubleTwistCurve.circleCurve m z)) = _
  rw [actualChartSphereMovie_apply_embedding]
  change OrientedSphereChart.embedding ((actualSpaceMovie m hm).final (DoubleTwistCurve.circleCurve m z)) = _
  rw [actualSpaceMovie_final_pointwise]
  rfl

/-- The explicit sphere movie supplies the exact native complement-image transport. -/
theorem actualChartSphereMovie_final_image (m : ℕ) (hm : 2 ≤ m) :
    (actualChartSphereMovie m hm).final '' Set.range (OrientedDoubleTwistEmbedding.actualRepresentative m) =
      Set.range (sourceEndpointRepresentative m) := by
  ext p
  constructor
  · rintro ⟨q, ⟨z, rfl⟩, rfl⟩
    exact ⟨TwoBoxSourceClock.sourceDiffeomorph m z,
      (actualChartSphereMovie_final_pointwise m hm z).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨OrientedDoubleTwistEmbedding.actualRepresentative m
      ((TwoBoxSourceClock.sourceDiffeomorph m).symm z), ⟨_, rfl⟩, ?_⟩
    rw [actualChartSphereMovie_final_pointwise,
      (TwoBoxSourceClock.sourceDiffeomorph m).apply_symm_apply]

/-- The exact chosen sphere differential retains the source-clock differential. -/
theorem actualChartSphereMovie_final_mfderiv (m : ℕ) (hm : 2 ≤ m) (z : Circle) :
    (mfderiv (𝓡 3) (𝓡 3) (actualChartSphereMovie m hm).final
      (OrientedDoubleTwistEmbedding.actualRepresentative m z)).comp
        (mfderiv (𝓡 1) (𝓡 3) (OrientedDoubleTwistEmbedding.actualRepresentative m) z) =
    (mfderiv (𝓡 1) (𝓡 3) (sourceEndpointRepresentative m)
      (TwoBoxSourceClock.sourceDiffeomorph m z)).comp
        (mfderiv (𝓡 1) (𝓡 1) (TwoBoxSourceClock.sourceDiffeomorph m) z) := by
  have hfun : (actualChartSphereMovie m hm).final ∘ OrientedDoubleTwistEmbedding.actualRepresentative m =
      sourceEndpointRepresentative m ∘ TwoBoxSourceClock.sourceDiffeomorph m := by
    funext w
    exact actualChartSphereMovie_final_pointwise m hm w
  have h := mfderiv_congr (I := 𝓡 1) (I' := 𝓡 3) (x := z) hfun
  rw [mfderiv_comp z ((actualChartSphereMovie m hm).final.mdifferentiable (by simp) _)
      (((OrientedDoubleTwistEmbedding.actualRepresentative m).contMDiff z).mdifferentiableAt (by simp)),
    mfderiv_comp z (((sourceEndpointRepresentative m).contMDiff _).mdifferentiableAt (by simp))
      ((TwoBoxSourceClock.sourceDiffeomorph m).mdifferentiable (by simp) z)] at h
  exact h
end KnotHolonomy.Handoff20261011.TargetActualMeridian.Movie

namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.Clock
open KnotHolonomy.Family.TwoBoxSourceClock
open KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

@[simp] theorem sourceDiffeomorph_one (m : ℕ) : sourceDiffeomorph m 1 = 1 := by
  simpa [angleClock] using sourceDiffeomorph_exp m 0

theorem sourceDiffeomorph_angularScale_exp (m : ℕ) (θ : ℝ) :
    angularScale (sourceDiffeomorph m) (Circle.exp θ) = deriv (angleClock m) θ := by
  let σ := sourceDiffeomorph m
  let z := Circle.exp θ
  let a := angularScale σ z
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun x : Circle => (x : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  have hdir : mvfderiv (𝓡 1) (fun x : Circle => (x : ℂ)) (σ z)
      (angularDirection (σ z)) = (σ z : ℂ) * Complex.I :=
    (deriv_comp_angularCurve hcoe (σ z)).symm.trans
      (angularCurve_coe_hasDerivAt (σ z)).deriv
  have hnative : deriv (fun t : ℝ => (σ (z * Circle.exp t) : ℂ)) 0 =
      a • ((σ z : ℂ) * Complex.I) := by
    have h := deriv_comp_angularCurve (hcoe.comp σ.contMDiff) z
    rw [mvfderiv_comp z (hcoe.mdifferentiable (by simp) (σ z))
      (σ.mdifferentiable (by simp) z), ContinuousLinearMap.comp_apply,
      mfderiv_angularDirection, map_smul, hdir] at h
    simpa [Function.comp_def, angularCurve, a] using h
  have hangle : HasDerivAt (fun t : ℝ => angleClock m (θ + t))
      (deriv (angleClock m) θ) 0 := by
    have hbase : HasDerivAt (angleClock m) (deriv (angleClock m) θ) (θ + 0) := by
      simpa only [add_zero, (angleClock_hasDerivAt m θ).deriv] using angleClock_hasDerivAt m θ
    convert! hbase.comp 0 ((hasDerivAt_id 0).const_add θ) using 1 <;> first | rfl | simp
  have hreal : HasDerivAt (fun t : ℝ => (angleClock m (θ + t) : ℂ))
      ((deriv (angleClock m) θ : ℝ) : ℂ) 0 := by
    have hbase : HasFDerivAt (⇑Complex.ofRealCLM) Complex.ofRealCLM (angleClock m (θ + 0)) := by
      simpa only [add_zero] using Complex.ofRealCLM.hasFDerivAt (x := angleClock m θ)
    convert! hbase.comp_hasDerivAt 0 hangle using 1 <;> simp
  have hexp := (hreal.mul_const Complex.I).cexp
  have heq : (fun t : ℝ => (σ (z * Circle.exp t) : ℂ)) =
      (fun t : ℝ => Complex.exp ((angleClock m (θ + t) : ℂ) * Complex.I)) := by
    funext t
    dsimp [σ, z]
    rw [← Circle.exp_add, sourceDiffeomorph_exp, Circle.coe_exp]
  have hcomputed : deriv (fun t : ℝ => (σ (z * Circle.exp t) : ℂ)) 0 =
      deriv (angleClock m) θ • ((σ z : ℂ) * Complex.I) := by
    rw [heq, hexp.deriv]
    simp [σ, z, sourceDiffeomorph_exp, Circle.coe_exp, mul_assoc, mul_comm, mul_left_comm]
  have he : a • ((σ z : ℂ) * Complex.I) =
      deriv (angleClock m) θ • ((σ z : ℂ) * Complex.I) := hnative.symm.trans hcomputed
  exact (smul_left_injective ℝ (mul_ne_zero (Circle.coe_ne_zero (σ z)) Complex.I_ne_zero)) he

theorem sourceDiffeomorph_angularScale_pos (m : ℕ) (z : Circle) :
    0 < angularScale (sourceDiffeomorph m) z := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  rw [sourceDiffeomorph_angularScale_exp]
  exact angleClock_deriv_pos m θ

theorem sourceDiffeomorph_exists_positive_angularFactor (m : ℕ) (z : Circle) :
    ∃ a : ℝ, 0 < a ∧
      mfderiv (𝓡 1) (𝓡 1) (sourceDiffeomorph m) z (angularDirection z) =
        a • angularDirection (sourceDiffeomorph m z) :=
  ⟨angularScale (sourceDiffeomorph m) z, sourceDiffeomorph_angularScale_pos m z,
    mfderiv_angularDirection (sourceDiffeomorph m) z⟩

end KnotHolonomy.Handoff20261011.TargetActualMeridian.Clock
namespace KnotHolonomy.Handoff20261011.TargetActualMeridian
open KnotHolonomy.Unknotting KnotHolonomy.Family
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood KnotTubeOrientation
open TargetConvention KnotExteriorPeripheralLoops KnotExterior
open KnotHolonomy.Topology.CircleFundamentalGroup
open Movie Clock
open TargetCanonicalMeridian TargetCanonicalMeridian.Annular

/-- Fix the final map of the exact native compact Euclidean movie's sphere extension. -/
def actualEndpointSphereDiffeomorph (m : ℕ) (hm : 2 ≤ m) : KnotType.S3 ≃ₘ⟮𝓡 3,𝓡 3⟯ KnotType.S3 :=
  (actualChartSphereMovie m hm).final

/-- The concrete map retains the actual source clock pointwise. -/
theorem actualEndpointSphereDiffeomorph_pointwise (m : ℕ) (hm : 2 ≤ m) (z : Circle) :
    actualEndpointSphereDiffeomorph m hm (OrientedDoubleTwistEmbedding.actualRepresentative m z) =
      sourceEndpointRepresentative m (TwoBoxSourceClock.sourceDiffeomorph m z) :=
  actualChartSphereMovie_final_pointwise m hm z

/-- The actual angular clock fixes the source of the existing canonical meridian. -/
@[simp] theorem actualEndpointSphereDiffeomorph_core_one (m : ℕ) (hm : 2 ≤ m) :
    actualEndpointSphereDiffeomorph m hm (OrientedDoubleTwistEmbedding.actualRepresentative m 1) =
      sourceEndpointRepresentative m 1 := by
  rw [actualEndpointSphereDiffeomorph_pointwise, sourceDiffeomorph_one]

/-- The explicit native movie, rather than an image-only AmbientEquiv choice, induces this complement map. -/
def actualEndpointComplementDiffeomorph (m : ℕ) (hm : 2 ≤ m) :
    KnotComplement.Complement (OrientedDoubleTwistEmbedding.actualRepresentative m) ≃ₘ⟮𝓡 3,𝓡 3⟯
      KnotComplement.Complement (sourceEndpointRepresentative m) :=
  KnotComplement.complementDiffeomorph (actualEndpointSphereDiffeomorph m hm)
    (actualChartSphereMovie_final_image m hm)

/-- A small actual disk radius supplied by continuity at this exact mapped core. -/
def actualMappedFiberRadius (m : ℕ) (hm : 2 ≤ m) : ℝ :=
  Classical.choose (exists_mapped_fiber_radius (OrientedDoubleTwistEmbedding.actualRepresentative m)
    (sourceEndpointRepresentative m) (actualEndpointSphereDiffeomorph m hm) 1 1
      (actualEndpointSphereDiffeomorph_core_one m hm))

theorem actualMappedFiberRadius_pos (m : ℕ) (hm : 2 ≤ m) : 0 < actualMappedFiberRadius m hm :=
  (Classical.choose_spec (exists_mapped_fiber_radius (OrientedDoubleTwistEmbedding.actualRepresentative m)
    (sourceEndpointRepresentative m) (actualEndpointSphereDiffeomorph m hm) 1 1
      (actualEndpointSphereDiffeomorph_core_one m hm))).1

theorem actualMappedFiberRadius_le_source (m : ℕ) (hm : 2 ≤ m) :
    actualMappedFiberRadius m hm ≤ tubeRadius (OrientedDoubleTwistEmbedding.actualRepresentative m) :=
  (Classical.choose_spec (exists_mapped_fiber_radius (OrientedDoubleTwistEmbedding.actualRepresentative m)
    (sourceEndpointRepresentative m) (actualEndpointSphereDiffeomorph m hm) 1 1
      (actualEndpointSphereDiffeomorph_core_one m hm))).2.1

theorem actualMappedFiber_mem_endpoint_tube (m : ℕ) (hm : 2 ≤ m) (v : E2)
    (hv : ‖v‖ ≤ actualMappedFiberRadius m hm) :
    actualEndpointSphereDiffeomorph m hm
      (tubeMap (OrientedDoubleTwistEmbedding.actualRepresentative m) (1, v)) ∈
        (tubeImageOpen (sourceEndpointRepresentative m) : Set KnotType.S3) :=
  (Classical.choose_spec (exists_mapped_fiber_radius (OrientedDoubleTwistEmbedding.actualRepresentative m)
    (sourceEndpointRepresentative m) (actualEndpointSphereDiffeomorph m hm) 1 1
      (actualEndpointSphereDiffeomorph_core_one m hm))).2.2 v hv

/-- Actual transverse function at the literal fixed source core of the explicit movie. -/
def actualTransverseCoordinates (m : ℕ) (hm : 2 ≤ m) : E2 → E2 :=
  mappedTransverseCoordinates (OrientedDoubleTwistEmbedding.actualRepresentative m)
    (sourceEndpointRepresentative m) (actualEndpointSphereDiffeomorph m hm) 1

@[simp] theorem actualTransverseCoordinates_zero (m : ℕ) (hm : 2 ≤ m) :
    actualTransverseCoordinates m hm 0 = 0 :=
  mappedTransverseCoordinates_zero _ _ _ 1 1 (actualEndpointSphereDiffeomorph_core_one m hm)

/-- The literal fderiv operator of this same actual transverse map. -/
def actualTransverseDerivative (m : ℕ) (hm : 2 ≤ m) : E2 →L[ℝ] E2 :=
  mappedTransverseDerivative (OrientedDoubleTwistEmbedding.actualRepresentative m)
    (sourceEndpointRepresentative m) (actualEndpointSphereDiffeomorph m hm) 1

theorem actualTransverseCoordinates_hasFDerivAt_zero (m : ℕ) (hm : 2 ≤ m) :
    HasFDerivAt (actualTransverseCoordinates m hm) (actualTransverseDerivative m hm) 0 :=
  mappedTransverseCoordinates_hasFDerivAt_zero _ _ _ 1 1
    (actualEndpointSphereDiffeomorph_core_one m hm)

/-- Every nonzero point in the actual small mapped source disk has a genuine nonzero endpoint transverse coordinate. -/
theorem actualTransverseCoordinates_ne_zero (m : ℕ) (hm : 2 ≤ m) (v : E2)
    (hv : v ≠ 0) (hr : ‖v‖ ≤ actualMappedFiberRadius m hm) :
    actualTransverseCoordinates m hm v ≠ 0 :=
  mappedFiberCoordinates_normal_ne_zero _ _ _ (actualChartSphereMovie_final_image m hm) 1 v hv
    (hr.trans (actualMappedFiberRadius_le_source m hm))
      (actualMappedFiber_mem_endpoint_tube m hm v hr)

/-- The original actual source normal annulus maps by the concrete whole movie into the endpoint complement. -/
def actualMappedSourceAnnulus (m : ℕ) (hm : 2 ≤ m) :
    C(PositiveTubeRadius (OrientedDoubleTwistEmbedding.actualRepresentative m) × Circle,
      KnotComplement.Complement (sourceEndpointRepresentative m)) :=
  ⟨fun p => actualEndpointComplementDiffeomorph m hm
    (normalAnnulusMap (OrientedDoubleTwistEmbedding.actualRepresentative m) 1 p),
   (actualEndpointComplementDiffeomorph m hm).toHomeomorph.continuous.comp
    (normalAnnulusMap (OrientedDoubleTwistEmbedding.actualRepresentative m) 1).continuous⟩

/-- The concrete small radius retains the original actual source native tube radius as its bound. -/
def actualSmallRadiusPoint (m : ℕ) (hm : 2 ≤ m) :
    PositiveTubeRadius (OrientedDoubleTwistEmbedding.actualRepresentative m) :=
  ⟨actualMappedFiberRadius m hm, actualMappedFiberRadius_pos m hm, actualMappedFiberRadius_le_source m hm⟩

/-- Exact actual radial joining path from the mapped native canonical boundary point to the small source-fiber image. -/
def actualSourceRadialJoiningPath (m : ℕ) (hm : 2 ≤ m) :
    Path (actualEndpointComplementDiffeomorph m hm
      (exteriorInclusion (OrientedDoubleTwistEmbedding.actualRepresentative m)
        (boundaryPoint (OrientedDoubleTwistEmbedding.actualRepresentative m))))
      (actualMappedSourceAnnulus m hm (actualSmallRadiusPoint m hm, 1)) :=
  mappedAnnularJoiningPath (actualMappedSourceAnnulus m hm)
    (canonicalTubeRadiusPoint (OrientedDoubleTwistEmbedding.actualRepresentative m))
      (actualSmallRadiusPoint m hm) 1

/-- This actual ordinary source meridian image genuinely shrinks along the supplied radial path.
Identification of the resulting small loop with the endpoint positive meridian remains a separate proof. -/
theorem actualSourceMeridian_smallRadius_homotopic (m : ℕ) (hm : 2 ≤ m) :
    ((complementMeridianLoop (OrientedDoubleTwistEmbedding.actualRepresentative m)).map
      (actualEndpointComplementDiffeomorph m hm).toHomeomorph.continuous).Homotopic
    (((actualSourceRadialJoiningPath m hm).trans
      (annularPositiveLoop (actualMappedSourceAnnulus m hm) (actualSmallRadiusPoint m hm))).trans
      (actualSourceRadialJoiningPath m hm).symm) := by
  exact annularPositiveLoop_radius_homotopic (actualMappedSourceAnnulus m hm)
    (canonicalTubeRadiusPoint (OrientedDoubleTwistEmbedding.actualRepresentative m))
      (actualSmallRadiusPoint m hm)

end KnotHolonomy.Handoff20261011.TargetActualMeridian
namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.EuclideanOrientation

open unitInterval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spatial derivatives of an actual smooth movie are continuous in the closed time interval,
including both boundary times. -/
theorem continuous_spatialDerivative
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, E) ∞ E) (x : E) :
    Continuous (fun t : I => fderiv ℝ (Φ.timeSlice t) x) := by
  apply continuous_iff_continuousAt.2
  intro t
  have h := (Φ.contMDiff.contMDiffAt (x := (t, x))).mfderiv
    (fun t : I => fun y : E => Φ (t, y)) (fun _ : I => x)
    (contMDiffAt_const (n := 0)) (by simp)
  erw [inTangentCoordinates_model_space («I» := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))] at h
  have heq :
      (fun s : I => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : E => Φ (s, y)) x : E →L[ℝ] E)) =
        (fun s : I => fderiv ℝ (Φ.timeSlice s) x) := by
    funext s
    rw [mfderiv_eq_fderiv]
    ext v
    rfl
  have hc := h.continuousAt
  rw [heq] at hc
  exact hc

/-- The spatial derivative of each actual movie slice has nonzero determinant. -/
theorem spatialDerivative_det_ne_zero
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, E) ∞ E) (t : I) (x : E) :
    LinearMap.det (fderiv ℝ (Φ.timeSlice t) x).toLinearMap ≠ 0 := by
  have hf := (Φ.timeSlice t).contDiff.differentiable (by simp)
  have hi := (Φ.timeSlice t).symm.contDiff.differentiable (by simp)
  have hfun : ((Φ.timeSlice t).symm ∘ Φ.timeSlice t) = id := by
    funext y
    exact (Φ.timeSlice t).symm_apply_apply y
  have hcomp :
      (fderiv ℝ (Φ.timeSlice t).symm (Φ.timeSlice t x)).comp
        (fderiv ℝ (Φ.timeSlice t) x) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp x (hi (Φ.timeSlice t x)) (hf x), hfun, fderiv_id]
  have hdet := congrArg (fun L : E →L[ℝ] E => LinearMap.det L.toLinearMap) hcomp
  change LinearMap.det ((fderiv ℝ (Φ.timeSlice t).symm (Φ.timeSlice t x)).toLinearMap.comp
    (fderiv ℝ (Φ.timeSlice t) x).toLinearMap) = LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) at hdet
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  intro hz
  rw [hz, mul_zero] at hdet
  exact zero_ne_one hdet

/-- Every slice of a smooth Euclidean diffeotopy starting at the identity preserves
orientation, measured by the determinant of the actual Fréchet derivative. -/
theorem spatialDerivative_det_pos
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, E) ∞ E) (t : I) (x : E) :
    0 < LinearMap.det (fderiv ℝ (Φ.timeSlice t) x).toLinearMap := by
  let g : I → ℝ := fun s => LinearMap.det (fderiv ℝ (Φ.timeSlice s) x).toLinearMap
  have hg : Continuous g :=
    ContinuousLinearMap.continuous_det.comp (continuous_spatialDerivative Φ x)
  have hzero : g 0 = 1 := by
    change LinearMap.det (fderiv ℝ (Φ.timeSlice 0) x).toLinearMap = 1
    rw [Φ.timeSlice_zero]
    change LinearMap.det (fderiv ℝ id x).toLinearMap = 1
    rw [fderiv_id]
    exact LinearMap.det_id
  have hnonzero : ∀ s, g s ≠ 0 := fun s => spatialDerivative_det_ne_zero Φ s x
  change 0 < g t
  by_contra h
  have ht : g t ≤ 0 := le_of_not_gt h
  obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hg ⟨ht, by simp [hzero]⟩
  exact hnonzero s hs

end KnotHolonomy.Handoff20261011.TargetActualMeridian.EuclideanOrientation




namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.Longitudinal
open Filter
open scoped unitInterval
variable {Y : Type*} [TopologicalSpace Y]

/-- A genuine local real angle, centered at the actual endpoint longitudinal coordinate. -/
def relativeAngle (q : C(Y, Circle)) (a : Circle) (y : Y) : ℝ :=
  Complex.arg ((a⁻¹ * q y : Circle) : ℂ)

/-- A right-semicircle coordinate condition yields continuity of the literal arg lift. -/
theorem relativeAngle_continuous (q : C(Y, Circle)) (a : Circle)
    (hpositive : ∀ y, 0 < (((a⁻¹ * q y : Circle) : ℂ)).re) :
    Continuous (relativeAngle q a) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have hq : Continuous (fun y : Y => ((a⁻¹ * q y : Circle) : ℂ)) := by fun_prop
  have ha : ContinuousAt Complex.arg ((a⁻¹ * q y : Circle) : ℂ) :=
    Complex.continuousAt_arg (Or.inl (hpositive y))
  change ContinuousAt (fun y : Y => Complex.arg ((a⁻¹ * q y : Circle) : ℂ)) y
  exact ContinuousAt.comp' (f := fun y : Y => ((a⁻¹ * q y : Circle) : ℂ))
    (g := Complex.arg) (x := y) ha hq.continuousAt

/-- Explicit ordinary homotopy contracts the small longitudinal coordinate to the fixed endpoint.
The transverse coordinate in the actual tube is left untouched by this supplier. -/
def homotopyToEndpoint (q : C(Y, Circle)) (a : Circle)
    (hpositive : ∀ y, 0 < (((a⁻¹ * q y : Circle) : ℂ)).re) :
    q.Homotopy (ContinuousMap.const Y a) where
  toFun p := a * Circle.exp ((1 - (p.1 : ℝ)) * relativeAngle q a p.2)
  continuous_toFun := continuous_const.mul
    (Circle.exp.continuous.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((relativeAngle_continuous q a hpositive).comp continuous_snd)))
  map_zero_left y := by
    change a * Circle.exp ((1 - (0 : ℝ)) * relativeAngle q a y) = q y
    rw [sub_zero, one_mul]
    change a * Circle.exp (Complex.arg ((a⁻¹ * q y : Circle) : ℂ)) = q y
    rw [Circle.exp_arg, mul_inv_cancel_left]
  map_one_left y := by simp

/-- The small right-semicircle condition follows from actual coordinate continuity at zero. -/
theorem exists_radius_relative_phase_positive
    {V : Type*} [NormedAddCommGroup V] (q : V → Circle) (a : Circle)
    (hq : ContinuousAt q 0) (hzero : q 0 = a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : V, ‖v‖ < ε →
      0 < (((a⁻¹ * q v : Circle) : ℂ)).re := by
  have hrel : ContinuousAt (fun v : V => (((a⁻¹ * q v : Circle) : ℂ)).re) 0 := by
    fun_prop
  have hmem : (((a⁻¹ * q 0 : Circle) : ℂ)).re ∈ Ioi (0 : ℝ) := by
    simp [hzero]
  have hev : ∀ᶠ v in 𝓝 (0 : V), 0 < (((a⁻¹ * q v : Circle) : ℂ)).re :=
    hrel.eventually (isOpen_Ioi.mem_nhds hmem)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  exact ⟨ε, hε, fun v hv => hball (by simpa using hv)⟩

end KnotHolonomy.Handoff20261011.TargetActualMeridian.Longitudinal
namespace KnotHolonomy.Handoff20261011.TargetActualMeridian
open KnotHolonomy.Unknotting KnotHolonomy.Family KnotHolonomy.Geometry
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood KnotTubeOrientation
open TargetConvention Movie

/-- The actual chosen Euclidean final movie preserves orientation without an input certificate. -/
theorem actualSpaceMovie_final_derivative_det_pos (m : ℕ) (hm : 2 ≤ m) (x : SphereChart.R3) :
    0 < LinearMap.det (fderiv ℝ (actualSpaceMovie m hm).final x).toLinearMap :=
  EuclideanOrientation.spatialDerivative_det_pos (actualSpaceMovie m hm) 1 x

/-- The actual longitudinal coordinate of the same mapped source disk. -/
def actualLongitudinalCoordinates (m : ℕ) (hm : 2 ≤ m) (v : E2) : Circle :=
  (mappedFiberCoordinates (OrientedDoubleTwistEmbedding.actualRepresentative m)
    (sourceEndpointRepresentative m) (actualEndpointSphereDiffeomorph m hm) 1 v).1

@[simp] theorem actualLongitudinalCoordinates_zero (m : ℕ) (hm : 2 ≤ m) :
    actualLongitudinalCoordinates m hm 0 = 1 :=
  congrArg Prod.fst (mappedFiberCoordinates_zero _ _ _ 1 1
    (actualEndpointSphereDiffeomorph_core_one m hm))

theorem actualLongitudinalCoordinates_continuousAt_zero (m : ℕ) (hm : 2 ≤ m) :
    ContinuousAt (actualLongitudinalCoordinates m hm) 0 := by
  exact (mappedFiberCoordinates_contMDiffAt_of_mem _ _ _ 1 0
    (actualMappedFiber_mem_endpoint_tube m hm 0 (by simpa using (actualMappedFiberRadius_pos m hm).le))).continuousAt.fst

/-- A native local angle radius is produced from the actual inverse-coordinate continuity. -/
def actualLongitudinalRadius (m : ℕ) (hm : 2 ≤ m) : ℝ :=
  Classical.choose (Longitudinal.exists_radius_relative_phase_positive
    (actualLongitudinalCoordinates m hm) 1
    (actualLongitudinalCoordinates_continuousAt_zero m hm)
    (actualLongitudinalCoordinates_zero m hm))

theorem actualLongitudinalRadius_pos (m : ℕ) (hm : 2 ≤ m) :
    0 < actualLongitudinalRadius m hm :=
  (Classical.choose_spec (Longitudinal.exists_radius_relative_phase_positive
    (actualLongitudinalCoordinates m hm) 1
    (actualLongitudinalCoordinates_continuousAt_zero m hm)
    (actualLongitudinalCoordinates_zero m hm))).1

theorem actualLongitudinalCoordinates_re_pos (m : ℕ) (hm : 2 ≤ m) (v : E2)
    (hv : ‖v‖ < actualLongitudinalRadius m hm) :
    0 < ((actualLongitudinalCoordinates m hm v : Circle) : ℂ).re := by
  have h := (Classical.choose_spec (Longitudinal.exists_radius_relative_phase_positive
    (actualLongitudinalCoordinates m hm) 1
    (actualLongitudinalCoordinates_continuousAt_zero m hm)
    (actualLongitudinalCoordinates_zero m hm))).2 v hv
  simpa using h
end KnotHolonomy.Handoff20261011.TargetActualMeridian
namespace KnotHolonomy.Handoff20261011.TargetActualMeridian
open KnotHolonomy.Unknotting KnotHolonomy.Family
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood KnotTubeOrientation
open TargetConvention TargetCanonicalMeridian

/-- Positive actual source disk radii lying in the produced native mapped-tube neighborhood. -/
abbrev ActualMappedDiskRadius (m : ℕ) (hm : 2 ≤ m) := Set.Ioc (0 : ℝ) (actualMappedFiberRadius m hm)

/-- Literal unit-circle vectors at any chosen actual small radius. -/
def actualDiskCircleVector (m : ℕ) (hm : 2 ≤ m) (r : ActualMappedDiskRadius m hm) (z : Circle) : E2 :=
  (r : ℝ) • KnotBoundaryTorus.circleCoordinates z

theorem actualDiskCircleVector_norm (m : ℕ) (hm : 2 ≤ m) (r : ActualMappedDiskRadius m hm) (z : Circle) :
    ‖actualDiskCircleVector m hm r z‖ = (r : ℝ) := by
  simp [actualDiskCircleVector, norm_smul, Real.norm_of_nonneg r.property.1.le]

theorem actualDiskCircleVector_ne_zero (m : ℕ) (hm : 2 ≤ m) (r : ActualMappedDiskRadius m hm) (z : Circle) :
    actualDiskCircleVector m hm r z ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [actualDiskCircleVector_norm]
  exact ne_of_gt r.property.1

/-- The unchanged native endpoint inverse gives actual continuous coordinates on this small circle. -/
def actualDiskCircleCoordinates (m : ℕ) (hm : 2 ≤ m) (r : ActualMappedDiskRadius m hm) :
    C(Circle, Circle × E2) where
  toFun z := mappedFiberCoordinates (OrientedDoubleTwistEmbedding.actualRepresentative m)
    (sourceEndpointRepresentative m) (actualEndpointSphereDiffeomorph m hm) 1
      (actualDiskCircleVector m hm r z)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hv : Continuous (actualDiskCircleVector m hm r) := by
      unfold actualDiskCircleVector
      exact (continuous_const : Continuous (fun _ : Circle => (r : ℝ))).smul KnotBoundaryTorus.circleCoordinates_contMDiff.continuous
    have hin := actualMappedFiber_mem_endpoint_tube m hm (actualDiskCircleVector m hm r z)
      (by rw [actualDiskCircleVector_norm]; exact r.property.2)
    exact (mappedFiberCoordinates_contMDiffAt_of_mem _ _ _ 1 _ hin).continuousAt.comp hv.continuousAt

/-- Actual transverse coordinates remain nonzero on each produced small source circle. -/
theorem actualDiskCircleCoordinates_normal_ne_zero (m : ℕ) (hm : 2 ≤ m)
    (r : ActualMappedDiskRadius m hm) (z : Circle) : (actualDiskCircleCoordinates m hm r z).2 ≠ 0 :=
  actualTransverseCoordinates_ne_zero m hm _ (actualDiskCircleVector_ne_zero m hm r z)
    (by rw [actualDiskCircleVector_norm]; exact r.property.2)

/-- The actual inverse coordinates satisfy the endpoint's own open native radius bound. -/
theorem actualDiskCircleCoordinates_normal_norm_lt (m : ℕ) (hm : 2 ≤ m)
    (r : ActualMappedDiskRadius m hm) (z : Circle) :
    ‖(actualDiskCircleCoordinates m hm r z).2‖ < tubeRadius (sourceEndpointRepresentative m) := by
  exact (tubularHomeomorph (sourceEndpointRepresentative m)).map_target
    (actualMappedFiber_mem_endpoint_tube m hm (actualDiskCircleVector m hm r z)
      (by rw [actualDiskCircleVector_norm]; exact r.property.2))

/-- Exact reconstruction by the native endpoint tube, retaining both longitudinal and transverse coordinates. -/
theorem actualDiskCircleCoordinates_tubeMap (m : ℕ) (hm : 2 ≤ m)
    (r : ActualMappedDiskRadius m hm) (z : Circle) :
    tubeMap (sourceEndpointRepresentative m) (actualDiskCircleCoordinates m hm r z) =
      actualEndpointSphereDiffeomorph m hm
        (tubeMap (OrientedDoubleTwistEmbedding.actualRepresentative m)
          (1, actualDiskCircleVector m hm r z)) := by
  exact (tubularHomeomorph (sourceEndpointRepresentative m)).right_inv
    (actualMappedFiber_mem_endpoint_tube m hm (actualDiskCircleVector m hm r z)
      (by rw [actualDiskCircleVector_norm]; exact r.property.2))

/-- Every sufficiently small actual source circle has a genuine continuous relative-angle lift. -/
theorem actualDiskCircleCoordinates_longitudinal_re_pos (m : ℕ) (hm : 2 ≤ m)
    (r : ActualMappedDiskRadius m hm) (hr : (r : ℝ) < actualLongitudinalRadius m hm) (z : Circle) :
    0 < (((actualDiskCircleCoordinates m hm r z).1 : Circle) : ℂ).re :=
  actualLongitudinalCoordinates_re_pos m hm _ (by rw [actualDiskCircleVector_norm]; exact hr)

end KnotHolonomy.Handoff20261011.TargetActualMeridian
namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.InverseDerivative
open Manifold
open KnotHolonomy.Unknotting KnotHolonomy.Family
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood KnotTubeOrientation

/-- Full native mapped tube-coordinate map. -/
def fullMappedCoordinates (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ KnotType.S3) (p : Source) : Source :=
  (tubularHomeomorph L).symm (e (tubeMap K p))

/-- Native composition produces local invertibility without a derivative certificate. -/
theorem fullMappedCoordinates_isLocalDiffeomorphAt (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ KnotType.S3) (s s' : Circle)
    (hcore : e (K s) = L s') :
    IsLocalDiffeomorphAt sourceModel sourceModel ∞ (fullMappedCoordinates K L e) (s, (0 : E2)) := by
  have hin : e (tubeMap K (s, 0)) ∈ (tubularDiffeomorph L).symm.source := by
    change e (tubeMap K (s, 0)) ∈ (tubeImageOpen L : Set KnotType.S3)
    rw [tubeMap_zero, hcore]
    exact knotImage_subset_tubeImage L ⟨s', rfl⟩
  have h₀ := (tubeMap_zero_isLocalDiffeomorphAt K s).comp (𝓡 3) KnotType.S3
    (e.isLocalDiffeomorph (tubeMap K (s, 0)))
  have h₁ := h₀.comp sourceModel Source (PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 3) sourceModel ∞ (tubularDiffeomorph L).symm hin)
  exact h₁

/-- The actual full sourceModel derivative, with native inverse supplied by local diffeomorphism. -/
def fullMappedDerivativeEquiv (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ KnotType.S3) (s s' : Circle)
    (hcore : e (K s) = L s') : (E1 × E2) ≃L[ℝ] (E1 × E2) :=
  (fullMappedCoordinates_isLocalDiffeomorphAt K L e s s' hcore).mfderivToContinuousLinearEquiv (by simp)

@[simp] theorem fullMappedDerivativeEquiv_apply (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ KnotType.S3) (s s' : Circle)
    (hcore : e (K s) = L s') (w : E1 × E2) :
    fullMappedDerivativeEquiv K L e s s' hcore w =
      mfderiv sourceModel sourceModel (fullMappedCoordinates K L e) (s, (0 : E2)) w := rfl

/-- Differentiate the literal pointwise image relation along the actual zero section. -/
theorem fullMappedDerivativeEquiv_tangent (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ KnotType.S3)
    (clock : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle)
    (hpoint : ∀ z : Circle, e (K z) = L (clock z)) (s : Circle) (w : E1) :
    fullMappedDerivativeEquiv K L e s (clock s) (hpoint s) (w, 0) =
      (clock.mfderivToContinuousLinearEquiv (by simp) s w, 0) := by
  have hG := (fullMappedCoordinates_isLocalDiffeomorphAt K L e s (clock s) (hpoint s)).mdifferentiableAt (by simp)
  have hzero : (fullMappedCoordinates K L e ∘ (fun z : Circle => (z, (0 : E2)))) =
      (fun z : Circle => (clock z, (0 : E2))) := by
    funext z
    exact mappedFiberCoordinates_zero K L e z (clock z) (hpoint z)
  have hD : (mfderiv (𝓡 1) sourceModel
      (fullMappedCoordinates K L e ∘ (fun z : Circle => (z, (0 : E2)))) s : E1 →L[ℝ] (E1 × E2)) =
      (mfderiv (𝓡 1) sourceModel (fun z : Circle => (clock z, (0 : E2))) s : E1 →L[ℝ] (E1 × E2)) := by
    rw [hzero]
  erw [mfderiv_comp s hG (mdifferentiableAt_id.prodMk mdifferentiableAt_const),
    mfderiv_prod_left,
    mfderiv_prodMk (clock.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) mdifferentiableAt_const,
    mfderiv_const] at hD
  have h := congrArg (fun f : E1 →L[ℝ] (E1 × E2) => f w) hD
  exact h

/-- The normal component of the literal full derivative is the existing ordinary fiber derivative. -/
theorem fullMappedDerivativeEquiv_normalBlock (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ KnotType.S3) (s s' : Circle)
    (hcore : e (K s) = L s') (v : E2) :
    (fullMappedDerivativeEquiv K L e s s' hcore (0, v)).2 =
      mappedTransverseDerivative K L e s v := by
  have hG := (fullMappedCoordinates_isLocalDiffeomorphAt K L e s s' hcore).mdifferentiableAt (by simp)
  have hslice : MDifferentiableAt 𝓘(ℝ, E2) sourceModel
      (fun v : E2 => (s, v)) 0 := mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hfullslice := hG.comp 0 hslice
  have hsnd : MDifferentiableAt sourceModel 𝓘(ℝ, E2) (@Prod.snd Circle E2)
      (fullMappedCoordinates K L e (s, (0 : E2))) := mdifferentiableAt_snd
  have hD := mfderiv_comp 0 hsnd hfullslice
  have hwhole : (@Prod.snd Circle E2) ∘ (fullMappedCoordinates K L e ∘ (fun v : E2 => (s, v))) =
      mappedTransverseCoordinates K L e s := rfl
  rw [hwhole, mfderiv_eq_fderiv, mfderiv_snd, mfderiv_comp 0 hG hslice,
    mfderiv_prod_right] at hD
  have h := congrArg (fun f : E2 →L[ℝ] E2 => f v) hD
  exact h.symm

end KnotHolonomy.Handoff20261011.TargetActualMeridian.InverseDerivative

/-! A normal block of an invertible triangular operator is itself invertible.
Only B, D and tangent preservation are inputs; no finite-dimensionality is used. -/

namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.InverseDerivative.NormalBlock

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def normalBlock (B : (E × F) ≃L[ℝ] (E × F)) : F →L[ℝ] F :=
  (ContinuousLinearMap.snd ℝ E F).comp
    (B.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E F))

@[simp] theorem normalBlock_apply (B : (E × F) ≃L[ℝ] (E × F)) (v : F) :
    normalBlock B v = (B (0, v)).2 := rfl

theorem normalComponent (B : (E × F) ≃L[ℝ] (E × F))
    (D : E ≃L[ℝ] E) (hB : ∀ w : E, B (w, 0) = (D w, 0)) (w : E) (v : F) :
    (B (w, v)).2 = (B (0, v)).2 := by
  have hp : (w, v) = (w, (0 : F)) + ((0 : E), v) := by simp
  rw [hp, map_add, hB]
  simp

theorem inverseTangent (B : (E × F) ≃L[ℝ] (E × F))
    (D : E ≃L[ℝ] E) (hB : ∀ w : E, B (w, 0) = (D w, 0)) (w : E) :
    B.symm (w, 0) = (D.symm w, 0) := by
  calc
    B.symm (w, 0) = B.symm (B (D.symm w, 0)) := by
      rw [hB, D.apply_symm_apply]
    _ = (D.symm w, 0) := B.symm_apply_apply _

theorem normalBlock_leftInverse (B : (E × F) ≃L[ℝ] (E × F))
    (D : E ≃L[ℝ] E) (hB : ∀ w : E, B (w, 0) = (D w, 0)) :
    Function.LeftInverse (normalBlock B.symm) (normalBlock B) := by
  intro v
  change (B.symm (0, (B (0, v)).2)).2 = v
  have h := normalComponent B.symm D.symm (inverseTangent B D hB)
    (B (0, v)).1 (B (0, v)).2
  simpa using h.symm

theorem normalBlock_rightInverse (B : (E × F) ≃L[ℝ] (E × F))
    (D : E ≃L[ℝ] E) (hB : ∀ w : E, B (w, 0) = (D w, 0)) :
    Function.RightInverse (normalBlock B.symm) (normalBlock B) := by
  intro v
  change (B (0, (B.symm (0, v)).2)).2 = v
  have h := normalComponent B D hB (B.symm (0, v)).1 (B.symm (0, v)).2
  simpa using h.symm

/-- The actual normal block, with inverse the normal block of B.symm. -/
def normalBlockEquiv (B : (E × F) ≃L[ℝ] (E × F))
    (D : E ≃L[ℝ] E) (hB : ∀ w : E, B (w, 0) = (D w, 0)) : F ≃L[ℝ] F :=
  ContinuousLinearEquiv.equivOfInverse (normalBlock B) (normalBlock B.symm)
    (normalBlock_leftInverse B D hB) (normalBlock_rightInverse B D hB)

@[simp] theorem normalBlockEquiv_toContinuousLinearMap
    (B : (E × F) ≃L[ℝ] (E × F)) (D : E ≃L[ℝ] E)
    (hB : ∀ w : E, B (w, 0) = (D w, 0)) :
    (normalBlockEquiv B D hB).toContinuousLinearMap = normalBlock B := rfl

@[simp] theorem normalBlockEquiv_symm_toContinuousLinearMap
    (B : (E × F) ≃L[ℝ] (E × F)) (D : E ≃L[ℝ] E)
    (hB : ∀ w : E, B (w, 0) = (D w, 0)) :
    (normalBlockEquiv B D hB).symm.toContinuousLinearMap = normalBlock B.symm := rfl

end KnotHolonomy.Handoff20261011.TargetActualMeridian.InverseDerivative.NormalBlock


namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.InverseDerivative
open Manifold
open KnotHolonomy.Unknotting KnotHolonomy.Family
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood KnotTubeOrientation

/-- The literal normal derivative of the actual mapped source fiber is invertible. -/
def mappedTransverseDerivativeEquiv (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ KnotType.S3)
    (clock : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle)
    (hpoint : ∀ z : Circle, e (K z) = L (clock z)) (s : Circle) : E2 ≃L[ℝ] E2 :=
  NormalBlock.normalBlockEquiv
    (fullMappedDerivativeEquiv K L e s (clock s) (hpoint s))
    (clock.mfderivToContinuousLinearEquiv (by simp) s)
    (fullMappedDerivativeEquiv_tangent K L e clock hpoint s)

@[simp] theorem mappedTransverseDerivativeEquiv_apply (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ KnotType.S3)
    (clock : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle)
    (hpoint : ∀ z : Circle, e (K z) = L (clock z)) (s : Circle) (v : E2) :
    mappedTransverseDerivativeEquiv K L e clock hpoint s v =
      mappedTransverseDerivative K L e s v :=
  fullMappedDerivativeEquiv_normalBlock K L e s (clock s) (hpoint s) v

/-- Exact binding to fderiv of the existing native coordinate function. -/
theorem mappedTransverseDerivativeEquiv_toContinuousLinearMap (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ KnotType.S3)
    (clock : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle)
    (hpoint : ∀ z : Circle, e (K z) = L (clock z)) (s : Circle) :
    (mappedTransverseDerivativeEquiv K L e clock hpoint s).toContinuousLinearMap =
      mappedTransverseDerivative K L e s := by
  apply ContinuousLinearMap.ext
  intro v
  exact mappedTransverseDerivativeEquiv_apply K L e clock hpoint s v

end KnotHolonomy.Handoff20261011.TargetActualMeridian.InverseDerivative
namespace KnotHolonomy.Handoff20261011.TargetActualMeridian
open KnotHolonomy.Unknotting KnotHolonomy.Family
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood KnotTubeOrientation
open TargetConvention

/-- The native normal derivative inverse is produced from the actual movie's full tube transition. -/
def actualTransverseDerivativeEquiv (m : ℕ) (hm : 2 ≤ m) : E2 ≃L[ℝ] E2 :=
  InverseDerivative.mappedTransverseDerivativeEquiv
    (OrientedDoubleTwistEmbedding.actualRepresentative m) (sourceEndpointRepresentative m)
    (actualEndpointSphereDiffeomorph m hm) (TwoBoxSourceClock.sourceDiffeomorph m)
    (actualEndpointSphereDiffeomorph_pointwise m hm) 1

/-- Exact binding of this produced inverse-equipped operator to the literal fderiv used for local linearization. -/
@[simp] theorem actualTransverseDerivativeEquiv_toContinuousLinearMap (m : ℕ) (hm : 2 ≤ m) :
    (actualTransverseDerivativeEquiv m hm).toContinuousLinearMap = actualTransverseDerivative m hm :=
  InverseDerivative.mappedTransverseDerivativeEquiv_toContinuousLinearMap _ _ _ _
    (actualEndpointSphereDiffeomorph_pointwise m hm) 1

theorem actualTransverseDerivative_injective (m : ℕ) (hm : 2 ≤ m) :
    Function.Injective (actualTransverseDerivative m hm) := by
  rw [← actualTransverseDerivativeEquiv_toContinuousLinearMap]
  exact (actualTransverseDerivativeEquiv m hm).injective

end KnotHolonomy.Handoff20261011.TargetActualMeridian
namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.Tube
open KnotHolonomy.Unknotting
open KnotHolonomy.Family
open KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood
open TargetCanonicalMeridian
open Longitudinal

variable {Y : Type*} [TopologicalSpace Y]

/-- Joint actual tube coordinates land in the actual complement under geometric bounds. -/
def tubeComplementMap (L : KnotType.Representative)
    (q : C(Y, Circle)) (F : C(Y, E2))
    (hFne : ∀ y, F y ≠ 0) (hFbound : ∀ y, ‖F y‖ ≤ tubeRadius L) :
    C(Y, KnotComplement.Complement L) where
  toFun y := ⟨tubeMap L (q y, F y),
    tubeMap_not_mem_knotImage_of_nonzero L (q y) (F y) (hFne y) (hFbound y)⟩
  continuous_toFun :=
    ((tubeMap_contMDiff L).continuous.comp (q.continuous.prodMk F.continuous)).subtype_mk _

@[simp] theorem tubeComplementMap_apply_coe (L : KnotType.Representative)
    (q : C(Y, Circle)) (F : C(Y, E2))
    (hFne : ∀ y, F y ≠ 0) (hFbound : ∀ y, ‖F y‖ ≤ tubeRadius L) (y : Y) :
    (tubeComplementMap L q F hFne hFbound y : KnotType.S3) = tubeMap L (q y, F y) := rfl

/-- A convenient common upper radius need not be the canonical boundary radius. -/
def tubeComplementMapOfBound (L : KnotType.Representative)
    (q : C(Y, Circle)) (F : C(Y, E2)) (R : ℝ)
    (hFne : ∀ y, F y ≠ 0) (hFR : ∀ y, ‖F y‖ ≤ R) (hRL : R ≤ tubeRadius L) :
    C(Y, KnotComplement.Complement L) :=
  tubeComplementMap L q F hFne (fun y => (hFR y).trans hRL)

/-- Lift genuine coordinate homotopies using only uniform nonzero and actual tube bounds.
Endpoint nonzero and bounds are extracted from the supplied transverse homotopy. -/
def liftCoordinateHomotopy (L : KnotType.Representative)
    (q₀ q₁ : C(Y, Circle)) (F₀ F₁ : C(Y, E2))
    (Q : q₀.Homotopy q₁) (H : F₀.Homotopy F₁)
    (hHne : ∀ p, H p ≠ 0) (hHbound : ∀ p, ‖H p‖ ≤ tubeRadius L) :
    (tubeComplementMap L q₀ F₀
      (fun y => (H.map_zero_left y) ▸ hHne (0, y))
      (fun y => (H.map_zero_left y) ▸ hHbound (0, y))).Homotopy
    (tubeComplementMap L q₁ F₁
      (fun y => (H.map_one_left y) ▸ hHne (1, y))
      (fun y => (H.map_one_left y) ▸ hHbound (1, y))) where
  toFun p := ⟨tubeMap L (Q p, H p),
    tubeMap_not_mem_knotImage_of_nonzero L (Q p) (H p) (hHne p) (hHbound p)⟩
  continuous_toFun :=
    ((tubeMap_contMDiff L).continuous.comp (Q.continuous.prodMk H.continuous)).subtype_mk _
  map_zero_left y := by
    apply Subtype.ext
    change tubeMap L (Q (0, y), H (0, y)) = tubeMap L (q₀ y, F₀ y)
    exact congrArg (tubeMap L) (Prod.ext (Q.map_zero_left y) (H.map_zero_left y))
  map_one_left y := by
    apply Subtype.ext
    change tubeMap L (Q (1, y), H (1, y)) = tubeMap L (q₁ y, F₁ y)
    exact congrArg (tubeMap L) (Prod.ext (Q.map_one_left y) (H.map_one_left y))

@[simp] theorem liftCoordinateHomotopy_apply_coe (L : KnotType.Representative)
    (q₀ q₁ : C(Y, Circle)) (F₀ F₁ : C(Y, E2))
    (Q : q₀.Homotopy q₁) (H : F₀.Homotopy F₁)
    (hHne : ∀ p, H p ≠ 0) (hHbound : ∀ p, ‖H p‖ ≤ tubeRadius L)
    (p : unitInterval × Y) :
    (liftCoordinateHomotopy L q₀ q₁ F₀ F₁ Q H hHne hHbound p : KnotType.S3) =
      tubeMap L (Q p, H p) := rfl

/-- Relative-angle contraction of the actual longitudinal coordinate holds F fixed. -/
def longitudinalTubeHomotopy (L : KnotType.Representative)
    (q : C(Y, Circle)) (F : C(Y, E2)) (a : Circle)
    (hFne : ∀ y, F y ≠ 0) (hFbound : ∀ y, ‖F y‖ ≤ tubeRadius L)
    (hpositive : ∀ y, 0 < (((a⁻¹ * q y : Circle) : ℂ)).re) :
    (tubeComplementMap L q F hFne hFbound).Homotopy
      (tubeComplementMap L (ContinuousMap.const Y a) F hFne hFbound) :=
  liftCoordinateHomotopy L q (ContinuousMap.const Y a) F F
    (homotopyToEndpoint q a hpositive) (ContinuousMap.Homotopy.refl F)
    (fun p => hFne p.2) (fun p => hFbound p.2)

@[simp] theorem longitudinalTubeHomotopy_apply_coe (L : KnotType.Representative)
    (q : C(Y, Circle)) (F : C(Y, E2)) (a : Circle)
    (hFne : ∀ y, F y ≠ 0) (hFbound : ∀ y, ‖F y‖ ≤ tubeRadius L)
    (hpositive : ∀ y, 0 < (((a⁻¹ * q y : Circle) : ℂ)).re)
    (p : unitInterval × Y) :
    (longitudinalTubeHomotopy L q F a hFne hFbound hpositive p : KnotType.S3) =
      tubeMap L (a * Circle.exp ((1 - (p.1 : ℝ)) * relativeAngle q a p.2), F p.2) := rfl

/-- The requested literal longitude endpoint 1, with the actual transverse map fixed. -/
def longitudinalOneTubeHomotopy (L : KnotType.Representative)
    (q : C(Y, Circle)) (F : C(Y, E2))
    (hFne : ∀ y, F y ≠ 0) (hFbound : ∀ y, ‖F y‖ ≤ tubeRadius L)
    (hpositive : ∀ y, 0 < ((q y : Circle) : ℂ).re) :
    (tubeComplementMap L q F hFne hFbound).Homotopy
      (tubeComplementMap L (ContinuousMap.const Y 1) F hFne hFbound) :=
  longitudinalTubeHomotopy L q F 1 hFne hFbound (fun y => by simpa using hpositive y)

/-- A genuine transverse E2 homotopy lifts with the longitude fixed. -/
def transverseTubeHomotopy (L : KnotType.Representative)
    (q : C(Y, Circle)) (F₀ F₁ : C(Y, E2)) (H : F₀.Homotopy F₁)
    (hHne : ∀ p, H p ≠ 0) (hHbound : ∀ p, ‖H p‖ ≤ tubeRadius L) :
    (tubeComplementMap L q F₀
      (fun y => (H.map_zero_left y) ▸ hHne (0, y))
      (fun y => (H.map_zero_left y) ▸ hHbound (0, y))).Homotopy
    (tubeComplementMap L q F₁
      (fun y => (H.map_one_left y) ▸ hHne (1, y))
      (fun y => (H.map_one_left y) ▸ hHbound (1, y))) :=
  liftCoordinateHomotopy L q q F₀ F₁ (ContinuousMap.Homotopy.refl q) H hHne hHbound

/-- Existing native annulus coordinates specialized to a single positive radius. -/
def normalCircleVectorMap (L : KnotType.Representative) (r : PositiveTubeRadius L) :
    C(Circle, E2) where
  toFun z := (normalAnnulusCoordinates L (r, z) : E2)
  continuous_toFun := continuous_subtype_val.comp
    ((normalAnnulusCoordinates L).continuous.comp (continuous_const.prodMk continuous_id))

/-- Specialization of the generic map using the existing actual native annulus. -/
def normalCircleTubeMap (L : KnotType.Representative) (s : Circle) (r : PositiveTubeRadius L) :
    C(Circle, KnotComplement.Complement L) :=
  tubeComplementMap L (ContinuousMap.const Circle s) (normalCircleVectorMap L r)
    (fun z => (normalAnnulusCoordinates L (r, z)).property.1)
    (fun z => (normalAnnulusCoordinates L (r, z)).property.2)

/-- Literal agreement with the old normal annulus, without re-proving a meridian theorem. -/
theorem normalCircleTubeMap_eq_normalAnnulusMap (L : KnotType.Representative)
    (s : Circle) (r : PositiveTubeRadius L) :
    normalCircleTubeMap L s r =
      (normalAnnulusMap L s).comp
        ⟨fun z : Circle => (r, z), continuous_const.prodMk continuous_id⟩ := by
  ext z
  rfl

end KnotHolonomy.Handoff20261011.TargetActualMeridian.Tube

namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.LocalLinearization
open Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pointwise remainder estimate preserves avoidance of the origin during interpolation. -/
theorem interpolate_ne_zero_of_error_lt (u v : E) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (herr : ‖u - v‖ < ‖v‖) :
    (1 - t) • u + t • v ≠ 0 := by
  intro hz
  have halg : (1 - t) • u + t • v = v + (1 - t) • (u - v) := by module
  have hv : v = -((1 - t) • (u - v)) := by
    apply eq_neg_of_add_eq_zero_left
    rwa [halg] at hz
  have hn : ‖v‖ = |1 - t| * ‖u - v‖ := by
    calc
      ‖v‖ = ‖-((1 - t) • (u - v))‖ := congrArg norm hv
      _ = |1 - t| * ‖u - v‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
  have ha : |1 - t| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hle : |1 - t| * ‖u - v‖ ≤ ‖u - v‖ := by
    nlinarith [norm_nonneg (u - v)]
  linarith

/-- A convex interpolation remains inside any closed centered norm ball containing both ends. -/
theorem interpolate_norm_le {u v : E} {R t : ℝ}
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(1 - t) • u + t • v‖ ≤ R := by
  calc
    ‖(1 - t) • u + t • v‖ ≤ ‖(1 - t) • u‖ + ‖t • v‖ := norm_add_le _ _
    _ = (1 - t) * ‖u‖ + t * ‖v‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    _ ≤ (1 - t) * R + t * R :=
      add_le_add (mul_le_mul_of_nonneg_left hu (by linarith))
        (mul_le_mul_of_nonneg_left hv ht0)
    _ = R := by ring
/-- Differentiability supplies a uniform small-ball bound, without a homotopy hypothesis. -/
theorem remainder_bound {F : E → E} {L : E →L[ℝ] E}
    (hF : HasFDerivAt F L 0) (hF0 : F 0 = 0) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ x : E, ‖x‖ < r → ‖F x - L x‖ ≤ η * ‖x‖ := by
  have hevent : ∀ᶠ x in 𝓝 (0 : E), ‖F x - L x‖ ≤ η * ‖x‖ := by
    simpa only [hF0, sub_zero] using hF.isLittleO.bound hη
  rcases Metric.mem_nhds_iff.mp hevent with ⟨r, hr, hball⟩
  refine ⟨r, hr, ?_⟩
  intro x hx
  apply hball
  simpa only [Metric.mem_ball, dist_zero_right] using hx

/-- An invertible derivative makes the actual nonlinear-to-linear interpolation nonzero
on every sufficiently small punctured ball, uniformly in the interpolation parameter. -/
theorem exists_radius_interpolate_ne_zero [Nontrivial E] {F : E → E}
    (L : E ≃L[ℝ] E) (hF : HasFDerivAt F (L : E →L[ℝ] E) 0)
    (hF0 : F 0 = 0) :
    ∃ r > 0, ∀ x : E, x ≠ 0 → ‖x‖ < r →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • F x + t • L x ≠ 0 := by
  let C : ℝ := ‖(L.symm : E →L[ℝ] E)‖
  have hC : 0 < C := L.norm_symm_pos
  let η : ℝ := 1 / (2 * C)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨r, hr, hbound⟩ := remainder_bound hF hF0 hη
  refine ⟨r, hr, ?_⟩
  intro x hx hxr t ht0 ht1
  apply interpolate_ne_zero_of_error_lt (F x) (L x) t ht0 ht1
  have hLx : L x ≠ 0 := by
    intro hz
    apply hx
    exact L.injective (by simpa using hz)
  have hp : 0 < ‖L x‖ := norm_pos_iff.mpr hLx
  have hi : ‖x‖ ≤ C * ‖L x‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] using
      (ContinuousLinearMap.le_opNorm (L.symm : E →L[ℝ] E) (L x))
  have he : η * C = 1 / 2 := by
    dsimp [η]
    field_simp
  have hm : η * ‖x‖ ≤ η * (C * ‖L x‖) :=
    mul_le_mul_of_nonneg_left hi (le_of_lt hη)
  have heq : η * (C * ‖L x‖) = (1 / 2 : ℝ) * ‖L x‖ := by
    rw [← mul_assoc, he]
  have hb := hbound x hxr
  change ‖F x - L x‖ ≤ η * ‖x‖ at hb
  rw [heq] at hm
  linarith

/-- Small positive circles are a direct consumer of the punctured-ball theorem. -/
theorem exists_radius_circle_interpolate_ne_zero [Nontrivial E] {F : E → E}
    (L : E ≃L[ℝ] E) (hF : HasFDerivAt F (L : E →L[ℝ] E) 0)
    (hF0 : F 0 = 0) :
    ∃ r > 0, ∀ ε : ℝ, 0 < ε → ε < r →
      ∀ z : E, ‖z‖ = 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        (1 - t) • F (ε • z) + t • L (ε • z) ≠ 0 := by
  obtain ⟨r, hr, hball⟩ := exists_radius_interpolate_ne_zero L hF hF0
  refine ⟨r, hr, ?_⟩
  intro ε hε hεr z hz t ht0 ht1
  apply hball (ε • z) ?_ ?_ t ht0 ht1
  · have hnorm : ‖ε • z‖ = ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε, hz, mul_one]
    intro he
    have := congrArg norm he
    rw [hnorm, norm_zero] at this
    linarith
  · simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hε, hz, mul_one] using hεr

end KnotHolonomy.Handoff20261011.TargetActualMeridian.LocalLinearization




namespace KnotHolonomy.Handoff20261011.TargetActualMeridian
open KnotHolonomy.Unknotting KnotHolonomy.Family
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood KnotTubeOrientation
open TargetConvention

/-- The actual HasFDerivAt is bound to the same native inverse-equipped derivative. -/
theorem actualTransverseCoordinates_hasFDerivAt_equiv (m : ℕ) (hm : 2 ≤ m) :
    HasFDerivAt (actualTransverseCoordinates m hm)
      (actualTransverseDerivativeEquiv m hm).toContinuousLinearMap 0 := by
  rw [actualTransverseDerivativeEquiv_toContinuousLinearMap]
  exact actualTransverseCoordinates_hasFDerivAt_zero m hm

/-- Differentiability of the actual coordinate function produces a uniform nonzero interpolation radius. -/
def actualLinearizationRadius (m : ℕ) (hm : 2 ≤ m) : ℝ :=
  Classical.choose (LocalLinearization.exists_radius_interpolate_ne_zero
    (actualTransverseDerivativeEquiv m hm) (actualTransverseCoordinates_hasFDerivAt_equiv m hm)
    (actualTransverseCoordinates_zero m hm))

theorem actualLinearizationRadius_pos (m : ℕ) (hm : 2 ≤ m) : 0 < actualLinearizationRadius m hm :=
  (Classical.choose_spec (LocalLinearization.exists_radius_interpolate_ne_zero
    (actualTransverseDerivativeEquiv m hm) (actualTransverseCoordinates_hasFDerivAt_equiv m hm)
    (actualTransverseCoordinates_zero m hm))).1

theorem actualLinearization_interpolate_ne_zero (m : ℕ) (hm : 2 ≤ m) (v : E2)
    (hv : v ≠ 0) (hr : ‖v‖ < actualLinearizationRadius m hm) (t : unitInterval) :
    (1 - (t : ℝ)) • actualTransverseCoordinates m hm v +
      (t : ℝ) • actualTransverseDerivativeEquiv m hm v ≠ 0 :=
  (Classical.choose_spec (LocalLinearization.exists_radius_interpolate_ne_zero
    (actualTransverseDerivativeEquiv m hm) (actualTransverseCoordinates_hasFDerivAt_equiv m hm)
    (actualTransverseCoordinates_zero m hm))).2 v hv hr t t.property.1 t.property.2

/-- One actual radius satisfies the native map, relative angle, linearization and endpoint linear bounds. -/
def actualComparisonRadius (m : ℕ) (hm : 2 ≤ m) : ℝ :=
  min (actualMappedFiberRadius m hm) (min (actualLongitudinalRadius m hm / 2)
    (min (actualLinearizationRadius m hm / 2)
      (tubeRadius (sourceEndpointRepresentative m) / (‖actualTransverseDerivative m hm‖ + 1))))

theorem actualComparisonRadius_pos (m : ℕ) (hm : 2 ≤ m) : 0 < actualComparisonRadius m hm := by
  unfold actualComparisonRadius
  exact lt_min (actualMappedFiberRadius_pos m hm)
    (lt_min (half_pos (actualLongitudinalRadius_pos m hm))
      (lt_min (half_pos (actualLinearizationRadius_pos m hm))
        (div_pos (tubeRadius_pos _) (by positivity))))

theorem actualComparisonRadius_le_mapped (m : ℕ) (hm : 2 ≤ m) :
    actualComparisonRadius m hm ≤ actualMappedFiberRadius m hm := min_le_left _ _

theorem actualComparisonRadius_lt_longitudinal (m : ℕ) (hm : 2 ≤ m) :
    actualComparisonRadius m hm < actualLongitudinalRadius m hm :=
  lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
    (half_lt_self (actualLongitudinalRadius_pos m hm))

theorem actualComparisonRadius_lt_linearization (m : ℕ) (hm : 2 ≤ m) :
    actualComparisonRadius m hm < actualLinearizationRadius m hm :=
  lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    (half_lt_self (actualLinearizationRadius_pos m hm))

def actualComparisonRadiusPoint (m : ℕ) (hm : 2 ≤ m) : ActualMappedDiskRadius m hm :=
  ⟨actualComparisonRadius m hm, actualComparisonRadius_pos m hm, actualComparisonRadius_le_mapped m hm⟩

/-- The actual nonlinear transverse circle from the unchanged native inverse. -/
def actualNonlinearCircleMap (m : ℕ) (hm : 2 ≤ m) : C(Circle, E2) :=
  ⟨fun z => (actualDiskCircleCoordinates m hm (actualComparisonRadiusPoint m hm) z).2,
    (actualDiskCircleCoordinates m hm (actualComparisonRadiusPoint m hm)).continuous.snd⟩

/-- The actual longitudinal coordinate on precisely the same produced circle. -/
def actualLongitudeCircleMap (m : ℕ) (hm : 2 ≤ m) : C(Circle, Circle) :=
  ⟨fun z => (actualDiskCircleCoordinates m hm (actualComparisonRadiusPoint m hm) z).1,
    (actualDiskCircleCoordinates m hm (actualComparisonRadiusPoint m hm)).continuous.fst⟩

/-- The native linearized actual transverse circle. -/
def actualLinearCircleMap (m : ℕ) (hm : 2 ≤ m) : C(Circle, E2) :=
  ⟨fun z => actualTransverseDerivative m hm
      (actualDiskCircleVector m hm (actualComparisonRadiusPoint m hm) z),
    (actualTransverseDerivative m hm).continuous.comp
      ((continuous_const : Continuous (fun _ : Circle => actualComparisonRadius m hm)).smul
        KnotBoundaryTorus.circleCoordinates_contMDiff.continuous)⟩

theorem actualLinearCircleMap_norm_le (m : ℕ) (hm : 2 ≤ m) (z : Circle) :
    ‖actualLinearCircleMap m hm z‖ ≤ tubeRadius (sourceEndpointRepresentative m) := by
  have hden : 0 < ‖actualTransverseDerivative m hm‖ + 1 := by positivity
  have hr : actualComparisonRadius m hm ≤
      tubeRadius (sourceEndpointRepresentative m) / (‖actualTransverseDerivative m hm‖ + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hb := (le_div_iff₀ hden).mp hr
  have hop := (actualTransverseDerivative m hm).le_opNorm
    (actualDiskCircleVector m hm (actualComparisonRadiusPoint m hm) z)
  rw [actualDiskCircleVector_norm] at hop
  change ‖actualLinearCircleMap m hm z‖ ≤
    ‖actualTransverseDerivative m hm‖ * actualComparisonRadius m hm at hop
  nlinarith [actualComparisonRadius_pos m hm]

/-- Genuine nonlinear-to-linear interpolation in the actual endpoint normal coordinates. -/
def actualTransverseInterpolation (m : ℕ) (hm : 2 ≤ m) :
    (actualNonlinearCircleMap m hm).Homotopy (actualLinearCircleMap m hm) where
  toFun p := (1 - (p.1 : ℝ)) • actualNonlinearCircleMap m hm p.2 +
    (p.1 : ℝ) • actualLinearCircleMap m hm p.2
  continuous_toFun :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      ((actualNonlinearCircleMap m hm).continuous.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        ((actualLinearCircleMap m hm).continuous.comp continuous_snd)))
  map_zero_left z := by simp
  map_one_left z := by simp

theorem actualTransverseInterpolation_ne_zero (m : ℕ) (hm : 2 ≤ m) (p : unitInterval × Circle) :
    actualTransverseInterpolation m hm p ≠ 0 := by
  have h := actualLinearization_interpolate_ne_zero m hm
    (actualDiskCircleVector m hm (actualComparisonRadiusPoint m hm) p.2)
    (actualDiskCircleVector_ne_zero m hm _ p.2)
    (by rw [actualDiskCircleVector_norm]; exact actualComparisonRadius_lt_linearization m hm) p.1
  change (1 - (p.1 : ℝ)) • actualTransverseCoordinates m hm
      (actualDiskCircleVector m hm (actualComparisonRadiusPoint m hm) p.2) +
    (p.1 : ℝ) • actualTransverseDerivative m hm
      (actualDiskCircleVector m hm (actualComparisonRadiusPoint m hm) p.2) ≠ 0
  rw [← actualTransverseDerivativeEquiv_toContinuousLinearMap]
  exact h

theorem actualTransverseInterpolation_norm_le (m : ℕ) (hm : 2 ≤ m) (p : unitInterval × Circle) :
    ‖actualTransverseInterpolation m hm p‖ ≤ tubeRadius (sourceEndpointRepresentative m) :=
  LocalLinearization.interpolate_norm_le
    (actualDiskCircleCoordinates_normal_norm_lt m hm (actualComparisonRadiusPoint m hm) p.2).le
    (actualLinearCircleMap_norm_le m hm p.2) p.1.property.1 p.1.property.2

/-- The actual longitudinal coordinate contracts in the endpoint tube with its actual transverse coordinate fixed. -/
def actualLongitudeTubeHomotopy (m : ℕ) (hm : 2 ≤ m) :
    (Tube.tubeComplementMap (sourceEndpointRepresentative m)
      (actualLongitudeCircleMap m hm) (actualNonlinearCircleMap m hm)
      (actualDiskCircleCoordinates_normal_ne_zero m hm (actualComparisonRadiusPoint m hm))
      (fun z => (actualDiskCircleCoordinates_normal_norm_lt m hm (actualComparisonRadiusPoint m hm) z).le)).Homotopy
    (Tube.tubeComplementMap (sourceEndpointRepresentative m)
      (ContinuousMap.const Circle 1) (actualNonlinearCircleMap m hm)
      (actualDiskCircleCoordinates_normal_ne_zero m hm (actualComparisonRadiusPoint m hm))
      (fun z => (actualDiskCircleCoordinates_normal_norm_lt m hm (actualComparisonRadiusPoint m hm) z).le)) :=
  Tube.longitudinalOneTubeHomotopy _ _ _ _ _
    (actualDiskCircleCoordinates_longitudinal_re_pos m hm (actualComparisonRadiusPoint m hm)
      (actualComparisonRadius_lt_longitudinal m hm))

/-- The nonlinear-to-linear actual homotopy stays in the unchanged endpoint complement. -/
def actualLinearizationTubeHomotopy (m : ℕ) (hm : 2 ≤ m) :=
  Tube.transverseTubeHomotopy (sourceEndpointRepresentative m) (ContinuousMap.const Circle 1)
    (actualNonlinearCircleMap m hm) (actualLinearCircleMap m hm)
    (actualTransverseInterpolation m hm) (actualTransverseInterpolation_ne_zero m hm)
    (actualTransverseInterpolation_norm_le m hm)

end KnotHolonomy.Handoff20261011.TargetActualMeridian
namespace KnotHolonomy.Handoff20261011.TargetActualMeridian
open KnotHolonomy.Unknotting KnotHolonomy.Family
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood KnotTubeOrientation
open TargetConvention KnotExteriorPeripheralLoops KnotExterior
open KnotHolonomy.Topology.CircleFundamentalGroup
open TargetCanonicalMeridian TargetCanonicalMeridian.Annular

theorem actualLinearCircleMap_ne_zero (m : ℕ) (hm : 2 ≤ m) (z : Circle) :
    actualLinearCircleMap m hm z ≠ 0 := by
  intro hzero
  change actualTransverseDerivative m hm (actualDiskCircleVector m hm (actualComparisonRadiusPoint m hm) z) = 0 at hzero
  apply actualDiskCircleVector_ne_zero m hm (actualComparisonRadiusPoint m hm) z
  exact actualTransverseDerivative_injective m hm (by simpa only [map_zero] using hzero)

/-- The unchanged endpoint tube applied to the actual linearized circle. -/
def actualEndpointLinearTubeMap (m : ℕ) (hm : 2 ≤ m) :
    C(Circle, KnotComplement.Complement (sourceEndpointRepresentative m)) :=
  Tube.tubeComplementMap _ (ContinuousMap.const Circle 1) (actualLinearCircleMap m hm)
    (actualLinearCircleMap_ne_zero m hm) (actualLinearCircleMap_norm_le m hm)

/-- Both native coordinate homotopies compose without any requested meridian identity as input. -/
def actualTubeCoordinateHomotopy (m : ℕ) (hm : 2 ≤ m) :
    (Tube.tubeComplementMap (sourceEndpointRepresentative m)
      (actualLongitudeCircleMap m hm) (actualNonlinearCircleMap m hm)
      (actualDiskCircleCoordinates_normal_ne_zero m hm (actualComparisonRadiusPoint m hm))
      (fun z => (actualDiskCircleCoordinates_normal_norm_lt m hm (actualComparisonRadiusPoint m hm) z).le)).Homotopy
    (actualEndpointLinearTubeMap m hm) :=
  (actualLongitudeTubeHomotopy m hm).trans (actualLinearizationTubeHomotopy m hm)

def actualComparisonSourceRadius (m : ℕ) (hm : 2 ≤ m) :
    PositiveTubeRadius (OrientedDoubleTwistEmbedding.actualRepresentative m) :=
  ⟨actualComparisonRadius m hm, actualComparisonRadius_pos m hm,
    (actualComparisonRadius_le_mapped m hm).trans (actualMappedFiberRadius_le_source m hm)⟩

/-- The coordinates reconstruct the exact image of the actual native source circle. -/
theorem actualSmallCircleMap_eq_coordinates (m : ℕ) (hm : 2 ≤ m) :
    radiusCircleMap (actualMappedSourceAnnulus m hm) (actualComparisonSourceRadius m hm) =
      Tube.tubeComplementMap (sourceEndpointRepresentative m)
        (actualLongitudeCircleMap m hm) (actualNonlinearCircleMap m hm)
        (actualDiskCircleCoordinates_normal_ne_zero m hm (actualComparisonRadiusPoint m hm))
        (fun z => (actualDiskCircleCoordinates_normal_norm_lt m hm (actualComparisonRadiusPoint m hm) z).le) := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  exact (actualDiskCircleCoordinates_tubeMap m hm (actualComparisonRadiusPoint m hm) z).symm

/-- Genuine actual small source image to the endpoint's actual derivative image circle. -/
def actualNativeSmallToLinearHomotopy (m : ℕ) (hm : 2 ≤ m) :
    (radiusCircleMap (actualMappedSourceAnnulus m hm) (actualComparisonSourceRadius m hm)).Homotopy
      (actualEndpointLinearTubeMap m hm) := by
  rw [actualSmallCircleMap_eq_coordinates]
  exact actualTubeCoordinateHomotopy m hm

/-- The exact new moving-basepoint path through native longitudinal and transverse homotopies. -/
def actualLocalLinearJoiningPath (m : ℕ) (hm : 2 ≤ m) :
    Path (actualMappedSourceAnnulus m hm (actualComparisonSourceRadius m hm, 1))
      (actualEndpointLinearTubeMap m hm 1) :=
  (actualNativeSmallToLinearHomotopy m hm).evalAt 1

/-- This is the actual derivative image of the frozen positive loop, not the canonical endpoint meridian. -/
def actualEndpointLinearLoop (m : ℕ) (hm : 2 ≤ m) :
    Path (actualEndpointLinearTubeMap m hm 1) (actualEndpointLinearTubeMap m hm 1) :=
  positiveLoop.map (actualEndpointLinearTubeMap m hm).continuous

/-- Actual small native source loop comparison keeps the literal homotopy's moving-basepoint path. -/
theorem actualSmallSourceMeridian_toLinear_homotopic (m : ℕ) (hm : 2 ≤ m) :
    (annularPositiveLoop (actualMappedSourceAnnulus m hm) (actualComparisonSourceRadius m hm)).Homotopic
    (((actualLocalLinearJoiningPath m hm).trans (actualEndpointLinearLoop m hm)).trans
      (actualLocalLinearJoiningPath m hm).symm) :=
  free_homotopy_loop_conjugation (actualNativeSmallToLinearHomotopy m hm) positiveLoop

/-- Exact radial leg from the actual source's original canonical boundary point to this local circle. -/
def actualComparisonRadialJoiningPath (m : ℕ) (hm : 2 ≤ m) :
    Path (actualEndpointComplementDiffeomorph m hm
      (exteriorInclusion (OrientedDoubleTwistEmbedding.actualRepresentative m)
        (boundaryPoint (OrientedDoubleTwistEmbedding.actualRepresentative m))))
      (actualMappedSourceAnnulus m hm (actualComparisonSourceRadius m hm, 1)) :=
  mappedAnnularJoiningPath (actualMappedSourceAnnulus m hm)
    (canonicalTubeRadiusPoint (OrientedDoubleTwistEmbedding.actualRepresentative m))
      (actualComparisonSourceRadius m hm) 1

/-- The exact concatenation includes both the native source radial leg and actual coordinate movie. -/
def actualSourceLinearJoiningPath (m : ℕ) (hm : 2 ≤ m) :=
  (actualComparisonRadialJoiningPath m hm).trans (actualLocalLinearJoiningPath m hm)

/-- The actual original positive meridian now compares to the actual derivative circle along the produced path.
Identifying that derivative circle with the canonical endpoint positive meridian is still a sign-sensitive step. -/
theorem actualSourceMeridian_toLinear_homotopic (m : ℕ) (hm : 2 ≤ m) :
    ((complementMeridianLoop (OrientedDoubleTwistEmbedding.actualRepresentative m)).map
      (actualEndpointComplementDiffeomorph m hm).toHomeomorph.continuous).Homotopic
    (((actualSourceLinearJoiningPath m hm).trans (actualEndpointLinearLoop m hm)).trans
      (actualSourceLinearJoiningPath m hm).symm) := by
  have hr := annularPositiveLoop_radius_homotopic (actualMappedSourceAnnulus m hm)
    (canonicalTubeRadiusPoint (OrientedDoubleTwistEmbedding.actualRepresentative m))
      (actualComparisonSourceRadius m hm)
  exact glue_conjugation_homotopies (actualComparisonRadialJoiningPath m hm)
    (actualLocalLinearJoiningPath m hm) _ _ (actualEndpointLinearLoop m hm) hr
      (actualSmallSourceMeridian_toLinear_homotopic m hm)
end KnotHolonomy.Handoff20261011.TargetActualMeridian
namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.Shear
open KnotHolonomy.Family KnotNormalFrame KnotNormalTwoFrame

/-- Adding arbitrary tangent shears to two normal columns preserves their
coordinate determinant; scaling the tangent contributes its actual factor. -/
theorem rowFrame_normal_shear_det (p N V T : E4) (a b c d u v w : ℝ) :
    (KnotNormalOrientation.rowFrame p (b • N + c • V + u • T)
      (d • N + a • V + v • T) (w • T)).det =
      w * (b * a - c * d) * (KnotNormalOrientation.rowFrame p N V T).det := by
  simp only [KnotNormalOrientation.det_rowFrame]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ,
    cofactorCross, minor3]
  ring

end KnotHolonomy.Handoff20261011.TargetActualMeridian.Shear

namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.Shear
open KnotHolonomy.Family KnotNormalFrame KnotNormalTwoFrame KnotNormalOrientation

/-- The cyclic order of three actual tangent vectors has the same literal determinant. -/
theorem rowFrame_tangent_cycle_det (p N V T : E4) :
    (rowFrame p N V T).det = (rowFrame p T N V).det := by
  simp only [det_rowFrame]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ,
    cofactorCross, minor3]
  ring

end KnotHolonomy.Handoff20261011.TargetActualMeridian.Shear
namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.PositiveAnnular
open TargetCanonicalMeridian.Annular
variable {R : ℝ} {X : Type*} [TopologicalSpace X]

/-- A literal phase times the frozen positive circle, inside an actual normal annulus. -/
def phasePositiveCircleMap (f : C(AnnularRadius R × Circle, X))
    (r : AnnularRadius R) (u : Circle) : C(Circle, X) where
  toFun z := f (r, u * z)
  continuous_toFun := f.continuous.comp
    (continuous_const.prodMk (continuous_const.mul continuous_id))

/-- Actual positive circles join their phase and radii without changing the target canonical construction. -/
def positivePhaseRadiusHomotopy (f : C(AnnularRadius R × Circle, X))
    (r₀ r₁ : AnnularRadius R) (u : Circle) :
    (phasePositiveCircleMap f r₀ u).Homotopy (radiusCircleMap f r₁) where
  toFun p := f (radialPath r₀ r₁ p.1, Circle.path u 1 p.1 * p.2)
  continuous_toFun := f.continuous.comp
    (((radialPath r₀ r₁).continuous.comp continuous_fst).prodMk
      (((Circle.path u 1).continuous.comp continuous_fst).mul continuous_snd))
  map_zero_left z := by simp [phasePositiveCircleMap]
  map_one_left z := by simp [radiusCircleMap]

/-- The new positive annular homotopy retains the literal native joining path. -/
theorem positivePhaseRadiusHomotopy_evalAt_one (f : C(AnnularRadius R × Circle, X))
    (r₀ r₁ : AnnularRadius R) (u : Circle) :
    ((positivePhaseRadiusHomotopy f r₀ r₁ u).evalAt 1).cast
      (by simp [phasePositiveCircleMap]) rfl = mappedAnnularJoiningPath f r₀ r₁ u := by
  apply Path.ext
  funext t
  change f (radialPath r₀ r₁ t, Circle.path u 1 t * 1) =
    f (radialPath r₀ r₁ t, Circle.path u 1 t)
  rw [mul_one]

end KnotHolonomy.Handoff20261011.TargetActualMeridian.PositiveAnnular
namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.InverseDerivative
open Manifold Filter
open KnotHolonomy.Unknotting KnotHolonomy.Family
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood KnotTubeOrientation
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Actual local inverse identity, produced from the unchanged native tubular inverse. -/
theorem fullTubeTransition_eventuallyEq (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ KnotType.S3) (s s' : Circle)
    (hcore : e (K s) = L s') :
    (tubeMap L ∘ fullMappedCoordinates K L e) =ᶠ[𝓝 (s, (0 : E2))] (e ∘ tubeMap K) := by
  have hf : Continuous (e ∘ tubeMap K) :=
    e.contMDiff.continuous.comp (tubeMap_contMDiff K).continuous
  have hzero : (e ∘ tubeMap K) (s, (0 : E2)) ∈ (tubeImageOpen L : Set KnotType.S3) := by
    change e (tubeMap K (s, 0)) ∈ _
    rw [tubeMap_zero, hcore]
    exact knotImage_subset_tubeImage L ⟨s', rfl⟩
  have hnear : ∀ᶠ p in 𝓝 (s, (0 : E2)), (e ∘ tubeMap K) p ∈ (tubeImageOpen L : Set KnotType.S3) :=
    ((tubeImageOpen L).isOpen.preimage hf).mem_nhds hzero
  filter_upwards [hnear] with p hp
  exact (tubularHomeomorph L).right_inv hp

/-- Actual ambient vector obtained by applying the sphere derivative to the native source zero-tube tangent. -/
def actualAmbientPushforward (K : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ KnotType.S3) (s : Circle) (w : E1 × E2) : E4 :=
  mvfderiv (𝓡 3) (fun x : KnotType.S3 => (e x : E4)) (tubeMap K (s, (0 : E2)))
    (zeroDifferentialEquiv K s w)

/-- Differentiating the actual local tube transition yields the target's existing native tangent/normal components. -/
theorem actualAmbientPushforward_full (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ KnotType.S3) (s s' : Circle)
    (hcore : e (K s) = L s') (w : E1 × E2) :
    actualAmbientPushforward K e s w =
      mvfderiv (𝓡 1) (ambientPosition L) s'
        (fullMappedDerivativeEquiv K L e s s' hcore w).1 +
      normalDirections L s' (fullMappedDerivativeEquiv K L e s s' hcore w).2 := by
  let F : KnotType.S3 → E4 := fun x => (e x : E4)
  have hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) F (tubeMap K (s, (0 : E2))) :=
    ((contMDiff_coe_sphere (E := E4) (n := 3) (m := ∞)).comp e.contMDiff).contMDiffAt.mdifferentiableAt (by simp)
  have hK : MDifferentiableAt sourceModel (𝓡 3) (tubeMap K) (s, (0 : E2)) :=
    (tubeMap_contMDiff K).contMDiffAt.mdifferentiableAt (by simp)
  have hG := (fullMappedCoordinates_isLocalDiffeomorphAt K L e s s' hcore).mdifferentiableAt (by simp)
  have hGzero : fullMappedCoordinates K L e (s, (0 : E2)) = (s', 0) :=
    mappedFiberCoordinates_zero K L e s s' hcore
  have hL : MDifferentiableAt sourceModel 𝓘(ℝ, E4) (ambientTube L) (s', (0 : E2)) :=
    (ambientTube_contMDiff L).contMDiffAt.mdifferentiableAt (by simp)
  have hnear : (ambientTube L ∘ fullMappedCoordinates K L e) =ᶠ[𝓝 (s, (0 : E2))] (F ∘ tubeMap K) := by
    filter_upwards [fullTubeTransition_eventuallyEq K L e s s' hcore] with p hp
    exact congrArg Subtype.val hp
  have hD := Filter.EventuallyEq.mfderiv_eq («I» := sourceModel) («I'» := 𝓘(ℝ, E4)) hnear
  change mvfderiv sourceModel (ambientTube L ∘ fullMappedCoordinates K L e) (s, (0 : E2)) =
    mvfderiv sourceModel (F ∘ tubeMap K) (s, (0 : E2)) at hD
  erw [mvfderiv_comp_of_eq hL hG hGzero, mvfderiv_comp (s, (0 : E2)) hF hK] at hD
  have h := congrArg (fun f : (E1 × E2) →L[ℝ] E4 => f w) hD
  rw [hGzero] at h
  change mvfderiv sourceModel (ambientTube L) (s', (0 : E2))
      (fullMappedDerivativeEquiv K L e s s' hcore w) = actualAmbientPushforward K e s w at h
  exact h.symm.trans (ambientTube_mvfderiv_zero L s' _)

/-- Exact physical transverse derivative, retaining the genuine target-tangent shear and the literal normal fderiv. -/
theorem actualAmbientPushforward_normal (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ KnotType.S3)
    (clock : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle)
    (hpoint : ∀ z : Circle, e (K z) = L (clock z)) (s : Circle) (v : E2) :
    actualAmbientPushforward K e s (0, v) =
      mvfderiv (𝓡 1) (ambientPosition L) (clock s)
        (fullMappedDerivativeEquiv K L e s (clock s) (hpoint s) (0, v)).1 +
      normalDirections L (clock s) (mappedTransverseDerivative K L e s v) := by
  rw [actualAmbientPushforward_full K L e s (clock s) (hpoint s),
    fullMappedDerivativeEquiv_normalBlock]

end KnotHolonomy.Handoff20261011.TargetActualMeridian.InverseDerivative
namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.InverseDerivative
open Manifold Filter
open KnotHolonomy.Unknotting KnotHolonomy.Family
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood KnotTubeOrientation
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Every actual tangent shear has a genuine native angular coefficient. -/
theorem exists_normalTangentShearCoefficient (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ KnotType.S3)
    (clock : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle)
    (hpoint : ∀ z : Circle, e (K z) = L (clock z)) (s : Circle) (v : E2) :
    ∃ b : ℝ, (fullMappedDerivativeEquiv K L e s (clock s) (hpoint s) (0, v)).1 =
      b • KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularDirection (clock s) := by
  obtain ⟨b, hb⟩ := exists_smul_eq_of_finrank_eq_one
    (by change Module.finrank ℝ E1 = 1; simp [E1])
    (KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularDirection_ne_zero (clock s))
    (fullMappedDerivativeEquiv K L e s (clock s) (hpoint s) (0, v)).1
  exact ⟨b, hb.symm⟩

/-- Actual shear coefficient chosen from the one-dimensional native tangent equality. -/
def normalTangentShearCoefficient (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ KnotType.S3)
    (clock : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle)
    (hpoint : ∀ z : Circle, e (K z) = L (clock z)) (s : Circle) (v : E2) : ℝ :=
  Classical.choose (exists_normalTangentShearCoefficient K L e clock hpoint s v)

theorem normalTangentShearCoefficient_spec (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ KnotType.S3)
    (clock : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle)
    (hpoint : ∀ z : Circle, e (K z) = L (clock z)) (s : Circle) (v : E2) :
    (fullMappedDerivativeEquiv K L e s (clock s) (hpoint s) (0, v)).1 =
      normalTangentShearCoefficient K L e clock hpoint s v •
        KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularDirection (clock s) :=
  Classical.choose_spec (exists_normalTangentShearCoefficient K L e clock hpoint s v)

/-- Exact ambient normal pushforward in target angular tangent and actual normal fderiv coordinates. -/
theorem actualAmbientPushforward_normal_shear (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ KnotType.S3)
    (clock : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle)
    (hpoint : ∀ z : Circle, e (K z) = L (clock z)) (s : Circle) (v : E2) :
    actualAmbientPushforward K e s (0, v) =
      normalTangentShearCoefficient K L e clock hpoint s v • angularTangent L (clock s) +
        normalDirections L (clock s) (mappedTransverseDerivative K L e s v) := by
  rw [actualAmbientPushforward_normal K L e clock hpoint s v,
    normalTangentShearCoefficient_spec, map_smul, ← angularTangent_eq_mvfderiv]

/-- The sphere tangent supplied by native zeroDifferentialEquiv has exactly the source physical frame coordinates. -/
theorem sourceZeroDifferential_ambient (K : KnotType.Representative) (s : Circle) (w : E1 × E2) :
    mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → E4) (tubeMap K (s, (0 : E2)))
        (zeroDifferentialEquiv K s w) =
      mvfderiv (𝓡 1) (ambientPosition K) s w.1 + normalDirections K s w.2 := by
  have hcoe : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : KnotType.S3 → E4)
      (tubeMap K (s, (0 : E2))) :=
    (contMDiff_coe_sphere (E := E4) (n := 3) (m := ∞) (tubeMap K (s, 0))).mdifferentiableAt (by simp)
  have hK : MDifferentiableAt sourceModel (𝓡 3) (tubeMap K) (s, (0 : E2)) :=
    (tubeMap_contMDiff K).contMDiffAt.mdifferentiableAt (by simp)
  have h := mvfderiv_comp (s, (0 : E2)) hcoe hK
  change mvfderiv sourceModel (ambientTube K) (s, (0 : E2)) = _ at h
  have hw := congrArg (fun f : (E1 × E2) →L[ℝ] E4 => f w) h
  change mvfderiv sourceModel (ambientTube K) (s, (0 : E2)) w =
    mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → E4) (tubeMap K (s, (0 : E2)))
      (zeroDifferentialEquiv K s w) at hw
  exact hw.symm.trans (ambientTube_mvfderiv_zero K s w)

/-- For transverse input the exact source physical vector is its unchanged native normalDirections. -/
theorem sourceZeroDifferential_normal_ambient (K : KnotType.Representative) (s : Circle) (v : E2) :
    mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → E4) (tubeMap K (s, (0 : E2)))
      (zeroDifferentialEquiv K s (0, v)) = normalDirections K s v := by
  rw [sourceZeroDifferential_ambient, map_zero, zero_add]

/-- For native angular input the exact source physical vector is the unchanged angularTangent. -/
theorem sourceZeroDifferential_angular_ambient (K : KnotType.Representative) (s : Circle) :
    mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → E4) (tubeMap K (s, (0 : E2)))
      (zeroDifferentialEquiv K s (KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularDirection s, 0)) =
        angularTangent K s := by
  rw [sourceZeroDifferential_ambient, map_zero, add_zero, ← angularTangent_eq_mvfderiv]


/-- Source normal inclusion binding at the literal source knot point. -/
theorem sourceZeroDifferential_normal_ambient_corePoint (K : KnotType.Representative) (s : Circle) (v : E2) :
    mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → E4) (K s)
      (zeroDifferentialEquiv K s (0, v)) = normalDirections K s v := by
  have h := sourceZeroDifferential_normal_ambient K s v
  erw [KnotHolonomy.Family.KnotTubeMap.tubeMap_zero K s] at h
  exact h

/-- Source angular inclusion binding at the literal source knot point. -/
theorem sourceZeroDifferential_angular_ambient_corePoint (K : KnotType.Representative) (s : Circle) :
    mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → E4) (K s)
      (zeroDifferentialEquiv K s (KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularDirection s, 0)) =
        angularTangent K s := by
  have h := sourceZeroDifferential_angular_ambient K s
  erw [KnotHolonomy.Family.KnotTubeMap.tubeMap_zero K s] at h
  exact h
end KnotHolonomy.Handoff20261011.TargetActualMeridian.InverseDerivative
namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.ChartRows

/-- The three actual ordinary coordinate vectors as rows. -/
def coordinateRows (u v w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ![u j, v j, w j] i

/-- A literal leading 1, followed by the three original rows with a leading 0. -/
def liftRows (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => ![![1, 0, 0, 0] j,
    ![0, M 0 0, M 0 1, M 0 2] j,
    ![0, M 1 0, M 1 1, M 1 2] j,
    ![0, M 2 0, M 2 1, M 2 2] j] i

@[simp] private theorem liftRows_zero_zero (M : Matrix (Fin 3) (Fin 3) ℝ) :
    liftRows M 0 0 = 1 := rfl

@[simp] private theorem liftRows_zero_succ (M : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    liftRows M 0 j.succ = 0 := by
  fin_cases j <;> rfl

@[simp] private theorem liftRows_succ_zero (M : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    liftRows M i.succ 0 = 0 := by
  fin_cases i <;> rfl

@[simp] private theorem liftRows_succ_succ (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    liftRows M i.succ j.succ = M i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Adding the literal outward leading coordinate preserves the determinant. -/
theorem liftRows_det (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (liftRows M).det = M.det := by
  have hminor : (liftRows M).submatrix Fin.succ Fin.succ = M := by
    ext i j
    exact liftRows_succ_succ M i j
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [hminor]

/-- The same preservation statement for actual three coordinate rows. -/
theorem coordinateRows_lift_det (u v w : Fin 3 → ℝ) :
    (liftRows (coordinateRows u v w)).det = (coordinateRows u v w).det :=
  liftRows_det _

end KnotHolonomy.Handoff20261011.TargetActualMeridian.ChartRows

namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.CoordinateOrientation
open KnotHolonomy.Handoff20261011.TargetActualMeridian.ChartRows
local notation "R3" => (Fin 3 → ℝ)

private theorem coordinateRows_linearMap_factorization
    (L : R3 →ₗ[ℝ] R3) (u v w : R3) :
    coordinateRows (L u) (L v) (L w) =
      coordinateRows u v w * (LinearMap.toMatrix' L).transpose := by
  apply funext
  intro i
  rw [Matrix.mul_apply_eq_vecMul, Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]
  fin_cases i <;> rfl

/-- Native row coordinates transform by the determinant of the actual linear map. -/
theorem coordinateRows_linearMap_det
    (L : R3 →ₗ[ℝ] R3) (u v w : R3) :
    (coordinateRows (L u) (L v) (L w)).det =
      LinearMap.det L * (coordinateRows u v w).det := by
  rw [coordinateRows_linearMap_factorization, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix']
  exact mul_comm _ _

/-- The determinant identity for an actual continuous linear map in native R3 coordinates. -/
theorem coordinateRows_continuousLinearMap_det
    (L : R3 →L[ℝ] R3) (u v w : R3) :
    (coordinateRows (L u) (L v) (L w)).det =
      LinearMap.det L.toLinearMap * (coordinateRows u v w).det :=
  coordinateRows_linearMap_det L.toLinearMap u v w

/-- The actual final movie derivative, with no sign or derivative-output certificate input. -/
theorem coordinateRows_final_fderiv_det
    (Φ : TauCeti.Diffeotopy 𝓘(ℝ, R3) ∞ R3) (x u v w : R3) :
    (coordinateRows ((fderiv ℝ Φ.final x) u) ((fderiv ℝ Φ.final x) v)
      ((fderiv ℝ Φ.final x) w)).det =
        LinearMap.det (fderiv ℝ Φ.final x).toLinearMap * (coordinateRows u v w).det :=
  coordinateRows_continuousLinearMap_det (fderiv ℝ Φ.final x) u v w

end KnotHolonomy.Handoff20261011.TargetActualMeridian.CoordinateOrientation


namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.Tangent
open KnotHolonomy.Geometry.OrientedSphereChart

/-- The differential of the actual signed sphere embedding is injective. -/
theorem actual_native_mfderiv_injective (x : R3) :
    Injective (mfderiv 𝓘(ℝ, R3) (𝓡 3) embedding x) := by
  change Injective (mfderiv 𝓘(ℝ, R3) (𝓡 3) chartMap x)
  exact chartMap_isImmersion.mfderiv_injective (by simp) x

/-- Equal real dimensions turn the actual native differential into a surjection. -/
theorem actual_native_mfderiv_surjective (x : R3) :
    Surjective (mfderiv 𝓘(ℝ, R3) (𝓡 3) embedding x) := by
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, R3) x) =
      Module.finrank ℝ (TangentSpace (𝓡 3) (embedding x)) := by
    change Module.finrank ℝ (Fin 3 → ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
    simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (mfderiv 𝓘(ℝ, R3) (𝓡 3) embedding x).toLinearMap)).mp
      (actual_native_mfderiv_injective x)

/-- Every actual native sphere tangent vector has a domain tangent preimage. -/
theorem actual_native_tangent_supplier (x : R3)
    (v : TangentSpace (𝓡 3) (embedding x)) :
    ∃ u : R3, mfderiv 𝓘(ℝ, R3) (𝓡 3) embedding x u = v :=
  actual_native_mfderiv_surjective x v

end KnotHolonomy.Handoff20261011.TargetActualMeridian.Tangent

namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.NativeOrientation
open KnotHolonomy.Unknotting KnotHolonomy.Geometry
open KnotHolonomy.Family
open Movie Manifold
local instance : Fact (Module.finrank ℝ OrientedSphereChart.E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

variable (Φ : TauCeti.Diffeotopy 𝓘(ℝ, SphereChart.R3) ∞ SphereChart.R3)
  (K : Set SphereChart.R3) (hK : IsCompact K)
  (hfix : ∀ (t : unitInterval) (y : SphereChart.R3), y ∉ K → Φ (t, y) = y)

def pushedChartVector (x u : SphereChart.R3) : OrientedSphereChart.E4 :=
  mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → OrientedSphereChart.E4)
    ((positiveChartDiffeotopy Φ K hK hfix).final (OrientedSphereChart.embedding x))
    (mfderiv (𝓡 3) (𝓡 3) (positiveChartDiffeotopy Φ K hK hfix).final
      (OrientedSphereChart.embedding x)
      (mfderiv 𝓘(ℝ, SphereChart.R3) (𝓡 3) OrientedSphereChart.embedding x u))

theorem pushedChartVector_eq (x u : SphereChart.R3) :
    pushedChartVector Φ K hK hfix x u =
      OrientedSphereChart.ambientDerivative (Φ.final x) (fderiv ℝ Φ.final x u) := by
  let Ψ := positiveChartDiffeotopy Φ K hK hfix
  have hfun : (Subtype.val : KnotType.S3 → OrientedSphereChart.E4) ∘
      (Ψ.final ∘ OrientedSphereChart.embedding) =
      OrientedSphereChart.ambientMap ∘ Φ.final := by
    funext y
    change (Ψ.final (OrientedSphereChart.embedding y) : OrientedSphereChart.E4) = _
    rw [positiveChartDiffeotopy_final_embedding]
    rfl
  have hc : MDifferentiableAt (𝓡 3) 𝓘(ℝ, OrientedSphereChart.E4)
      (Subtype.val : KnotType.S3 → OrientedSphereChart.E4)
      (Ψ.final (OrientedSphereChart.embedding x)) :=
    ((contMDiff_coe_sphere (n := 3) (m := ∞) (Ψ.final (OrientedSphereChart.embedding x))).mdifferentiableAt (by simp))
  have hf := Ψ.final.mdifferentiable (by simp) (OrientedSphereChart.embedding x)
  have he := (OrientedSphereChart.embedding.contMDiff x).mdifferentiableAt (by simp)
  have h := mfderiv_congr (I := 𝓘(ℝ, SphereChart.R3))
    (I' := 𝓘(ℝ, OrientedSphereChart.E4)) (x := x) hfun
  rw [mfderiv_comp x hc (hf.comp x he), mfderiv_comp x hf he,
    mfderiv_eq_fderiv,
    fderiv_comp x ((OrientedSphereChart.ambientMap_contDiff).differentiable (by simp) (Φ.final x))
      (Φ.final.contDiff.differentiable (by simp) x),
    OrientedSphereChart.fderiv_ambientMap] at h
  have hu := congrArg (fun L : SphereChart.R3 →L[ℝ] OrientedSphereChart.E4 => L u) h
  exact hu


/-- The actual sphere inclusion sends the native chart tangent to the literal ambient derivative. -/
theorem inclusion_embedding_mfderiv_eq (x u : SphereChart.R3) :
    mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → OrientedSphereChart.E4)
      (OrientedSphereChart.embedding x)
      (mfderiv 𝓘(ℝ, SphereChart.R3) (𝓡 3) OrientedSphereChart.embedding x u) =
      OrientedSphereChart.ambientDerivative x u := by
  have hfun : (Subtype.val : KnotType.S3 → OrientedSphereChart.E4) ∘
      OrientedSphereChart.embedding = OrientedSphereChart.ambientMap := rfl
  have hc := ((contMDiff_coe_sphere (n := 3) (m := ∞)
    (OrientedSphereChart.embedding x)).mdifferentiableAt (by simp))
  have he := (OrientedSphereChart.embedding.contMDiff x).mdifferentiableAt (by simp)
  have h := mfderiv_congr (I := 𝓘(ℝ, SphereChart.R3))
    (I' := 𝓘(ℝ, OrientedSphereChart.E4)) (x := x) hfun
  rw [mfderiv_comp x hc he, mfderiv_eq_fderiv,
    OrientedSphereChart.fderiv_ambientMap] at h
  exact congrArg (fun L : SphereChart.R3 →L[ℝ] OrientedSphereChart.E4 => L u) h

/-- A literal native tangent vector after the actual final sphere derivative and sphere inclusion. -/
def pushedNativeVector (x : SphereChart.R3)
    (v : TangentSpace (𝓡 3) (OrientedSphereChart.embedding x)) : OrientedSphereChart.E4 :=
  mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → OrientedSphereChart.E4)
    ((positiveChartDiffeotopy Φ K hK hfix).final (OrientedSphereChart.embedding x))
    (mfderiv (𝓡 3) (𝓡 3) (positiveChartDiffeotopy Φ K hK hfix).final
      (OrientedSphereChart.embedding x) v)

@[simp] theorem pushedNativeVector_embedding (x u : SphereChart.R3) :
    pushedNativeVector Φ K hK hfix x
      (mfderiv 𝓘(ℝ, SphereChart.R3) (𝓡 3) OrientedSphereChart.embedding x u) =
      pushedChartVector Φ K hK hfix x u := rfl


private theorem coordinateRows_matrix_eq (u v w : SphereChart.R3) :
    ChartRows.coordinateRows u v w = ![u, v, w] := by
  ext i j
  fin_cases i <;> rfl

/-- Native row-frame positivity for the chart tangent vectors of the exact chosen sphere extension. -/
theorem chart_frame_det_pos_transport (x u v w : SphereChart.R3)
    (hsource : 0 < (KnotNormalOrientation.rowFrame (OrientedSphereChart.ambientMap x)
      (OrientedSphereChart.ambientDerivative x u) (OrientedSphereChart.ambientDerivative x v)
      (OrientedSphereChart.ambientDerivative x w)).det) :
    0 < (KnotNormalOrientation.rowFrame
      ((positiveChartDiffeotopy Φ K hK hfix).final (OrientedSphereChart.embedding x) : OrientedSphereChart.E4)
      (pushedChartVector Φ K hK hfix x u) (pushedChartVector Φ K hK hfix x v)
      (pushedChartVector Φ K hK hfix x w)).det := by
  have hrows : 0 < (ChartRows.coordinateRows u v w).det := by
    rw [coordinateRows_matrix_eq]
    rw [TargetPositivePushOffOrientation.ambientDerivative_rowFrame_det] at hsource
    exact (mul_pos_iff_of_pos_left (OrientedSphereChart.outwardFirstFrame_det_pos x)).mp hsource
  rw [positiveChartDiffeotopy_final_embedding, pushedChartVector_eq,
    pushedChartVector_eq, pushedChartVector_eq]
  change 0 < (KnotNormalOrientation.rowFrame (OrientedSphereChart.ambientMap (Φ.final x))
    (OrientedSphereChart.ambientDerivative (Φ.final x) (fderiv ℝ Φ.final x u))
    (OrientedSphereChart.ambientDerivative (Φ.final x) (fderiv ℝ Φ.final x v))
    (OrientedSphereChart.ambientDerivative (Φ.final x) (fderiv ℝ Φ.final x w))).det
  rw [TargetPositivePushOffOrientation.ambientDerivative_rowFrame_det,
    ← coordinateRows_matrix_eq, CoordinateOrientation.coordinateRows_final_fderiv_det]
  exact mul_pos (OrientedSphereChart.outwardFirstFrame_det_pos (Φ.final x))
    (mul_pos (EuclideanOrientation.spatialDerivative_det_pos Φ 1 x) hrows)

/-- Every actual native positive sphere tangent frame stays positive under the exact final movie.
The only frame hypothesis describes the source frame; no final sign or meridian certificate is input. -/
theorem native_frame_det_pos_transport (x : SphereChart.R3)
    (ns vs ts : TangentSpace (𝓡 3) (OrientedSphereChart.embedding x))
    (hsource : 0 < (KnotNormalOrientation.rowFrame (OrientedSphereChart.ambientMap x)
      (mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → OrientedSphereChart.E4)
        (OrientedSphereChart.embedding x) ns)
      (mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → OrientedSphereChart.E4)
        (OrientedSphereChart.embedding x) vs)
      (mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → OrientedSphereChart.E4)
        (OrientedSphereChart.embedding x) ts)).det) :
    0 < (KnotNormalOrientation.rowFrame
      ((positiveChartDiffeotopy Φ K hK hfix).final (OrientedSphereChart.embedding x) : OrientedSphereChart.E4)
      (pushedNativeVector Φ K hK hfix x ns) (pushedNativeVector Φ K hK hfix x vs)
      (pushedNativeVector Φ K hK hfix x ts)).det := by
  obtain ⟨u, rfl⟩ := Tangent.actual_native_tangent_supplier x ns
  obtain ⟨v, rfl⟩ := Tangent.actual_native_tangent_supplier x vs
  obtain ⟨w, rfl⟩ := Tangent.actual_native_tangent_supplier x ts
  simp only [inclusion_embedding_mfderiv_eq] at hsource
  simpa only [pushedNativeVector_embedding] using
    chart_frame_det_pos_transport Φ K hK hfix x u v w hsource

end KnotHolonomy.Handoff20261011.TargetActualMeridian.NativeOrientation

namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.ScalarDet

/-- The straight interpolation from a positive determinant matrix to the
positive orthogonal frame determined by its first column stays positive. -/
theorem interpolated_det_pos (a b c d n t : ℝ)
    (hn : 0 < n) (hsq : n ^ 2 = a ^ 2 + c ^ 2)
    (hdet : 0 < a * d - c * b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < (((1 - t) * a + t * (a / n)) * ((1 - t) * d + t * (a / n)) -
      ((1 - t) * b - t * (c / n)) * ((1 - t) * c + t * (c / n))) := by
  have hn0 : n ≠ 0 := ne_of_gt hn
  have htn : 0 ≤ t / n := div_nonneg ht0 (le_of_lt hn)
  have hfactor1 : 0 < (1 - t) + t / n := by
    by_cases ht : t < 1
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr ht) htn
    · have hteq : t = 1 := le_antisymm ht1 (le_of_not_gt ht)
      subst t
      simpa using (one_div_pos.mpr hn)
  have hfactor2 : 0 < (1 - t) * (a * d - c * b) + t * n := by
    by_cases ht : t < 1
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) hdet)
        (mul_nonneg ht0 (le_of_lt hn))
    · have hteq : t = 1 := le_antisymm ht1 (le_of_not_gt ht)
      subst t
      simpa using hn
  have hdiv : (a ^ 2 + c ^ 2) / n = n := by
    rw [← hsq]
    field_simp
  have hidentity :
      ((1 - t) * a + t * (a / n)) * ((1 - t) * d + t * (a / n)) -
        ((1 - t) * b - t * (c / n)) * ((1 - t) * c + t * (c / n)) =
      ((1 - t) + t / n) * ((1 - t) * (a * d - c * b) + t * n) := by
    calc
      _ = ((1 - t) + t / n) *
          ((1 - t) * (a * d - c * b) + t * ((a ^ 2 + c ^ 2) / n)) := by
            ring
      _ = _ := by rw [hdiv]
  rw [hidentity]
  exact mul_pos hfactor1 hfactor2

/-- A real two by two matrix with positive determinant has trivial kernel. -/
theorem kernel_eq_zero (a b c d x y : ℝ)
    (hdet : 0 < a * d - c * b)
    (hx : a * x + b * y = 0) (hy : c * x + d * y = 0) :
    x = 0 ∧ y = 0 := by
  have hdet0 : a * d - c * b ≠ 0 := ne_of_gt hdet
  have hprod1 : (a * d - c * b) * x = 0 := by
    linear_combination d * hx - b * hy
  have hprod2 : (a * d - c * b) * y = 0 := by
    linear_combination a * hy - c * hx
  exact ⟨(mul_eq_zero.mp hprod1).resolve_left hdet0,
    (mul_eq_zero.mp hprod2).resolve_left hdet0⟩

end KnotHolonomy.Handoff20261011.TargetActualMeridian.ScalarDet

namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.LinearCircle
open scoped unitInterval
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotExteriorPolarCoordinates

def eZero : E2 := WithLp.toLp 2 ![1, 0]
def eOne : E2 := WithLp.toLp 2 ![0, 1]

/-- Literal determinant in the frozen real/imaginary normal coordinates. -/
def det2 (A : E2 →L[ℝ] E2) : ℝ :=
  (A eZero) 0 * (A eOne) 1 - (A eZero) 1 * (A eOne) 0

theorem coordinates_expansion (x : E2) : x = x 0 • eZero + x 1 • eOne := by
  ext i
  fin_cases i <;> simp [eZero, eOne]

theorem linear_apply_zero (A : E2 →L[ℝ] E2) (x : E2) :
    (A x) 0 = (A eZero) 0 * x 0 + (A eOne) 0 * x 1 := by
  conv_lhs => rw [coordinates_expansion x, map_add, map_smul, map_smul]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem linear_apply_one (A : E2 →L[ℝ] E2) (x : E2) :
    (A x) 1 = (A eZero) 1 * x 0 + (A eOne) 1 * x 1 := by
  conv_lhs => rw [coordinates_expansion x, map_add, map_smul, map_smul]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem first_column_ne_zero (A : E2 →L[ℝ] E2) (hA : 0 < det2 A) : A eZero ≠ 0 := by
  intro h
  simp [det2, h] at hA

theorem norm_sq_coordinates (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  simp
  ring

/-- Unit phase is manufactured from the actual first column, never supplied. -/
def firstColumnPhase (A : E2 →L[ℝ] E2) (hA : 0 < det2 A) : Circle :=
  polarAngle ⟨A eZero, first_column_ne_zero A hA⟩

theorem firstColumnPhase_re (A : E2 →L[ℝ] E2) (hA : 0 < det2 A) :
    ((firstColumnPhase A hA : Circle) : ℂ).re = (A eZero) 0 / ‖A eZero‖ := by
  have h := congrArg (fun v : E2 => v 0)
    (circleCoordinates_polarAngle ⟨A eZero, first_column_ne_zero A hA⟩)
  simpa [firstColumnPhase, circleCoordinates_eq_re_im, div_eq_mul_inv, mul_comm] using h

theorem firstColumnPhase_im (A : E2 →L[ℝ] E2) (hA : 0 < det2 A) :
    ((firstColumnPhase A hA : Circle) : ℂ).im = (A eZero) 1 / ‖A eZero‖ := by
  have h := congrArg (fun v : E2 => v 1)
    (circleCoordinates_polarAngle ⟨A eZero, first_column_ne_zero A hA⟩)
  simpa [firstColumnPhase, circleCoordinates_eq_re_im, div_eq_mul_inv, mul_comm] using h

/-- The literal rotation map in the frozen real/imaginary coordinates. -/
def phaseRotation (u : Circle) (x : E2) : E2 :=
  WithLp.toLp 2 ![((u : ℂ).re * x 0 - (u : ℂ).im * x 1),
    ((u : ℂ).im * x 0 + (u : ℂ).re * x 1)]

theorem phaseRotation_continuous (u : Circle) : Continuous (phaseRotation u) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).sub
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))
  · exact (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).add
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))

theorem phaseRotation_circleCoordinates (u z : Circle) :
    phaseRotation u (circleCoordinates z) = circleCoordinates (u * z) := by
  rw [circleCoordinates_eq_re_im, circleCoordinates_eq_re_im, Circle.coe_mul]
  ext i
  fin_cases i
  · simp [phaseRotation, Complex.mul_re]
  · simp [phaseRotation, Complex.mul_im, add_comm]

/-- Explicit affine interpolation. In the first-column frame this is the
triangular interpolation with both diagonal entries positive. -/
def affineInterpolation (A : E2 →L[ℝ] E2) (hA : 0 < det2 A) (t : ℝ) (x : E2) : E2 :=
  (1 - t) • A x + t • phaseRotation (firstColumnPhase A hA) x

theorem affineInterpolation_coordinate_zero (A : E2 →L[ℝ] E2) (hA : 0 < det2 A)
    (t : ℝ) (x : E2) :
    affineInterpolation A hA t x 0 =
      ((1 - t) * (A eZero) 0 + t * ((A eZero) 0 / ‖A eZero‖)) * x 0 +
        ((1 - t) * (A eOne) 0 - t * ((A eZero) 1 / ‖A eZero‖)) * x 1 := by
  change (1 - t) * (A x) 0 + t * (phaseRotation (firstColumnPhase A hA) x) 0 = _
  rw [linear_apply_zero A x]
  simp [phaseRotation, firstColumnPhase_re, firstColumnPhase_im]
  ring

theorem affineInterpolation_coordinate_one (A : E2 →L[ℝ] E2) (hA : 0 < det2 A)
    (t : ℝ) (x : E2) :
    affineInterpolation A hA t x 1 =
      ((1 - t) * (A eZero) 1 + t * ((A eZero) 1 / ‖A eZero‖)) * x 0 +
        ((1 - t) * (A eOne) 1 + t * ((A eZero) 0 / ‖A eZero‖)) * x 1 := by
  change (1 - t) * (A x) 1 + t * (phaseRotation (firstColumnPhase A hA) x) 1 = _
  rw [linear_apply_one A x]
  simp [phaseRotation, firstColumnPhase_re, firstColumnPhase_im]
  ring

/-- Every interpolation map avoids zero on the whole punctured native E2. -/
theorem affineInterpolation_ne_zero (A : E2 →L[ℝ] E2) (hA : 0 < det2 A)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : E2) (hx : x ≠ 0) :
    affineInterpolation A hA t x ≠ 0 := by
  have hn : 0 < ‖A eZero‖ := norm_pos_iff.mpr (first_column_ne_zero A hA)
  have hd := ScalarDet.interpolated_det_pos
    ((A eZero) 0) ((A eOne) 0) ((A eZero) 1) ((A eOne) 1)
    ‖A eZero‖ t hn (norm_sq_coordinates (A eZero)) hA ht0 ht1
  intro he
  have h0 := congrArg (fun v : E2 => v 0) he
  have h1 := congrArg (fun v : E2 => v 1) he
  change affineInterpolation A hA t x 0 = 0 at h0
  change affineInterpolation A hA t x 1 = 0 at h1
  rw [affineInterpolation_coordinate_zero] at h0
  rw [affineInterpolation_coordinate_one] at h1
  obtain ⟨hx0, hx1⟩ := ScalarDet.kernel_eq_zero
    ((1 - t) * (A eZero) 0 + t * ((A eZero) 0 / ‖A eZero‖))
    ((1 - t) * (A eOne) 0 - t * ((A eZero) 1 / ‖A eZero‖))
    ((1 - t) * (A eZero) 1 + t * ((A eZero) 1 / ‖A eZero‖))
    ((1 - t) * (A eOne) 1 + t * ((A eZero) 0 / ‖A eZero‖))
    (x 0) (x 1) (by nlinarith [hd]) h0 h1
  apply hx
  ext i
  fin_cases i
  · simpa using hx0
  · simpa using hx1

theorem circleCoordinates_ne_zero (z : Circle) : circleCoordinates z ≠ 0 := by
  intro he
  have hn := circleCoordinates_norm z
  rw [he, norm_zero] at hn
  norm_num at hn

/-- The original linear image circle in the actual punctured normal plane. -/
def linearCircleMap (A : E2 →L[ℝ] E2) (hA : 0 < det2 A) : C(Circle, NonzeroPlane) where
  toFun z := ⟨A (circleCoordinates z), by
    have h := affineInterpolation_ne_zero A hA 0 (by norm_num) (by norm_num)
      (circleCoordinates z) (circleCoordinates_ne_zero z)
    change A (circleCoordinates z) ≠ 0
    simpa [affineInterpolation] using h⟩
  continuous_toFun := (A.continuous.comp circleCoordinates_contMDiff.continuous).subtype_mk _

/-- A positively oriented rotation of the native actual unit circle. -/
def phaseCircleMap (u : Circle) : C(Circle, NonzeroPlane) where
  toFun z := ⟨circleCoordinates (u * z), circleCoordinates_ne_zero _⟩
  continuous_toFun := (circleCoordinates_contMDiff.continuous.comp
    (continuous_const.mul continuous_id)).subtype_mk _

/-- Explicit positive-diagonal linear-to-unit-phase circle homotopy. -/
def linearCircleHomotopy (A : E2 →L[ℝ] E2) (hA : 0 < det2 A) :
    (linearCircleMap A hA).Homotopy (phaseCircleMap (firstColumnPhase A hA)) where
  toFun q := ⟨affineInterpolation A hA (q.1 : ℝ) (circleCoordinates q.2),
    affineInterpolation_ne_zero A hA (q.1 : ℝ) q.1.property.1 q.1.property.2
      (circleCoordinates q.2) (circleCoordinates_ne_zero _)⟩
  continuous_toFun := by
    have ht : Continuous (fun q : I × Circle => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun q : I × Circle => circleCoordinates q.2) :=
      circleCoordinates_contMDiff.continuous.comp continuous_snd
    exact (((continuous_const.sub ht).smul (A.continuous.comp hx)).add
      (ht.smul ((phaseRotation_continuous _).comp hx))).subtype_mk _
  map_zero_left z := by
    apply Subtype.ext
    simp [affineInterpolation, linearCircleMap]
  map_one_left z := by
    apply Subtype.ext
    simp [affineInterpolation, phaseCircleMap, phaseRotation_circleCoordinates]

/-- General algebra positivity is the only input; phase and homotopy are outputs. -/
theorem linearCircle_homotopic_phase (A : E2 →L[ℝ] E2) (hA : 0 < det2 A) :
    (linearCircleMap A hA).Homotopic (phaseCircleMap (firstColumnPhase A hA)) :=
  ⟨linearCircleHomotopy A hA⟩

end KnotHolonomy.Handoff20261011.TargetActualMeridian.LinearCircle






namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.LinearNorm

open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Handoff20261011

/-- The actual positive linear-circle interpolation stays within the sum
of its operator norm and the unit endpoint radius. -/
theorem linearCircleHomotopy_norm_le_add_one
    (A : E2 →L[ℝ] E2) (hA : 0 < LinearCircle.det2 A)
    (p : unitInterval × Circle) :
    ‖(LinearCircle.linearCircleHomotopy A hA p : E2)‖ ≤ ‖A‖ + 1 := by
  change ‖LinearCircle.affineInterpolation A hA (p.1 : ℝ)
    (circleCoordinates p.2)‖ ≤ ‖A‖ + 1
  have ht : 0 ≤ (p.1 : ℝ) := p.1.property.1
  have ht1 : (p.1 : ℝ) ≤ 1 := p.1.property.2
  have hcoef : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr ht1
  have hlinear : ‖A (circleCoordinates p.2)‖ ≤ ‖A‖ := by
    simpa only [circleCoordinates_norm, mul_one] using A.le_opNorm (circleCoordinates p.2)
  have hrotation :
      ‖LinearCircle.phaseRotation (LinearCircle.firstColumnPhase A hA)
        (circleCoordinates p.2)‖ = 1 := by
    rw [LinearCircle.phaseRotation_circleCoordinates, circleCoordinates_norm]
  calc
    ‖LinearCircle.affineInterpolation A hA (p.1 : ℝ) (circleCoordinates p.2)‖
      ≤ ‖(1 - (p.1 : ℝ)) • A (circleCoordinates p.2)‖ +
        ‖(p.1 : ℝ) • LinearCircle.phaseRotation
          (LinearCircle.firstColumnPhase A hA) (circleCoordinates p.2)‖ :=
      norm_add_le _ _
    _ = (1 - (p.1 : ℝ)) * ‖A (circleCoordinates p.2)‖ + (p.1 : ℝ) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hcoef, abs_of_nonneg ht, hrotation, mul_one]
    _ ≤ (1 - (p.1 : ℝ)) * ‖A‖ + (p.1 : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hlinear hcoef) le_rfl
    _ ≤ ‖A‖ + 1 := by nlinarith [norm_nonneg A]

end KnotHolonomy.Handoff20261011.TargetActualMeridian.LinearNorm


namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.ScaledTube
open KnotHolonomy.Unknotting KnotHolonomy.Family
open KnotNormalTwoFrame KnotBoundaryTorus KnotExteriorPolarCoordinates
open KnotTubeMap KnotTubularNeighborhood
open LinearCircle LinearNorm Tube

/-- Literal positive scaling of an existing actual punctured-plane circle map. -/
def scaledPuncturedCircleMap (f : C(Circle, NonzeroPlane)) (ε : ℝ) : C(Circle, E2) where
  toFun z := ε • (f z : E2)
  continuous_toFun := (continuous_const : Continuous (fun _ : Circle => ε)).smul
    (continuous_subtype_val.comp f.continuous)

/-- Scale the already proved actual affine homotopy; its geometry is unchanged. -/
def scaledLinearCircleHomotopy (A : E2 →L[ℝ] E2) (hA : 0 < det2 A) (ε : ℝ) :
    (scaledPuncturedCircleMap (linearCircleMap A hA) ε).Homotopy
      (scaledPuncturedCircleMap (phaseCircleMap (firstColumnPhase A hA)) ε) where
  toFun p := ε • (linearCircleHomotopy A hA p : E2)
  continuous_toFun := (continuous_const : Continuous (fun _ : unitInterval × Circle => ε)).smul
    (continuous_subtype_val.comp (linearCircleHomotopy A hA).continuous)
  map_zero_left z :=
    congrArg (fun v : NonzeroPlane => ε • (v : E2))
      ((linearCircleHomotopy A hA).map_zero_left z)
  map_one_left z :=
    congrArg (fun v : NonzeroPlane => ε • (v : E2))
      ((linearCircleHomotopy A hA).map_one_left z)

/-- Positive scaling preserves the old whole-homotopy origin avoidance. -/
theorem scaledLinearCircleHomotopy_ne_zero (A : E2 →L[ℝ] E2) (hA : 0 < det2 A)
    (ε : ℝ) (hε : 0 < ε) (p : unitInterval × Circle) :
    scaledLinearCircleHomotopy A hA ε p ≠ 0 :=
  smul_ne_zero hε.ne' (linearCircleHomotopy A hA p).property

/-- The operator-norm radius choice keeps every scaled homotopy value inside the old tube. -/
theorem scaledLinearCircleHomotopy_norm_le_radius (L : KnotType.Representative)
    (A : E2 →L[ℝ] E2) (hA : 0 < det2 A) (ε : ℝ) (hε : 0 < ε)
    (hεL : ε ≤ tubeRadius L / (‖A‖ + 1)) (p : unitInterval × Circle) :
    ‖scaledLinearCircleHomotopy A hA ε p‖ ≤ tubeRadius L := by
  have hden : 0 < ‖A‖ + 1 := by positivity
  change ‖ε • (linearCircleHomotopy A hA p : E2)‖ ≤ tubeRadius L
  rw [norm_smul, Real.norm_of_nonneg hε.le]
  calc
    ε * ‖(linearCircleHomotopy A hA p : E2)‖ ≤ ε * (‖A‖ + 1) :=
      mul_le_mul_of_nonneg_left (linearCircleHomotopy_norm_le_add_one A hA p) hε.le
    _ ≤ tubeRadius L := (le_div_iff₀ hden).mp hεL

/-- The actual ε-scaled linear source circle in the unchanged target native tube. -/
def scaledLinearTubeStartMap (L : KnotType.Representative) (q : C(Circle, Circle))
    (A : E2 →L[ℝ] E2) (hA : 0 < det2 A) (ε : ℝ) (hε : 0 < ε)
    (hεL : ε ≤ tubeRadius L / (‖A‖ + 1)) : C(Circle, KnotComplement.Complement L) :=
  tubeComplementMap L q (scaledPuncturedCircleMap (linearCircleMap A hA) ε)
    (fun z => (scaledLinearCircleHomotopy A hA ε).map_zero_left z ▸
      scaledLinearCircleHomotopy_ne_zero A hA ε hε (0, z))
    (fun z => (scaledLinearCircleHomotopy A hA ε).map_zero_left z ▸
      scaledLinearCircleHomotopy_norm_le_radius L A hA ε hε hεL (0, z))

/-- The actual ε-radius first-column-phase source circle in the unchanged target native tube. -/
def scaledLinearTubeEndMap (L : KnotType.Representative) (q : C(Circle, Circle))
    (A : E2 →L[ℝ] E2) (hA : 0 < det2 A) (ε : ℝ) (hε : 0 < ε)
    (hεL : ε ≤ tubeRadius L / (‖A‖ + 1)) : C(Circle, KnotComplement.Complement L) :=
  tubeComplementMap L q (scaledPuncturedCircleMap (phaseCircleMap (firstColumnPhase A hA)) ε)
    (fun z => (scaledLinearCircleHomotopy A hA ε).map_one_left z ▸
      scaledLinearCircleHomotopy_ne_zero A hA ε hε (1, z))
    (fun z => (scaledLinearCircleHomotopy A hA ε).map_one_left z ▸
      scaledLinearCircleHomotopy_norm_le_radius L A hA ε hε hεL (1, z))

@[simp] theorem scaledLinearTubeStartMap_apply_coe (L : KnotType.Representative)
    (q : C(Circle, Circle)) (A : E2 →L[ℝ] E2) (hA : 0 < det2 A)
    (ε : ℝ) (hε : 0 < ε) (hεL : ε ≤ tubeRadius L / (‖A‖ + 1)) (z : Circle) :
    (scaledLinearTubeStartMap L q A hA ε hε hεL z : KnotType.S3) =
      tubeMap L (q z, ε • A (circleCoordinates z)) := rfl

@[simp] theorem scaledLinearTubeEndMap_apply_coe (L : KnotType.Representative)
    (q : C(Circle, Circle)) (A : E2 →L[ℝ] E2) (hA : 0 < det2 A)
    (ε : ℝ) (hε : 0 < ε) (hεL : ε ≤ tubeRadius L / (‖A‖ + 1)) (z : Circle) :
    (scaledLinearTubeEndMap L q A hA ε hε hεL z : KnotType.S3) =
      tubeMap L (q z, ε • circleCoordinates (firstColumnPhase A hA * z)) := rfl

/-- The genuine positive-linear homotopy is now an actual complement homotopy.
Only positive determinant and an explicit operator-norm radius bound are inputs. -/
def positiveLinearTubeHomotopy (L : KnotType.Representative) (q : C(Circle, Circle))
    (A : E2 →L[ℝ] E2) (hA : 0 < det2 A) (ε : ℝ) (hε : 0 < ε)
    (hεL : ε ≤ tubeRadius L / (‖A‖ + 1)) :
    (scaledLinearTubeStartMap L q A hA ε hε hεL).Homotopy
      (scaledLinearTubeEndMap L q A hA ε hε hεL) :=
  transverseTubeHomotopy L q
    (scaledPuncturedCircleMap (linearCircleMap A hA) ε)
    (scaledPuncturedCircleMap (phaseCircleMap (firstColumnPhase A hA)) ε)
    (scaledLinearCircleHomotopy A hA ε)
    (scaledLinearCircleHomotopy_ne_zero A hA ε hε)
    (scaledLinearCircleHomotopy_norm_le_radius L A hA ε hε hεL)

@[simp] theorem positiveLinearTubeHomotopy_apply_coe (L : KnotType.Representative)
    (q : C(Circle, Circle)) (A : E2 →L[ℝ] E2) (hA : 0 < det2 A)
    (ε : ℝ) (hε : 0 < ε) (hεL : ε ≤ tubeRadius L / (‖A‖ + 1))
    (p : unitInterval × Circle) :
    (positiveLinearTubeHomotopy L q A hA ε hε hεL p : KnotType.S3) =
      tubeMap L (q p.2, ε • (linearCircleHomotopy A hA p : E2)) := rfl

end KnotHolonomy.Handoff20261011.TargetActualMeridian.ScaledTube

namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.InverseDerivative
open Manifold
open KnotHolonomy.Unknotting KnotHolonomy.Family
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood KnotTubeOrientation
open KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Exact native chain rule at the literal knot core, using the genuine sphere derivative of e. -/
theorem actualAmbientPushforward_comp_corePoint (K : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ KnotType.S3) (s : Circle) (w : E1 × E2) :
    actualAmbientPushforward K e s w =
      mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → E4) (e (K s))
        (mfderiv (𝓡 3) (𝓡 3) e (K s) (zeroDifferentialEquiv K s w)) := by
  have hcoe : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : KnotType.S3 → E4)
      (e (K s)) :=
    (contMDiff_coe_sphere (E := E4) (n := 3) (m := ∞) (e (K s))).mdifferentiableAt (by simp)
  have he : MDifferentiableAt (𝓡 3) (𝓡 3) e (K s) :=
    e.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have h := mvfderiv_comp (K s) hcoe he
  have hw := congrArg (fun f : TangentSpace (𝓡 3) (K s) →L[ℝ] E4 =>
    f (zeroDifferentialEquiv K s w)) h
  change mvfderiv (𝓡 3) (fun x : KnotType.S3 => (e x : E4)) (K s)
      (zeroDifferentialEquiv K s w) = _ at hw
  unfold actualAmbientPushforward
  erw [KnotHolonomy.Family.KnotTubeMap.tubeMap_zero K s]
  exact hw

/-- The actual source angular tangent is pushed by the actual native angularScale of the clock. -/
theorem actualAmbientPushforward_angular_scale (K L : KnotType.Representative)
    (e : KnotType.S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ KnotType.S3)
    (clock : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle)
    (hpoint : ∀ z : Circle, e (K z) = L (clock z)) (s : Circle) :
    actualAmbientPushforward K e s (angularDirection s, 0) =
      angularScale clock s • angularTangent L (clock s) := by
  rw [actualAmbientPushforward_full K L e s (clock s) (hpoint s),
    fullMappedDerivativeEquiv_tangent]
  change mvfderiv (𝓡 1) (ambientPosition L) (clock s)
      (mfderiv (𝓡 1) (𝓡 1) clock s (angularDirection s)) +
      normalDirections L (clock s) 0 = _
  rw [mfderiv_angularDirection, map_smul, map_zero, add_zero,
    ← KnotHolonomy.Family.KnotNormalFrame.angularTangent_eq_mvfderiv]

end KnotHolonomy.Handoff20261011.TargetActualMeridian.InverseDerivative


namespace KnotHolonomy.Handoff20261011.TargetActualMeridian
open KnotHolonomy.Unknotting KnotHolonomy.Family
open KnotNormalFrame KnotNormalTwoFrame KnotNormalOrientation KnotTubeMap KnotTubularNeighborhood
open KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization
open TargetConvention

/-- The actual target tangent shear coefficient of the unchanged native normal coordinates. -/
def actualNormalShearCoefficient (m : ℕ) (hm : 2 ≤ m) (v : E2) : ℝ :=
  InverseDerivative.normalTangentShearCoefficient
    (OrientedDoubleTwistEmbedding.actualRepresentative m) (sourceEndpointRepresentative m)
    (actualEndpointSphereDiffeomorph m hm) (TwoBoxSourceClock.sourceDiffeomorph m)
    (actualEndpointSphereDiffeomorph_pointwise m hm) 1 v

/-- Native sphere-to-ambient pushforward of the actual source normal tangent. -/
def actualNormalPushforward (m : ℕ) (hm : 2 ≤ m) (v : E2) : E4 :=
  InverseDerivative.actualAmbientPushforward (OrientedDoubleTwistEmbedding.actualRepresentative m)
    (actualEndpointSphereDiffeomorph m hm) 1 (0, v)

theorem actualNormalPushforward_coordinates (m : ℕ) (hm : 2 ≤ m) (v : E2) :
    actualNormalPushforward m hm v =
      actualNormalShearCoefficient m hm v • angularTangent (sourceEndpointRepresentative m) 1 +
        normalDirections (sourceEndpointRepresentative m) 1 (actualTransverseDerivative m hm v) := by
  have h := InverseDerivative.actualAmbientPushforward_normal_shear
    (OrientedDoubleTwistEmbedding.actualRepresentative m) (sourceEndpointRepresentative m)
    (actualEndpointSphereDiffeomorph m hm) (TwoBoxSourceClock.sourceDiffeomorph m)
    (actualEndpointSphereDiffeomorph_pointwise m hm) 1 v
  rw [Clock.sourceDiffeomorph_one] at h
  exact h

/-- Native sphere-to-ambient pushforward of the actual positive angular source tangent. -/
def actualAngularPushforward (m : ℕ) (hm : 2 ≤ m) : E4 :=
  InverseDerivative.actualAmbientPushforward (OrientedDoubleTwistEmbedding.actualRepresentative m)
    (actualEndpointSphereDiffeomorph m hm) 1 (angularDirection 1, 0)

theorem actualAngularPushforward_coordinates (m : ℕ) (hm : 2 ≤ m) :
    actualAngularPushforward m hm =
      angularScale (TwoBoxSourceClock.sourceDiffeomorph m) 1 • angularTangent (sourceEndpointRepresentative m) 1 := by
  have h := InverseDerivative.actualAmbientPushforward_angular_scale
    (OrientedDoubleTwistEmbedding.actualRepresentative m) (sourceEndpointRepresentative m)
    (actualEndpointSphereDiffeomorph m hm) (TwoBoxSourceClock.sourceDiffeomorph m)
    (actualEndpointSphereDiffeomorph_pointwise m hm) 1
  rw [Clock.sourceDiffeomorph_one] at h
  exact h

/-- Literal actual pushed normal frame, with the endpoint position supplied by the exact core equation. -/
def actualPushedNormalFrame (m : ℕ) (hm : 2 ≤ m) : Matrix (Fin 4) (Fin 4) ℝ :=
  rowFrame (ambientPosition (sourceEndpointRepresentative m) 1)
    (actualNormalPushforward m hm LinearCircle.eZero) (actualNormalPushforward m hm LinearCircle.eOne)
    (actualAngularPushforward m hm)

/-- The actual native normal-coordinate determinant is isolated with only genuine clock and frame factors. -/
theorem actualPushedNormalFrame_det (m : ℕ) (hm : 2 ≤ m) :
    (actualPushedNormalFrame m hm).det =
      (angularScale (TwoBoxSourceClock.sourceDiffeomorph m) 1 *
        ‖angularTangent (sourceEndpointRepresentative m) 1‖) * LinearCircle.det2 (actualTransverseDerivative m hm) := by
  unfold actualPushedNormalFrame
  rw [actualNormalPushforward_coordinates, actualNormalPushforward_coordinates,
    actualAngularPushforward_coordinates, normalDirections_apply, normalDirections_apply]
  conv_lhs => rw [angularTangent_eq_norm_smul_unitTangent]
  simp only [smul_smul]
  rw [add_comm ((actualNormalShearCoefficient m hm LinearCircle.eZero *
      ‖angularTangent (sourceEndpointRepresentative m) 1‖) • unitTangent (sourceEndpointRepresentative m) 1),
    add_comm ((actualNormalShearCoefficient m hm LinearCircle.eOne *
      ‖angularTangent (sourceEndpointRepresentative m) 1‖) • unitTangent (sourceEndpointRepresentative m) 1),
    Shear.rowFrame_normal_shear_det, Shear.rowFrame_tangent_cycle_det, unitFrame_det]
  simp only [mul_one, LinearCircle.det2]

end KnotHolonomy.Handoff20261011.TargetActualMeridian
namespace KnotHolonomy.Handoff20261011.TargetActualMeridian
open KnotHolonomy.Unknotting KnotHolonomy.Family
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood KnotTubeOrientation
open TargetConvention TargetCanonicalMeridian TargetCanonicalMeridian.Annular

/-- The same already-produced radius also supplies the positive-linear tube homotopy's operator-norm bound. -/
theorem actualComparisonRadius_le_linear_bound (m : ℕ) (hm : 2 ≤ m) :
    actualComparisonRadius m hm ≤
      tubeRadius (sourceEndpointRepresentative m) / (‖actualTransverseDerivative m hm‖ + 1) :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

theorem actualComparisonRadius_le_endpoint (m : ℕ) (hm : 2 ≤ m) :
    actualComparisonRadius m hm ≤ tubeRadius (sourceEndpointRepresentative m) := by
  have hden : 0 < ‖actualTransverseDerivative m hm‖ + 1 := by positivity
  have hb := (le_div_iff₀ hden).mp (actualComparisonRadius_le_linear_bound m hm)
  nlinarith [norm_nonneg (actualTransverseDerivative m hm), actualComparisonRadius_pos m hm]

/-- The same concrete small radius is valid in the endpoint's unchanged native normal annulus. -/
def actualComparisonEndpointRadius (m : ℕ) (hm : 2 ≤ m) :
    PositiveTubeRadius (sourceEndpointRepresentative m) :=
  ⟨actualComparisonRadius m hm, actualComparisonRadius_pos m hm, actualComparisonRadius_le_endpoint m hm⟩

/-- The unchanged canonical endpoint circle is kept as the endpoint of the later genuine homotopy. -/
def endpointCanonicalCircleMap (m : ℕ) : C(Circle, KnotComplement.Complement (sourceEndpointRepresentative m)) :=
  radiusCircleMap (normalAnnulusMap (sourceEndpointRepresentative m) 1)
    (canonicalTubeRadiusPoint (sourceEndpointRepresentative m))

/-- Every literal constant phase at the actual small radius joins the unchanged canonical endpoint circle. -/
def actualEndpointPhaseAnnularHomotopy (m : ℕ) (hm : 2 ≤ m) (u : Circle) :
    (PositiveAnnular.phasePositiveCircleMap (normalAnnulusMap (sourceEndpointRepresentative m) 1)
      (actualComparisonEndpointRadius m hm) u).Homotopy (endpointCanonicalCircleMap m) :=
  PositiveAnnular.positivePhaseRadiusHomotopy _ (actualComparisonEndpointRadius m hm)
    (canonicalTubeRadiusPoint (sourceEndpointRepresentative m)) u

end KnotHolonomy.Handoff20261011.TargetActualMeridian
namespace KnotHolonomy.Handoff20261011.TargetActualMeridian.NativeOrientation
open KnotHolonomy.Unknotting KnotHolonomy.Geometry KnotHolonomy.Family
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubeOrientation
open Movie

/-- The actual source native normal-normal-angular frame remains positive under
    the exact chosen whole movie. The only inputs are m and 2 ≤ m. -/
theorem actual_native_frame_det_pos (m : ℕ) (hm : 2 ≤ m) :
    0 < (KnotNormalOrientation.rowFrame
      ((actualChartSphereMovie m hm).final
        (OrientedDoubleTwistEmbedding.actualRepresentative m 1) : OrientedSphereChart.E4)
      (pushedNativeVector (actualSpaceMovie m hm) (actualSpaceMovieSupport m hm)
        (actualSpaceMovieSupport_compact m hm) (actualSpaceMovie_fixed_off_support m hm)
        (DoubleTwistCurve.circleCurve m 1)
        (zeroDifferentialEquiv (OrientedDoubleTwistEmbedding.actualRepresentative m) 1
          (0, normalBasisZero)))
      (pushedNativeVector (actualSpaceMovie m hm) (actualSpaceMovieSupport m hm)
        (actualSpaceMovieSupport_compact m hm) (actualSpaceMovie_fixed_off_support m hm)
        (DoubleTwistCurve.circleCurve m 1)
        (zeroDifferentialEquiv (OrientedDoubleTwistEmbedding.actualRepresentative m) 1
          (0, normalBasisOne)))
      (pushedNativeVector (actualSpaceMovie m hm) (actualSpaceMovieSupport m hm)
        (actualSpaceMovieSupport_compact m hm) (actualSpaceMovie_fixed_off_support m hm)
        (DoubleTwistCurve.circleCurve m 1)
        (zeroDifferentialEquiv (OrientedDoubleTwistEmbedding.actualRepresentative m) 1
          (KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularDirection 1, 0)))).det := by
  let K := OrientedDoubleTwistEmbedding.actualRepresentative m
  let x := DoubleTwistCurve.circleCurve m 1
  have hN : normalDirections K 1 normalBasisZero = unitNormal K 1 := by
    simp [normalDirections_apply, normalBasisZero]
  have hV : normalDirections K 1 normalBasisOne = secondNormal K 1 := by
    simp [normalDirections_apply, normalBasisOne]
  have hsource : 0 < (KnotNormalOrientation.rowFrame (OrientedSphereChart.ambientMap x)
      (mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → OrientedSphereChart.E4)
        (OrientedSphereChart.embedding x) (zeroDifferentialEquiv K 1 (0, normalBasisZero)))
      (mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → OrientedSphereChart.E4)
        (OrientedSphereChart.embedding x) (zeroDifferentialEquiv K 1 (0, normalBasisOne)))
      (mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → OrientedSphereChart.E4)
        (OrientedSphereChart.embedding x) (zeroDifferentialEquiv K 1
          (KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularDirection 1, 0)))).det := by
    change 0 < (KnotNormalOrientation.rowFrame (ambientPosition K 1)
      (mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → OrientedSphereChart.E4)
        (K 1) (zeroDifferentialEquiv K 1 (0, normalBasisZero)))
      (mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → OrientedSphereChart.E4)
        (K 1) (zeroDifferentialEquiv K 1 (0, normalBasisOne)))
      (mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → OrientedSphereChart.E4)
        (K 1) (zeroDifferentialEquiv K 1
          (KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularDirection 1, 0)))).det
    rw [InverseDerivative.sourceZeroDifferential_normal_ambient_corePoint,
      InverseDerivative.sourceZeroDifferential_normal_ambient_corePoint,
      InverseDerivative.sourceZeroDifferential_angular_ambient_corePoint,
      hN, hV, Shear.rowFrame_tangent_cycle_det]
    exact KnotNormalOrientation.tangentFrame_det_pos K 1
  exact native_frame_det_pos_transport (actualSpaceMovie m hm) (actualSpaceMovieSupport m hm)
    (actualSpaceMovieSupport_compact m hm) (actualSpaceMovie_fixed_off_support m hm) x
    (zeroDifferentialEquiv K 1 (0, normalBasisZero))
    (zeroDifferentialEquiv K 1 (0, normalBasisOne))
    (zeroDifferentialEquiv K 1
      (KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularDirection 1, 0))
    hsource

end KnotHolonomy.Handoff20261011.TargetActualMeridian.NativeOrientation


namespace KnotHolonomy.Handoff20261011.TargetActualMeridian
open KnotHolonomy.Unknotting KnotHolonomy.Geometry KnotHolonomy.Family
open KnotNormalFrame KnotNormalTwoFrame KnotNormalOrientation KnotTubeMap KnotTubularNeighborhood
open KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization
open TargetConvention

/-- The native actual frame sign comes from the actual identity-start movie, not a sign certificate. -/
theorem actualPushedNormalFrame_det_pos (m : ℕ) (hm : 2 ≤ m) :
    0 < (actualPushedNormalFrame m hm).det := by
  have h := NativeOrientation.actual_native_frame_det_pos m hm
  change 0 < (rowFrame
    (actualEndpointSphereDiffeomorph m hm (OrientedDoubleTwistEmbedding.actualRepresentative m 1) : E4)
    (mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → E4)
      (actualEndpointSphereDiffeomorph m hm (OrientedDoubleTwistEmbedding.actualRepresentative m 1))
      (mfderiv (𝓡 3) (𝓡 3) (actualEndpointSphereDiffeomorph m hm)
        (OrientedDoubleTwistEmbedding.actualRepresentative m 1)
        (zeroDifferentialEquiv (OrientedDoubleTwistEmbedding.actualRepresentative m) 1
          (0, LinearCircle.eZero))))
    (mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → E4)
      (actualEndpointSphereDiffeomorph m hm (OrientedDoubleTwistEmbedding.actualRepresentative m 1))
      (mfderiv (𝓡 3) (𝓡 3) (actualEndpointSphereDiffeomorph m hm)
        (OrientedDoubleTwistEmbedding.actualRepresentative m 1)
        (zeroDifferentialEquiv (OrientedDoubleTwistEmbedding.actualRepresentative m) 1
          (0, LinearCircle.eOne))))
    (mvfderiv (𝓡 3) (Subtype.val : KnotType.S3 → E4)
      (actualEndpointSphereDiffeomorph m hm (OrientedDoubleTwistEmbedding.actualRepresentative m 1))
      (mfderiv (𝓡 3) (𝓡 3) (actualEndpointSphereDiffeomorph m hm)
        (OrientedDoubleTwistEmbedding.actualRepresentative m 1)
        (zeroDifferentialEquiv (OrientedDoubleTwistEmbedding.actualRepresentative m) 1
          (angularDirection 1, 0))))).det at h
  rw [← InverseDerivative.actualAmbientPushforward_comp_corePoint,
    ← InverseDerivative.actualAmbientPushforward_comp_corePoint,
    ← InverseDerivative.actualAmbientPushforward_comp_corePoint,
    actualEndpointSphereDiffeomorph_core_one] at h
  exact h

/-- The exact actual normal-coordinate derivative has positive determinant, with no orientation assumption. -/
theorem actualTransverseDerivative_det2_pos (m : ℕ) (hm : 2 ≤ m) :
    0 < LinearCircle.det2 (actualTransverseDerivative m hm) := by
  have h := actualPushedNormalFrame_det_pos m hm
  rw [actualPushedNormalFrame_det] at h
  have hc : 0 < angularScale (TwoBoxSourceClock.sourceDiffeomorph m) 1 *
      ‖angularTangent (sourceEndpointRepresentative m) 1‖ :=
    mul_pos (Clock.sourceDiffeomorph_angularScale_pos m 1)
      (norm_pos_iff.mpr (angularTangent_ne_zero (sourceEndpointRepresentative m) 1))
  exact (mul_pos_iff_of_pos_left hc).mp h

end KnotHolonomy.Handoff20261011.TargetActualMeridian

namespace KnotHolonomy.Handoff20261011.TargetActualMeridian
open KnotHolonomy.Unknotting KnotHolonomy.Family
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood KnotTubeOrientation
open TargetConvention TargetCanonicalMeridian TargetCanonicalMeridian.Annular

/-- Literal phase of the actual first normal column. -/
def actualLinearPhase (m : ℕ) (hm : 2 ≤ m) : Circle :=
  LinearCircle.firstColumnPhase (actualTransverseDerivative m hm) (actualTransverseDerivative_det2_pos m hm)

/-- The produced positive GL(2) homotopy starts at the unchanged actual derivative circle. -/
theorem actualScaledLinearStart_eq (m : ℕ) (hm : 2 ≤ m) :
    ScaledTube.scaledLinearTubeStartMap (sourceEndpointRepresentative m) (ContinuousMap.const Circle 1)
      (actualTransverseDerivative m hm) (actualTransverseDerivative_det2_pos m hm)
      (actualComparisonRadius m hm) (actualComparisonRadius_pos m hm)
      (actualComparisonRadius_le_linear_bound m hm) = actualEndpointLinearTubeMap m hm := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  change tubeMap (sourceEndpointRepresentative m)
      (1, actualComparisonRadius m hm • actualTransverseDerivative m hm (KnotBoundaryTorus.circleCoordinates z)) =
    tubeMap (sourceEndpointRepresentative m)
      (1, actualTransverseDerivative m hm (actualComparisonRadius m hm • KnotBoundaryTorus.circleCoordinates z))
  rw [map_smul]

/-- Its endpoint is the actual first-column phase at the same native radius. -/
theorem actualScaledLinearEnd_eq (m : ℕ) (hm : 2 ≤ m) :
    ScaledTube.scaledLinearTubeEndMap (sourceEndpointRepresentative m) (ContinuousMap.const Circle 1)
      (actualTransverseDerivative m hm) (actualTransverseDerivative_det2_pos m hm)
      (actualComparisonRadius m hm) (actualComparisonRadius_pos m hm)
      (actualComparisonRadius_le_linear_bound m hm) =
    PositiveAnnular.phasePositiveCircleMap (normalAnnulusMap (sourceEndpointRepresentative m) 1)
      (actualComparisonEndpointRadius m hm) (actualLinearPhase m hm) := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  rfl

/-- Native movie orientation supplies the sign to the actual GL(2) homotopy. -/
def actualPositiveLinearTubeHomotopy (m : ℕ) (hm : 2 ≤ m) :
    (actualEndpointLinearTubeMap m hm).Homotopy
      (PositiveAnnular.phasePositiveCircleMap (normalAnnulusMap (sourceEndpointRepresentative m) 1)
        (actualComparisonEndpointRadius m hm) (actualLinearPhase m hm)) := by
  rw [← actualScaledLinearStart_eq, ← actualScaledLinearEnd_eq]
  exact ScaledTube.positiveLinearTubeHomotopy (sourceEndpointRepresentative m) (ContinuousMap.const Circle 1)
    (actualTransverseDerivative m hm) (actualTransverseDerivative_det2_pos m hm)
    (actualComparisonRadius m hm) (actualComparisonRadius_pos m hm)
    (actualComparisonRadius_le_linear_bound m hm)

/-- The actual mapped small source fiber reaches the unchanged canonical endpoint fiber. -/
def actualNativeSmallToCanonicalHomotopy (m : ℕ) (hm : 2 ≤ m) :
    (radiusCircleMap (actualMappedSourceAnnulus m hm) (actualComparisonSourceRadius m hm)).Homotopy
      (endpointCanonicalCircleMap m) :=
  (actualNativeSmallToLinearHomotopy m hm).trans
    ((actualPositiveLinearTubeHomotopy m hm).trans
      (actualEndpointPhaseAnnularHomotopy m hm (actualLinearPhase m hm)))

end KnotHolonomy.Handoff20261011.TargetActualMeridian

namespace KnotHolonomy.Handoff20261011.TargetActualMeridian
open KnotHolonomy.Unknotting KnotHolonomy.Family
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood
open TargetConvention KnotExteriorPeripheralLoops KnotExterior
open KnotHolonomy.Topology.CircleFundamentalGroup
open TargetCanonicalMeridian TargetCanonicalMeridian.Annular

/-- The actual local basepoint path is the path evaluated from the complete geometric homotopy. -/
def actualLocalCanonicalJoiningPath (m : ℕ) (hm : 2 ≤ m) :
    Path (actualMappedSourceAnnulus m hm (actualComparisonSourceRadius m hm, 1))
      (exteriorInclusion (sourceEndpointRepresentative m) (boundaryPoint (sourceEndpointRepresentative m))) :=
  (actualNativeSmallToCanonicalHomotopy m hm).evalAt 1

/-- The genuine complete fiber homotopy yields conjugation by its actual moving basepoint. -/
theorem actualSmallSourceMeridian_toCanonical_homotopic (m : ℕ) (hm : 2 ≤ m) :
    (annularPositiveLoop (actualMappedSourceAnnulus m hm) (actualComparisonSourceRadius m hm)).Homotopic
    (((actualLocalCanonicalJoiningPath m hm).trans (complementMeridianLoop (sourceEndpointRepresentative m))).trans
      (actualLocalCanonicalJoiningPath m hm).symm) := by
  have h := free_homotopy_loop_conjugation (actualNativeSmallToCanonicalHomotopy m hm) positiveLoop
  change (annularPositiveLoop (actualMappedSourceAnnulus m hm) (actualComparisonSourceRadius m hm)).Homotopic
    (((actualLocalCanonicalJoiningPath m hm).trans
      (annularPositiveLoop (normalAnnulusMap (sourceEndpointRepresentative m) 1)
        (canonicalTubeRadiusPoint (sourceEndpointRepresentative m)))).trans
      (actualLocalCanonicalJoiningPath m hm).symm) at h
  rw [annular_boundaryLoop_eq_canonical] at h
  exact h

/-- Keep both the native source radial leg and the complete local geometric path. -/
def actualCanonicalMeridianJoiningPath (m : ℕ) (hm : 2 ≤ m) :
    Path (actualEndpointComplementDiffeomorph m hm
      (exteriorInclusion (OrientedDoubleTwistEmbedding.actualRepresentative m)
        (boundaryPoint (OrientedDoubleTwistEmbedding.actualRepresentative m))))
      (exteriorInclusion (sourceEndpointRepresentative m) (boundaryPoint (sourceEndpointRepresentative m))) :=
  (actualComparisonRadialJoiningPath m hm).trans (actualLocalCanonicalJoiningPath m hm)

/-- The unchanged actual positive meridian maps to the unchanged endpoint positive meridian,
with the exact joining path produced from the whole movie and native tube homotopies. -/
theorem canonical_actual_endpoint_meridian_homotopic (m : ℕ) (hm : 2 ≤ m) :
    ((complementMeridianLoop (OrientedDoubleTwistEmbedding.actualRepresentative m)).map
      (actualEndpointComplementDiffeomorph m hm).toHomeomorph.continuous).Homotopic
    (((actualCanonicalMeridianJoiningPath m hm).trans (complementMeridianLoop (sourceEndpointRepresentative m))).trans
      (actualCanonicalMeridianJoiningPath m hm).symm) := by
  have hr := annularPositiveLoop_radius_homotopic (actualMappedSourceAnnulus m hm)
    (canonicalTubeRadiusPoint (OrientedDoubleTwistEmbedding.actualRepresentative m))
      (actualComparisonSourceRadius m hm)
  exact glue_conjugation_homotopies (actualComparisonRadialJoiningPath m hm)
    (actualLocalCanonicalJoiningPath m hm) _ _ (complementMeridianLoop (sourceEndpointRepresentative m)) hr
      (actualSmallSourceMeridian_toCanonical_homotopic m hm)

/-- The actual ordinary-path statement supplies the native based fundamental-group transport. -/
theorem canonical_actual_endpoint_meridian_groupTransport (m : ℕ) (hm : 2 ≤ m) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (actualCanonicalMeridianJoiningPath m hm)
      (FundamentalGroup.fromPath ⟦(complementMeridianLoop (OrientedDoubleTwistEmbedding.actualRepresentative m)).map
        (actualEndpointComplementDiffeomorph m hm).toHomeomorph.continuous⟧) =
      complementMeridian (sourceEndpointRepresentative m) := by
  change FundamentalGroup.fundamentalGroupMulEquivOfPath (actualCanonicalMeridianJoiningPath m hm)
      (FundamentalGroup.fromPath ⟦(complementMeridianLoop (OrientedDoubleTwistEmbedding.actualRepresentative m)).map
        (actualEndpointComplementDiffeomorph m hm).toHomeomorph.continuous⟧) =
      FundamentalGroup.fromPath ⟦complementMeridianLoop (sourceEndpointRepresentative m)⟧
  exact fundamental_group_transport_of_conjugation _ _ _ (canonical_actual_endpoint_meridian_homotopic m hm)

/-- The exact whole movie complement equivalence followed by its generated canonical-meridian path. -/
def canonicalActualEndpointGroupEquiv (m : ℕ) (hm : 2 ≤ m) :
    ComplementGroup (OrientedDoubleTwistEmbedding.actualRepresentative m) ≃*
      ComplementGroup (sourceEndpointRepresentative m) :=
  (KnotComplement.groupEquivOfHomeomorph (actualEndpointComplementDiffeomorph m hm).toHomeomorph
    (exteriorInclusion (OrientedDoubleTwistEmbedding.actualRepresentative m)
      (boundaryPoint (OrientedDoubleTwistEmbedding.actualRepresentative m)))).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (actualCanonicalMeridianJoiningPath m hm))

/-- Native positive meridian preservation under the actual identity-start movie, with no certificate input. -/
theorem canonicalActualEndpointGroupEquiv_meridian (m : ℕ) (hm : 2 ≤ m) :
    canonicalActualEndpointGroupEquiv m hm
      (complementMeridian (OrientedDoubleTwistEmbedding.actualRepresentative m)) =
      complementMeridian (sourceEndpointRepresentative m) := by
  change FundamentalGroup.fundamentalGroupMulEquivOfPath (actualCanonicalMeridianJoiningPath m hm)
      (FundamentalGroup.fromPath ⟦(complementMeridianLoop (OrientedDoubleTwistEmbedding.actualRepresentative m)).map
        (actualEndpointComplementDiffeomorph m hm).toHomeomorph.continuous⟧) =
      complementMeridian (sourceEndpointRepresentative m)
  exact canonical_actual_endpoint_meridian_groupTransport m hm

/-- Native actual-to-literal-target based group equivalence uses the exact actual movie and literal reflection. -/
def canonicalActualTargetGroupEquiv (m : ℕ) (hm : 2 ≤ m) :
    ComplementGroup (OrientedDoubleTwistEmbedding.actualRepresentative m) ≃*
      ComplementGroup (targetRepresentative m) :=
  (canonicalActualEndpointGroupEquiv m hm).trans (canonicalEndpointTargetGroupEquiv m)

/-- The actual positive meridian reaches the inverse unchanged literal target positive meridian.
All geometry and path choices are produced upstream; only m and 2 ≤ m are inputs. -/
theorem canonicalActualTargetGroupEquiv_meridian (m : ℕ) (hm : 2 ≤ m) :
    canonicalActualTargetGroupEquiv m hm
      (complementMeridian (OrientedDoubleTwistEmbedding.actualRepresentative m)) =
      (complementMeridian (targetRepresentative m))⁻¹ := by
  unfold canonicalActualTargetGroupEquiv
  rw [MulEquiv.trans_apply]
  exact (congrArg (fun q => canonicalEndpointTargetGroupEquiv m q)
    (canonicalActualEndpointGroupEquiv_meridian m hm)).trans
      (canonicalEndpointTargetGroupEquiv_meridian m)

end KnotHolonomy.Handoff20261011.TargetActualMeridian



