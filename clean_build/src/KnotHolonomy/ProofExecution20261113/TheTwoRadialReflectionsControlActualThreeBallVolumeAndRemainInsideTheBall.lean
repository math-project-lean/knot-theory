import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall

universe u

private abbrev ReflectionSpace := EuclideanSpace ℝ (Fin 3)

private def collar : Set ReflectionSpace := {p | 1 < ‖p‖ ∧ ‖p‖ ≤ 9/8}

private def ball : Set ReflectionSpace := Metric.ball 0 1

private def radialScale (s r : ℝ) : ℝ := 1 + s - s * r

private def radialRadius (s r : ℝ) : ℝ := radialScale s r * r

private def reflection (s : ℝ) (p : ReflectionSpace) : ReflectionSpace :=
  radialScale s ‖p‖ • p

private lemma scale_lower_bound {s r : ℝ} (hs : s ≤ 3) (hr : 1 ≤ r) (hr' : r ≤ 9/8) :
    1/2 ≤ radialScale s r := by
  have hm : s * (r - 1) ≤ 3 * (1/8) :=
    mul_le_mul hs (by linarith) (by linarith) (by norm_num)
  unfold radialScale
  linarith

private lemma reflection_maps_to_ball {s : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) :
    MapsTo (reflection s) collar ball := by
  intro p hp
  change 1 < ‖p‖ ∧ ‖p‖ ≤ 9/8 at hp
  have ha : 0 ≤ radialScale s ‖p‖ :=
    le_trans (by norm_num) (scale_lower_bound hs' hp.1.le hp.2)
  have hsr : 2 ≤ s * ‖p‖ := by
    calc
      2 ≤ s := hs
      _ = s * 1 := by ring
      _ ≤ s * ‖p‖ := mul_le_mul_of_nonneg_left hp.1.le (by linarith)
  have hdec : (‖p‖ - 1) * (1 - s * ‖p‖) < 0 :=
    mul_neg_of_pos_of_neg (by linarith [hp.1]) (by linarith)
  change dist (reflection s p) 0 < 1
  rw [dist_zero_right, reflection, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  unfold radialScale
  nlinarith only [hdec]

private lemma reflection_distance_lower_bound {s : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) :
    ∀ p ∈ collar, ∀ q ∈ collar, dist p q ≤ 2 * dist (reflection s p) (reflection s q) := by
  intro p hp q hq
  change 1 < ‖p‖ ∧ ‖p‖ ≤ 9/8 at hp
  change 1 < ‖q‖ ∧ ‖q‖ ≤ 9/8 at hq
  let r := ‖p‖
  let t := ‖q‖
  change 1 < r ∧ r ≤ 9/8 at hp
  change 1 < t ∧ t ≤ 9/8 at hq
  let a := radialScale s r
  let b := radialScale s t
  have ha : 1/2 ≤ a := scale_lower_bound hs' hp.1.le hp.2
  have hb : 1/2 ≤ b := scale_lower_bound hs' hq.1.le hq.2
  have hab : 1/4 ≤ a * b := by
    calc
      1/4 = (1/2 : ℝ) * (1/2) := by norm_num
      _ ≤ a * b := mul_le_mul ha hb (by norm_num) (by linarith)
  have hidentity :
      ‖reflection s p - reflection s q‖ ^ 2 =
        (radialRadius s r - radialRadius s t) ^ 2 +
          a * b * (‖p - q‖ ^ 2 - (r - t) ^ 2) := by
    change ‖a • p - b • q‖ ^ 2 =
      (a * r - b * t) ^ 2 + a * b * (‖p - q‖ ^ 2 - (r - t) ^ 2)
    rw [norm_sub_sq_real, norm_sub_sq_real p q, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ a by linarith), abs_of_nonneg (show 0 ≤ b by linarith),
      real_inner_smul_left, real_inner_smul_right]
    change (a * r) ^ 2 - 2 * (a * (b * ⟪p, q⟫_ℝ)) + (b * t) ^ 2 =
      (a * r - b * t) ^ 2 + a * b * (r ^ 2 - 2 * ⟪p, q⟫_ℝ + t ^ 2 - (r - t) ^ 2)
    ring
  have hfactor :
      radialRadius s r - radialRadius s t = (r - t) * (1 + s - s * (r + t)) := by
    unfold radialRadius radialScale
    ring
  have hcoefficient : 1 + s - s * (r + t) ≤ -1 := by
    have hmul := mul_nonneg (show 0 ≤ s by linarith) (show 0 ≤ r + t - 2 by linarith [hp.1, hq.1])
    nlinarith only [hmul, hs]
  have hradialAbs : |r - t| ≤ |radialRadius s r - radialRadius s t| := by
    rw [hfactor, abs_mul, abs_of_nonpos (show 1 + s - s * (r + t) ≤ 0 by linarith)]
    calc
      |r - t| = |r - t| * 1 := by ring
      _ ≤ |r - t| * -(1 + s - s * (r + t)) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hradial : (r - t) ^ 2 ≤ (radialRadius s r - radialRadius s t) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 hradialAbs
  have hangular : 0 ≤ ‖p - q‖ ^ 2 - (r - t) ^ 2 := by
    have hnorm : |r - t| ≤ ‖p - q‖ := abs_norm_sub_norm_le p q
    have hsq := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg (p - q))).2 hnorm
    rw [sq_abs] at hsq
    exact sub_nonneg.mpr hsq
  have hangularScaled :
      (1/4) * (‖p - q‖ ^ 2 - (r - t) ^ 2) ≤ a * b * (‖p - q‖ ^ 2 - (r - t) ^ 2) :=
    mul_le_mul_of_nonneg_right hab hangular
  have hbound : ‖p - q‖ ^ 2 ≤ (2 * ‖reflection s p - reflection s q‖) ^ 2 := by
    have hradialNonneg := sq_nonneg (r - t)
    nlinarith only [hidentity, hradial, hradialNonneg, hangularScaled]
  rw [dist_eq_norm, dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hbound

private lemma reflection_volume_bound {s : ℝ}
    (hball : MapsTo (reflection s) collar ball)
    (hdist : ∀ p ∈ collar, ∀ q ∈ collar, dist p q ≤ 2 * dist (reflection s p) (reflection s q)) :
    Measure.map (reflection s) ((volume : Measure ReflectionSpace).restrict collar) ≤
      (8 : ENNReal) • ((volume : Measure ReflectionSpace).restrict ball) := by
  have hrho : Measurable (reflection s) := by
    have h : Continuous (reflection s) := by
      unfold reflection radialScale
      fun_prop
    exact h.measurable
  have hinj : InjOn (reflection s) collar := by
    intro p hp q hq heq
    apply dist_le_zero.mp
    simpa only [heq, dist_self, mul_zero] using hdist p hp q hq
  let inv : ReflectionSpace → ReflectionSpace := fun y =>
    if hy : y ∈ reflection s '' collar then Classical.choose hy else 0
  have hright (y : ReflectionSpace) (hy : y ∈ reflection s '' collar) :
      inv y ∈ collar ∧ reflection s (inv y) = y := by
    dsimp [inv]
    rw [dite_eq_left hy]
    exact Classical.choose_spec hy
  have hleft (p : ReflectionSpace) (hp : p ∈ collar) : inv (reflection s p) = p := by
    have hy : reflection s p ∈ reflection s '' collar := mem_image_of_mem _ hp
    exact hinj (hright _ hy).1 hp (hright _ hy).2
  have hinv : LipschitzOnWith (2 : ℝ≥0) inv (reflection s '' collar) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have hd := hdist (inv y) (hright y hy).1 (inv z) (hright z hz).1
    rw [(hright y hy).2, (hright z hz).2] at hd
    change dist (inv y) (inv z) ≤ 2 * dist y z
    exact hd
  have hdim : Module.finrank ℝ ReflectionSpace = 3 := finrank_euclideanSpace_fin
  have : (μH[3] : Measure ReflectionSpace).IsAddHaarMeasure := by
    have hH : (μH[Module.finrank ℝ ReflectionSpace] : Measure ReflectionSpace).IsAddHaarMeasure :=
      inferInstance
    simpa only [hdim, Nat.cast_ofNat] using hH
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (volume : Measure ReflectionSpace) = c • μH[3] :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul (volume : Measure ReflectionSpace) μH[3]⟩
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.map_apply hrho hS, Measure.restrict_apply (hrho hS),
    Measure.smul_apply, Measure.restrict_apply hS]
  let U := (reflection s '' collar) ∩ (S ∩ ball)
  have hsubset : (reflection s ⁻¹' S) ∩ collar ⊆ inv '' U := by
    intro p hp
    exact ⟨reflection s p, ⟨mem_image_of_mem _ hp.2, hp.1, hball hp.2⟩, hleft p hp.2⟩
  have hdistortion : (μH[3] : Measure ReflectionSpace) (inv '' U) ≤ 8 * μH[3] U := by
    have hU : LipschitzOnWith (2 : ℝ≥0) inv U := hinv.mono inter_subset_left
    have h := LipschitzOnWith.hausdorffMeasure_image_le hU (d := 3) (by norm_num)
    have hpow : ((2 : ℝ≥0) : ENNReal) ^ (3 : ℝ) = 8 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
      norm_num
    rwa [hpow] at h
  have hmeasure : (volume : Measure ReflectionSpace) (inv '' U) ≤
      8 * (volume : Measure ReflectionSpace) (S ∩ ball) := by
    rw [hc, Measure.smul_apply, Measure.smul_apply]
    change (c : ENNReal) * μH[3] (inv '' U) ≤ 8 * ((c : ENNReal) * μH[3] (S ∩ ball))
    calc
      _ ≤ (c : ENNReal) * (8 * μH[3] U) := by gcongr
      _ = 8 * ((c : ENNReal) * μH[3] U) := by ac_rfl
      _ ≤ _ := by
        gcongr
        exact inter_subset_right
  exact (measure_mono hsubset).trans hmeasure

theorem the_three_dimensional_radial_reflection_controls_distances_and_the_full_restricted_volume :
  let E := EuclideanSpace ℝ (Fin 3)
    let B := Metric.ball (0 : E) 1
    let A := {p : E | 1 < ‖p‖ ∧ ‖p‖ ≤ 9/8}
    let ρ := fun (s : ℝ) (p : E) => (1+s-s*‖p‖) • p
    ∀ s : ℝ, 2 ≤ s → s ≤ 3 →
    MapsTo (ρ s) A B ∧
    (∀ p ∈ A, ∀ q ∈ A, dist p q ≤ 2 * dist (ρ s p) (ρ s q)) ∧
    Measure.map (ρ s) ((volume : Measure E).restrict A) ≤
      (8 : ENNReal) • ((volume : Measure E).restrict B) := by
  change ∀ s : ℝ, 2 ≤ s → s ≤ 3 →
    MapsTo (reflection s) collar ball ∧
    (∀ p ∈ collar, ∀ q ∈ collar, dist p q ≤ 2 * dist (reflection s p) (reflection s q)) ∧
    Measure.map (reflection s) ((volume : Measure ReflectionSpace).restrict collar) ≤
      (8 : ENNReal) • ((volume : Measure ReflectionSpace).restrict ball)
  intro s hs hs'
  have hball := reflection_maps_to_ball hs hs'
  have hdist := reflection_distance_lower_bound hs hs'
  exact ⟨hball, hdist, reflection_volume_bound hball hdist⟩

end KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
