import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedFirstVariation

noncomputable section
open Set Filter Function Bundle Manifold MeasureTheory unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability

abbrev ActualDisk := {z : ℂ // ‖z‖ ≤ 1}
abbrev ActualTimeDisk := ActualDisk × I
abbrev ActualComplementTangent (K : Representative) := TangentBundle (𝓡 3) (Complement K)

open private slice_tangent from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths

private theorem actual_disk_is_compact : IsCompact {z : ℂ | ‖z‖ ≤ 1} := by
  have hDiskEq : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp only [Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
  rw [hDiskEq]
  exact isCompact_closedBall _ _

/-- Both actual torus position and the same parameter's period-one velocity.
The time coordinate belongs to the true compact unit interval, not a chart
translation or a reparameterized loop. -/
def actualTimeTangentObservation {K : Representative} {r : ℕ}
    (T : IntrinsicTori K r) (i : Fin r) :
    C(ActualTimeDisk, ActualComplementTangent K) := by
  let J := 𝓘(ℝ, ℝ × ℂ)
  let cyl := (Set.univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1
  let lift (p : ℝ × ℂ) : TangentBundle J (ℝ × ℂ) :=
    ⟨p, (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (1, 0)⟩
  let joint : ActualTimeDisk → ℝ × ℂ := fun p => (p.2.val, p.1.val)
  have hQ (p : ℝ × ℂ) (hp : p ∈ cyl) :
      ContMDiffAt J (𝓡 3) ∞ (T.q i) p := by
    have hz : p.2 ∈ Metric.closedBall (0 : ℂ) 1 := hp.2
    exact T.smooth_at i p.1 p.2 (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)
  have hQOn : ContMDiffOn J (𝓡 3) ∞ (T.q i) cyl :=
    fun p hp => (hQ p hp).contMDiffWithinAt
  have hUnique : UniqueMDiffOn J cyl := by
    apply UniqueDiffOn.uniqueMDiffOn
    refine uniqueDiffOn_convex (convex_univ.prod (convex_closedBall (0 : ℂ) 1)) ?_
    refine ⟨(0, 0), ?_⟩
    rw [show cyl = (Set.univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1 from rfl,
      interior_prod_eq, interior_univ]
    exact ⟨Set.mem_univ _, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)⟩
  have hLift : Continuous lift := by
    have hSmooth : ContMDiff J J.tangent ∞ lift :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    exact hSmooth.continuous
  have hWithin : ContinuousOn (tangentMapWithin J (𝓡 3) (T.q i) cyl ∘ lift) cyl :=
    (hQOn.continuousOn_tangentMapWithin (by simp) hUnique).comp hLift.continuousOn fun _ hp => hp
  have hOn : ContinuousOn (tangentMap J (𝓡 3) (T.q i) ∘ lift) cyl := by
    apply hWithin.congr
    intro p hp
    exact (tangentMapWithin_eq_tangentMap (p := lift p) (hUnique p hp)
      ((hQ p hp).mdifferentiableAt (by simp))).symm
  have hJoint : Continuous joint :=
    (continuous_subtype_val.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst)
  have hJointCyl (p : ActualTimeDisk) : joint p ∈ cyl :=
    ⟨Set.mem_univ _, by simpa only [Metric.mem_closedBall, dist_zero_right] using p.1.property⟩
  refine ⟨fun p => ⟨T.curve i p.1.val p.2.val,
    KnotHolonomy.Dots.Development.GaugeGeometry.realCurveTangent (𝓡 3) (T.curve i p.1.val) p.2.val⟩, ?_⟩
  have hEq : (fun p : ActualTimeDisk => (⟨T.curve i p.1.val p.2.val,
      KnotHolonomy.Dots.Development.GaugeGeometry.realCurveTangent (𝓡 3) (T.curve i p.1.val) p.2.val⟩ : ActualComplementTangent K)) =
      (tangentMap J (𝓡 3) (T.q i) ∘ lift) ∘ joint := by
    funext p
    dsimp only [Function.comp_apply, joint, lift, tangentMap, IntrinsicTori.curve]
    rw [slice_tangent T i p.2.val p.1]
  rw [hEq]
  exact hOn.comp_continuous hJoint hJointCyl

/-- The smooth original tangent matrix form evaluated in the original fiber. -/
def actualOriginalConnectionRead {K : Representative} (A : SmoothConnection K) :
    C(ActualComplementTangent K, Matrix2) :=
  ⟨fun x => A.1 x.proj x.2, A.2.2.continuous⟩

/-- Postcomposition genuinely uses the actual tangent bundle's compact-open map
topology. There is no uniform global bound placed on the smooth connection. -/
def actualCompactCoefficientRead {K : Representative} (A : SmoothConnection K)
    (v : C(ActualTimeDisk, ActualComplementTangent K)) : C(ActualTimeDisk, Matrix2) :=
  (actualOriginalConnectionRead A).comp v

theorem actual_compact_coefficient_read_continuous (K : Representative)
    (A : SmoothConnection K) : Continuous (actualCompactCoefficientRead A) := by
  letI : CompactSpace ActualDisk := isCompact_iff_compactSpace.mp actual_disk_is_compact
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (actualOriginalConnectionRead A).continuous.comp continuous_eval

/-- The observation is not just an ambient surrogate: its evaluation agrees
with exactly the native coefficient used by the actual full-SU(2) transport. -/
theorem actual_compact_coefficient_is_the_original_curve_path
    (K : Representative) (r : ℕ) (T : IntrinsicTori K r)
    (i : Fin r) (A : SmoothConnection K) (z : ActualDisk) (t : I) :
    actualCompactCoefficientRead A (actualTimeTangentObservation T i) (z,t) =
      curveCoefficientPath (𝓡 3) A.1 A.2.2 (T.curve i z.val)
        (T.curve_smooth i z.val z.property) t := by
  change A.1 (T.curve i z.val t.val) (KnotHolonomy.Dots.Development.GaugeGeometry.realCurveTangent (𝓡 3) (T.curve i z.val) t.val) = _
  exact (curveCoefficientPath_apply (𝓡 3) A.1 A.2.2 (T.curve i z.val)
      (T.curve_smooth i z.val z.property) t).symm

theorem the_same_original_tori_have_their_continuous_compact_coefficient_reads
    (K : Representative) (r : ℕ) (T : ℕ → IntrinsicTori K r) (U : IntrinsicTori K r)
    (hT : ∀ i : Fin r, Tendsto (fun n => actualTimeTangentObservation (T n) i) atTop
      (𝓝 (actualTimeTangentObservation U i))) :
    ∀ (A : SmoothConnection K) (i : Fin r),
      Tendsto
        (fun n => actualCompactCoefficientRead A (actualTimeTangentObservation (T n) i))
        atTop (𝓝 (actualCompactCoefficientRead A (actualTimeTangentObservation U i))) ∧
      ∀ (z : ActualDisk) (t : I),
        (∀ n, actualCompactCoefficientRead A (actualTimeTangentObservation (T n) i) (z,t) =
          curveCoefficientPath (𝓡 3) A.1 A.2.2 ((T n).curve i z.val)
            ((T n).curve_smooth i z.val z.property) t) ∧
        actualCompactCoefficientRead A (actualTimeTangentObservation U i) (z,t) =
          curveCoefficientPath (𝓡 3) A.1 A.2.2 (U.curve i z.val)
            (U.curve_smooth i z.val z.property) t := by
  intro A i
  exact ⟨((actual_compact_coefficient_read_continuous K A).continuousAt.tendsto).comp (hT i),
    fun z t => ⟨fun n => actual_compact_coefficient_is_the_original_curve_path K r (T n) i A z t,
      actual_compact_coefficient_is_the_original_curve_path K r U i A z t⟩⟩


/-! Compact original native endpoint stability on the *same* subdivision. -/

private theorem uniformly_postcompose_at_compact_image {Z E F : Type*}
    [TopologicalSpace Z] [PseudoMetricSpace E] [PseudoMetricSpace F]
    {s : Set Z} (hs : IsCompact s)
    {a : Z → E} (ha : ContinuousOn a s) {an : ℕ → Z → E}
    (h : TendstoUniformlyOn an a atTop s)
    (g : E → F) (hg : ∀ x ∈ a '' s, ContinuousAt g x) :
    TendstoUniformlyOn (fun n z => g (an n z)) (fun z => g (a z)) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  have hUniform := (hs.image_of_continuousOn ha).uniformContinuousAt_of_continuousAt g
    hg (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hclose⟩ := Metric.mem_uniformity_dist.mp hUniform
  filter_upwards [h δ hδ] with n hn z hz
  exact hclose (hn z hz) (mem_image_of_mem a hz)

local instance matrixCoefficientNormedGroup : NormedAddCommGroup MatrixCoefficientPath :=
  inferInstance

local instance matrixCoefficientNormedSpace : NormedSpace ℝ MatrixCoefficientPath :=
  inferInstance

universe u

/-- The fixed subdivision is chosen *after* bounding the limiting coefficient
field on the original compact base. Its positive margin works on that base
for the full eventual sequence, not just near each single observation. Lean
then reads the true coefficient derivatives of every fixed finite order. -/
theorem the_same_compact_original_coefficients_admit_one_stable_subdivision
    {Z : Type u} [TopologicalSpace Z]
    {s : Set Z} (hS : IsCompact s)
    (B : Z → MatrixCoefficientPath) (Bn : ℕ → Z → MatrixCoefficientPath)
    (hB : ContinuousOn B s) (hLim : TendstoUniformlyOn Bn B atTop s) :
    ∃ (k : ℕ) (h : ℝ), 0 < h ∧ (k : ℝ) * h = 1 ∧
      (∀ x ∈ s, |h| * ‖B x‖ < 1) ∧
      (∀ᶠ n in atTop, ∀ x ∈ s, |h| * ‖Bn n x‖ < 1) ∧
      TendstoUniformlyOn (fun n x => subdivisionEndpoint h (Bn n x) k)
        (fun x => subdivisionEndpoint h (B x) k) atTop s ∧
      (∀ j : ℕ,
        let dj := iteratedFDeriv ℝ j (fun a : MatrixCoefficientPath => subdivisionEndpoint h a k)
        TendstoUniformlyOn (fun n x => dj (Bn n x)) (fun x => dj (B x)) atTop s) := by
  obtain ⟨b, hb⟩ := hS.exists_bound_of_continuousOn hB
  let b₀ : ℝ := max b 0 + 1
  obtain ⟨k, hk⟩ := exists_nat_gt b₀
  have hb₀ : 0 < b₀ := by
    dsimp [b₀]
    positivity
  have hk₀ : 0 < (k : ℝ) := hb₀.trans hk
  let h : ℝ := (k : ℝ)⁻¹
  have hh : 0 < h := inv_pos.mpr hk₀
  have hkh : (k : ℝ) * h = 1 := mul_inv_cancel₀ hk₀.ne'
  have small (a : MatrixCoefficientPath) (ha : ‖a‖ < (k : ℝ)) :
      |h| * ‖a‖ < 1 := by
    calc
      |h| * ‖a‖ = ‖a‖ / (k : ℝ) := by
        rw [abs_of_pos hh, div_eq_mul_inv]
        exact mul_comm _ _
      _ < 1 := (div_lt_one hk₀).2 ha
  have hbMax : b ≤ max b 0 := le_max_left _ _
  have hxSmall (x : Z) (hx : x ∈ s) : |h| * ‖B x‖ < 1 := small _ (by
    linarith only [hb x hx, hbMax, hk, show b₀ = max b 0 + 1 from rfl])
  refine ⟨k,h,hh,hkh,hxSmall,?_,?_,?_⟩
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hLim 1 zero_lt_one] with n hn x hx
    apply small
    have hNear : ‖Bn n x - B x‖ < 1 := by
      simpa only [dist_eq_norm, norm_sub_rev] using hn x hx
    have hab : ‖Bn n x‖ ≤ ‖Bn n x - B x‖ + ‖B x‖ := by
      conv_lhs => rw [← sub_add_cancel (Bn n x) (B x)]
      exact norm_add_le _ _
    linarith only [hab,hNear,hb x hx,hbMax,hk,show b₀ = max b 0 + 1 from rfl]
  · refine uniformly_postcompose_at_compact_image hS hB hLim
      (fun t : MatrixCoefficientPath => subdivisionEndpoint h t k) ?_
    rintro y ⟨x,hx,rfl⟩
    exact (subdivisionEndpoint_contDiffAt h (B x) (hxSmall x hx) k).continuousAt
  · intro j
    dsimp only
    apply uniformly_postcompose_at_compact_image hS hB hLim
    rintro y ⟨x,hx,rfl⟩
    exact (subdivisionEndpoint_contDiffAt h (B x) (hxSmall x hx) k).continuousAt_iteratedFDeriv
      (k := j) (by simp)


open scoped ENNReal BigOperators

/-! Quantitative transport of compact disk observations to the true signed integral. -/

/-- The all-parameter estimate integrates only over the actual closed unit disk.
The fixed multiplier is its finite real measure; no field is totalized merely
because it has pointwise formal values. -/
theorem the_actual_closed_disk_integral_preserves_its_uniform_observation_limit
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set X} (F : X → ℂ → E) (Fn : ℕ → X → ℂ → E)
    (hF : ∀ x ∈ S, IntegrableOn (F x) {z : ℂ | ‖z‖ ≤ 1})
    (hFn : ∀ n x, x ∈ S → IntegrableOn (Fn n x) {z : ℂ | ‖z‖ ≤ 1})
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S, ∀ z : ActualDisk,
      ‖Fn n x z.val - F x z.val‖ < ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
      ‖(∫ z in {z : ℂ | ‖z‖ ≤ 1}, Fn n x z) -
        ∫ z in {z : ℂ | ‖z‖ ≤ 1}, F x z‖ < ε := by
  let D : Set ℂ := {z | ‖z‖ ≤ 1}
  let m : ℝ := (volume : Measure ℂ).real D
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hfinite : (volume : Measure ℂ) D < ⊤ :=
    actual_disk_is_compact.measure_lt_top
  intro ε hε
  let δ : ℝ := ε / (m + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [h δ hδ] with n hn x hx
  change ‖(∫ z in D, Fn n x z) - ∫ z in D, F x z‖ < ε
  calc
    ‖(∫ z in D, Fn n x z) - ∫ z in D, F x z‖ =
        ‖∫ z in D, Fn n x z - F x z‖ := by rw [integral_sub (hFn n x hx) (hF x hx)]
    _ ≤ δ * m := norm_setIntegral_le_of_norm_le_const hfinite
      (fun z hz => (hn x hx ⟨z,hz⟩).le)
    _ < δ * (m + 1) := mul_lt_mul_of_pos_left (by linarith only) hδ
    _ = ε := div_mul_cancel₀ _ (by positivity)

/-! Fixed-arity readings leave the geometric source data unchanged. -/

structure ActualFixedArityCylinder (K : Representative) (r : ℕ) where
  arity_pos : 0 < r
  tori : IntrinsicTori K r
  profile : IntrinsicClassFunction r
  signedDisk : IntrinsicDiskForm

def ActualFixedArityCylinder.toOriginal {K : Representative} {r : ℕ}
    (G : ActualFixedArityCylinder K r) : IntrinsicGenerator K :=
  ⟨r,G.arity_pos,G.tori,G.profile,G.signedDisk⟩

def captureActualFixedArityCylinder {K : Representative} (G : IntrinsicGenerator K) :
    ActualFixedArityCylinder K G.arity :=
  ⟨G.arity_pos,G.tori,G.class_function,G.disk_density⟩

theorem capture_fixed_arity_has_the_same_original_cylinder (K : Representative) (G : IntrinsicGenerator K) :
    (captureActualFixedArityCylinder G).toOriginal = G := by
  cases G
  rfl

abbrev ActualProfiles (r : ℕ) := Fin r → Matrix2
abbrev ActualProfileChart (r : ℕ) := {u : ActualProfiles r // ‖u‖ ≤ 2}

def ActualFixedArityCylinder.profileRealization {K : Representative} {r : ℕ}
    (G : ActualFixedArityCylinder K r) : AmbientClassFunction r :=
  Classical.choose <| (KnotHolonomy.ProofExecution20261113.OriginalIntrinsicClassFunctionsHaveTheirActualAmbientRealization.the_same_original_intrinsic_class_functions_have_their_actual_ambient_realization
    r G.profile.scalar).mp ⟨G.profile.smooth,G.profile.invariant⟩

theorem actual_captured_profile_realizes_the_native_class (K : Representative) (r : ℕ)
    (G : ActualFixedArityCylinder K r) (U : Fin r → SU2) :
    G.profileRealization.scalar (fun i => (U i : Matrix2)) = G.profile.scalar U :=
  (Classical.choose_spec
    ((KnotHolonomy.ProofExecution20261113.OriginalIntrinsicClassFunctionsHaveTheirActualAmbientRealization.the_same_original_intrinsic_class_functions_have_their_actual_ambient_realization
      r G.profile.scalar).mp ⟨G.profile.smooth,G.profile.invariant⟩)).1 U

def actualSignedDiskObservation {K : Representative} {r : ℕ} (G : ActualFixedArityCylinder K r) :
    C(ActualDisk,ℝ) :=
  ⟨fun z => G.signedDisk.density z.val,
    continuous_iff_continuousAt.mpr fun z =>
      (G.signedDisk.smooth_at z.val z.property).continuousAt.comp continuous_subtype_val.continuousAt⟩

def actualProfileValueObservation {K : Representative} {r : ℕ} (G : ActualFixedArityCylinder K r) :
    C(ActualProfileChart r,ℝ) :=
  ⟨fun M => G.profileRealization.scalar M.val, G.profileRealization.smooth.continuous.comp continuous_subtype_val⟩

def actualProfileDifferentialObservation {K : Representative} {r : ℕ} (G : ActualFixedArityCylinder K r) :
    C(ActualProfileChart r,ActualProfiles r →L[ℝ] ℝ) :=
  ⟨fun M => fderiv ℝ G.profileRealization.scalar M.val,
    (G.profileRealization.smooth.continuous_fderiv (by simp)).comp continuous_subtype_val⟩

/-- No hypothesis on the values or jets of the cylinder integral. The three
geometric observations are the actual time tangent graph, true signed disk
form and actual ambient profile with its derivative on one fixed compact box. -/
structure ActualCompactCylinderObservationConvergence {K : Representative} {r : ℕ}
    (Gn : ℕ → ActualFixedArityCylinder K r) (G : ActualFixedArityCylinder K r) : Prop where
  curves : ∀ i : Fin r, Tendsto (fun n => actualTimeTangentObservation (Gn n).tori i) atTop
    (𝓝 (actualTimeTangentObservation G.tori i))
  density : Tendsto (fun n => actualSignedDiskObservation (Gn n)) atTop
    (𝓝 (actualSignedDiskObservation G))
  profile : Tendsto (fun n => actualProfileValueObservation (Gn n)) atTop
    (𝓝 (actualProfileValueObservation G))
  profileDifferential : Tendsto (fun n => actualProfileDifferentialObservation (Gn n)) atTop
    (𝓝 (actualProfileDifferentialObservation G))

/-! Actual affine entries extracted from the original compact time graph. -/

def actualCompactNativeTimeSlice (u : C(ActualTimeDisk,Matrix2)) (z : ActualDisk) :
    MatrixTimePath :=
  ⟨fun t => u (z,t), u.continuous.comp (continuous_const.prodMk continuous_id)⟩

def actualCompactNativeSlices (u : C(ActualTimeDisk,Matrix2)) : C(ActualDisk,MatrixTimePath) := by
  letI : CompactSpace ActualDisk := isCompact_iff_compactSpace.mp actual_disk_is_compact
  exact ⟨actualCompactNativeTimeSlice u,
    ContinuousMap.continuous_of_continuous_uncurry _ u.continuous⟩

theorem actual_compact_native_slices_continuous :
    Continuous actualCompactNativeSlices := by
  letI : CompactSpace ActualDisk := isCompact_iff_compactSpace.mp actual_disk_is_compact
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (C(ActualTimeDisk,Matrix2) × ActualDisk) × I => p.1.1 (p.1.2,p.2))
  exact continuous_eval.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))

def actualOriginalCurveDiskPaths {K : Representative} {r : ℕ}
    (T : IntrinsicTori K r) (A : SmoothConnection K) (i : Fin r) : C(ActualDisk,MatrixTimePath) :=
  actualCompactNativeSlices (actualCompactCoefficientRead A (actualTimeTangentObservation T i))

theorem actual_original_curve_disk_paths_eq (K : Representative) (r : ℕ)
    (T : IntrinsicTori K r) (A : SmoothConnection K) (i : Fin r) (z : ActualDisk) :
    actualOriginalCurveDiskPaths T A i z =
      curveCoefficientPath (𝓡 3) A.1 A.2.2 (T.curve i z.val)
        (T.curve_smooth i z.val z.property) := by
  apply ContinuousMap.ext
  intro t
  exact actual_compact_coefficient_is_the_original_curve_path K r T i A z t

theorem actual_original_curve_disk_paths_tendsto (K : Representative) (r : ℕ)
    (Tn : ℕ → IntrinsicTori K r) (T : IntrinsicTori K r)
    (hT : ∀ i : Fin r, Tendsto (fun n => actualTimeTangentObservation (Tn n) i) atTop
      (𝓝 (actualTimeTangentObservation T i))) (A : SmoothConnection K) (i : Fin r) :
    Tendsto (fun n => actualOriginalCurveDiskPaths (Tn n) A i) atTop
      (𝓝 (actualOriginalCurveDiskPaths T A i)) :=
  (actual_compact_native_slices_continuous.continuousAt.tendsto).comp
    (the_same_original_tori_have_their_continuous_compact_coefficient_reads K r Tn T hT A i).1

def originalOperatorAffineRow {K : Representative} {r m : ℕ}
    (T : IntrinsicTori K r) (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (i : Fin r) (c : Fin m → ℝ) (z : ActualDisk) : MatrixCoefficientPath :=
  matrixMultiplicationPath (actualOriginalCurveDiskPaths T (affineConnection A V c) i z)

def originalOperatorDirectionRow {K : Representative} {r m : ℕ}
    (T : IntrinsicTori K r) (V : Fin m → SmoothConnection K) (i : Fin r) (z : ActualDisk) :
    (Fin m → ℝ) →L[ℝ] MatrixCoefficientPath :=
  matrixMultiplicationPathCLM.comp
    (finitePathCombinationCLM (fun j => actualOriginalCurveDiskPaths T (V j) i z))

theorem actual_original_operator_affine_has_its_same_native_rows
    (K : Representative) (r m : ℕ) (T : IntrinsicTori K r)
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K) (i : Fin r) (z : ActualDisk)
    (c : Fin m → ℝ) :
    originalOperatorAffineRow T A V i c z =
      matrixMultiplicationPath (actualOriginalCurveDiskPaths T A i z) +
      originalOperatorDirectionRow T V i z c := by
  have h := curveCoefficientPath_affine (𝓡 3) A.1 (fun j => (V j).1) A.2.2 (fun j => (V j).2.2)
    (T.curve i z.val) (T.curve_smooth i z.val z.property) c
  have h1 : actualOriginalCurveDiskPaths T (affineConnection A V c) i z =
      actualOriginalCurveDiskPaths T A i z +
        finitePathCombinationCLM (fun j => actualOriginalCurveDiskPaths T (V j) i z) c := by
    simp only [actual_original_curve_disk_paths_eq K r]
    exact h
  rw [originalOperatorAffineRow,h1]
  change matrixMultiplicationPathCLM (_ + _) = _
  rw [map_add] <;> rfl

/-! The original coefficient family and its affine differential live in one
common normed compact-disk read. -/

abbrev DirectionRows (m : ℕ) := (Fin m → ℝ) →L[ℝ] MatrixCoefficientPath
abbrev AffineInput (m : ℕ) := MatrixTimePath × (Fin m → MatrixTimePath)
abbrev AffineRead (m : ℕ) := MatrixCoefficientPath × DirectionRows m

def actualAffineReadOfInputs (m : ℕ) (p : AffineInput m) : AffineRead m :=
  (matrixMultiplicationPath p.1,
    matrixMultiplicationPathCLM.comp (finitePathCombinationCLM p.2))

theorem actual_affine_read_of_inputs_continuous (m : ℕ) :
    Continuous (actualAffineReadOfInputs m) := by
  let coordinate (j : Fin m) : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let term (j : Fin m) : MatrixTimePath →L[ℝ] ((Fin m → ℝ) →L[ℝ] MatrixTimePath) :=
    ContinuousLinearMap.smulRightL ℝ (Fin m → ℝ) MatrixTimePath (coordinate j)
  have hEq : (fun f : Fin m → MatrixTimePath => finitePathCombinationCLM f) =
      fun f => ∑ j : Fin m, term j (f j) := by
    funext f
    apply ContinuousLinearMap.ext
    intro c
    rw [finitePathCombinationCLM_apply, sum_apply]
    rfl
  have hc : Continuous (fun f : Fin m → MatrixTimePath => finitePathCombinationCLM f) := by
    rw [hEq]
    exact continuous_finsetSum _ fun j _ => (term j).continuous.comp (continuous_apply j)
  refine (matrixMultiplicationPathCLM.continuous.comp continuous_fst).prodMk ?_
  exact (ContinuousLinearMap.compL ℝ (Fin m → ℝ) MatrixTimePath MatrixCoefficientPath
    matrixMultiplicationPathCLM).continuous.comp (hc.comp continuous_snd)

def actualNativeAffineInputTuple (m : ℕ)
    (g : C(ActualDisk,MatrixTimePath) × (Fin m → C(ActualDisk,MatrixTimePath))) :
    C(ActualDisk,AffineInput m) :=
  ⟨fun z => (g.1 z,fun j => g.2 j z),
    g.1.continuous.prodMk (continuous_pi fun j => (g.2 j).continuous)⟩

theorem actual_native_affine_input_tuple_continuous (m : ℕ) :
    Continuous (actualNativeAffineInputTuple m) := by
  letI : CompactSpace ActualDisk := isCompact_iff_compactSpace.mp actual_disk_is_compact
  apply ContinuousMap.continuous_of_continuous_uncurry
  refine (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk ?_
  apply continuous_pi
  intro j
  exact continuous_eval.comp (((continuous_apply j).comp continuous_fst.snd).prodMk continuous_snd)

def nativeAffineDiskReadMap (m : ℕ)
    (g : C(ActualDisk,MatrixTimePath) × (Fin m → C(ActualDisk,MatrixTimePath))) :
    C(ActualDisk,AffineRead m) :=
  (⟨actualAffineReadOfInputs m, actual_affine_read_of_inputs_continuous m⟩ :
      C(AffineInput m,AffineRead m)).comp (actualNativeAffineInputTuple m g)

theorem native_affine_disk_read_map_continuous (m : ℕ) :
    Continuous (nativeAffineDiskReadMap m) := by
  letI : CompactSpace ActualDisk := isCompact_iff_compactSpace.mp actual_disk_is_compact
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (actual_affine_read_of_inputs_continuous m).comp
    (continuous_eval.comp (((actual_native_affine_input_tuple_continuous m).comp continuous_fst).prodMk
      continuous_snd))

def actualAffineDiskReads {K : Representative} {r m : ℕ}
    (T : IntrinsicTori K r) (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (i : Fin r) : C(ActualDisk,AffineRead m) :=
  nativeAffineDiskReadMap m (actualOriginalCurveDiskPaths T A i,
    fun j => actualOriginalCurveDiskPaths T (V j) i)

theorem actual_affine_disk_reads_tendsto (K : Representative) (r m : ℕ)
    (Tn : ℕ → IntrinsicTori K r) (T : IntrinsicTori K r)
    (hT : ∀ i : Fin r, Tendsto (fun n => actualTimeTangentObservation (Tn n) i) atTop
      (𝓝 (actualTimeTangentObservation T i)))
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K) (i : Fin r) :
    Tendsto (fun n => actualAffineDiskReads (Tn n) A V i) atTop
      (𝓝 (actualAffineDiskReads T A V i)) :=
  (native_affine_disk_read_map_continuous m).continuousAt.tendsto.comp
    ((actual_original_curve_disk_paths_tendsto K r Tn T hT A i).prodMk_nhds
      (tendsto_pi_nhds.mpr fun j => actual_original_curve_disk_paths_tendsto K r Tn T hT (V j) i))

theorem actual_affine_disk_reads_native_exact (K : Representative) (r m : ℕ)
    (T : IntrinsicTori K r) (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (i : Fin r) (c : Fin m → ℝ) (z : ActualDisk) :
    originalOperatorAffineRow T A V i c z =
        (actualAffineDiskReads T A V i z).1 + ((actualAffineDiskReads T A V i z).2) c ∧
      originalOperatorDirectionRow T V i z = (actualAffineDiskReads T A V i z).2 := by
  exact ⟨actual_original_operator_affine_has_its_same_native_rows K r m T A V i z c, rfl⟩

/-! Uniformity on the genuine observer box S × closed unit disk. -/

private theorem uniform_read_of_compact_continuous_maps
    {X E : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup E]
    {u : C(X,E)} {us : ℕ → C(X,E)}
    (hu : Tendsto us atTop (𝓝 u)) :
    TendstoUniformly (fun n x => us n x) (fun x => u x) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hu ε hε] with n hn x
  have hsub : ‖(us n - u) x‖ ≤ ‖us n - u‖ := (us n - u).norm_coe_le_norm x
  have hdist : dist (us n x) (u x) ≤ dist (us n) u := by
    simpa only [dist_eq_norm, ContinuousMap.sub_apply] using hsub
  simpa only [dist_comm] using hdist.trans_lt hn

private theorem native_uniform_pair_on {X E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {S : Set X} {u : X → E} {un : ℕ → X → E} {v : X → F} {vn : ℕ → X → F}
    (hu : TendstoUniformlyOn un u atTop S) (hv : TendstoUniformlyOn vn v atTop S) :
    TendstoUniformlyOn (fun n x => (un n x,vn n x)) (fun x => (u x,v x)) atTop S := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε,
    Metric.tendstoUniformlyOn_iff.mp hv ε hε] with n hn hm x hx
  rw [Prod.dist_eq]
  exact max_lt (hn x hx) (hm x hx)


private theorem native_uniform_second_projection
    {X E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {u : X → E × F} {un : ℕ → X → E × F}
    (h : TendstoUniformly un u atTop) :
    TendstoUniformly (fun n x => (un n x).2) (fun x => (u x).2) atTop := by
  rw [Metric.tendstoUniformly_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn x
  have hle (a b : E × F) : dist a.2 b.2 ≤ dist a b := by
    rw [Prod.dist_eq]
    exact le_max_right _ _
  first
  | exact (hle (un n x) (u x)).trans_lt (hn x)
  | exact (hle (u x) (un n x)).trans_lt (hn x)

private theorem native_direction_uniformly_of_exact_product_read
    (m : ℕ) (B : ℕ → ActualDisk → AffineRead m) (b : ActualDisk → AffineRead m)
    (E : ℕ → ActualDisk → DirectionRows m) (e : ActualDisk → DirectionRows m)
    (h : TendstoUniformly B b atTop)
    (hE : ∀ n z, E n z = (B n z).2) (he : ∀ z, e z = (b z).2) :
    TendstoUniformly E e atTop := by
  have hp : TendstoUniformly (fun n z => (B n z).2) (fun z => (b z).2) atTop :=
    native_uniform_second_projection (un := B) (u := b) h
  have hFn : E = (fun n z => (B n z).2) := funext (fun n => funext (hE n))
  have hF : e = (fun z => (b z).2) := funext he
  have hh : TendstoUniformly E e atTop =
      TendstoUniformly (fun n z => (B n z).2) (fun z => (b z).2) atTop :=
    congrArg₂ (fun (X : ℕ → ActualDisk → DirectionRows m)
      (Y : ActualDisk → DirectionRows m) => TendstoUniformly X Y (atTop : Filter ℕ)) hFn hF
  exact hh.mpr hp

theorem actual_native_affine_samples_on_one_compact_parameter_set
    (K : Representative) (r m : ℕ) (Tn : ℕ → IntrinsicTori K r) (T : IntrinsicTori K r)
    (hT : ∀ i : Fin r, Tendsto (fun n => actualTimeTangentObservation (Tn n) i) atTop
      (𝓝 (actualTimeTangentObservation T i)))
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (S : Set (Fin m → ℝ)) (hS : IsCompact S) (i : Fin r) :
    let W := S ×ˢ (Set.univ : Set ActualDisk)
    Continuous (fun p : (Fin m → ℝ) × ActualDisk => originalOperatorAffineRow T A V i p.1 p.2) ∧
    Continuous (originalOperatorDirectionRow T V i) ∧
    TendstoUniformlyOn
      (fun n (p : (Fin m → ℝ) × ActualDisk) => originalOperatorAffineRow (Tn n) A V i p.1 p.2)
      (fun p => originalOperatorAffineRow T A V i p.1 p.2) atTop W ∧
    TendstoUniformly (fun n => originalOperatorDirectionRow (Tn n) V i)
      (originalOperatorDirectionRow T V i) atTop := by
  let : CompactSpace ActualDisk := isCompact_iff_compactSpace.mp actual_disk_is_compact
  intro W
  let Vv : ℕ → C(ActualDisk,AffineRead m) := fun n => actualAffineDiskReads (Tn n) A V i
  let V0 : C(ActualDisk,AffineRead m) := actualAffineDiskReads T A V i
  let val : AffineRead m × (Fin m → ℝ) → MatrixCoefficientPath := fun p => p.1.1 + p.1.2 p.2
  have hbVal : Continuous (fun p : AffineRead m × (Fin m → ℝ) => p.1.1) :=
    continuous_fst.comp continuous_fst
  have heLead : Continuous (fun p : AffineRead m × (Fin m → ℝ) => p.1.2) :=
    continuous_snd.comp continuous_fst
  have heVal : Continuous (fun p : AffineRead m × (Fin m → ℝ) => p.1.2 p.2) :=
    heLead.clm_apply continuous_snd
  have hval : Continuous val := hbVal.add heVal
  have hf (p : (Fin m → ℝ) × ActualDisk) :
      originalOperatorAffineRow T A V i p.1 p.2 = val (V0 p.2, p.1) :=
    (actual_affine_disk_reads_native_exact K r m T A V i p.1 p.2).1
  have hfn (n : ℕ) (p : (Fin m → ℝ) × ActualDisk) :
      originalOperatorAffineRow (Tn n) A V i p.1 p.2 = val (Vv n p.2, p.1) :=
    (actual_affine_disk_reads_native_exact K r m (Tn n) A V i p.1 p.2).1
  have hd (z : ActualDisk) : originalOperatorDirectionRow T V i z = (V0 z).2 :=
    (actual_affine_disk_reads_native_exact K r m T A V i 0 z).2
  have hdn (n : ℕ) (z : ActualDisk) : originalOperatorDirectionRow (Tn n) V i z = (Vv n z).2 :=
    (actual_affine_disk_reads_native_exact K r m (Tn n) A V i 0 z).2
  have hLim := uniform_read_of_compact_continuous_maps
    (actual_affine_disk_reads_tendsto K r m Tn T hT A V i)
  have hLimW : TendstoUniformlyOn (fun n (q : (Fin m → ℝ) × ActualDisk) => Vv n q.2)
      (fun q => V0 q.2) atTop W := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp hLim ε hε] with n hn p hp
    exact hn p.2
  have hParam : TendstoUniformlyOn (fun (_ : ℕ) (q : (Fin m → ℝ) × ActualDisk) => q.1)
      (fun q => q.1) atTop W := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall fun n p hp => ?_
    simpa only [dist_self] using hε
  refine ⟨?_,?_,?_,?_⟩
  · rw [funext hf]
    exact hval.comp ((V0.continuous.comp continuous_snd).prodMk continuous_fst)
  · rw [funext hd]
    exact continuous_snd.comp V0.continuous
  · simp only [hf,hfn]
    exact uniformly_postcompose_at_compact_image (hS.prod isCompact_univ)
      ((V0.continuous.comp continuous_snd).prodMk continuous_fst).continuousOn
      (native_uniform_pair_on hLimW hParam) val (fun _ _ => hval.continuousAt)
  · exact native_direction_uniformly_of_exact_product_read m
      (fun n z => Vv n z) (fun z => V0 z)
      (fun n => originalOperatorDirectionRow (Tn n) V i)
      (originalOperatorDirectionRow T V i) hLim hdn hd

/-! True SU(2) endpoint and signed scalar first jet on the one physically
selected subdivision; both use the unchanged original affine connection. -/

def nativeCylinderEndpoint {K : Representative} {r m : ℕ}
    (G : ActualFixedArityCylinder K r) (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (z : ActualDisk) (c : Fin m → ℝ) : ActualProfiles r :=
  fun i => (intrinsicHolonomyTuple G.toOriginal (affineConnection A V c) z.val z.property i : Matrix2)

def nativeCylinderEndpointDerivativeOnSubdivision {K : Representative} {r m : ℕ}
    (G : ActualFixedArityCylinder K r) (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (h : ℝ) (n : ℕ) (z : ActualDisk) (c : Fin m → ℝ) :
    (Fin m → ℝ) →L[ℝ] ActualProfiles r :=
  ContinuousLinearMap.pi (fun i : Fin r =>
    (subdivisionEndpointDerivative h (originalOperatorAffineRow G.tori A V i c z) n).comp
      (originalOperatorDirectionRow G.tori V i z))

theorem actual_native_cylinder_has_its_true_endpoint_jet_on_one_subdivision
    (K : Representative) (r m : ℕ) (G : ActualFixedArityCylinder K r)
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K) (z : ActualDisk)
    (c : Fin m → ℝ) (h : ℝ) (n : ℕ) (hh : 0 < h) (hn : (n : ℝ) * h = 1)
    (hsmall : ∀ i : Fin r, |h| * ‖originalOperatorAffineRow G.tori A V i c z‖ < 1) :
    (∀ i : Fin r, nativeCylinderEndpoint G A V z c i =
      subdivisionEndpoint h (originalOperatorAffineRow G.tori A V i c z) n) ∧
    HasFDerivAt (nativeCylinderEndpoint G A V z)
      (nativeCylinderEndpointDerivativeOnSubdivision G A V h n z c) c := by
  let a := affineConnection A V c
  have hc (i : Fin r) :
      originalOperatorAffineRow G.tori A V i c z =
        matrixMultiplicationPath
          (curveCoefficientPath (𝓡 3) a.1 a.2.2 (G.tori.curve i z.val)
            (G.tori.curve_smooth i z.val z.property)) := by
    unfold originalOperatorAffineRow
    rw [actual_original_curve_disk_paths_eq K r]
  have hE (i : Fin r) :
      originalOperatorDirectionRow G.tori V i z =
        matrixMultiplicationPathCLM.comp
          (finitePathCombinationCLM (fun j => curveCoefficientPath (𝓡 3) (V j).1 (V j).2.2
            (G.tori.curve i z.val) (G.tori.curve_smooth i z.val z.property))) := by
    unfold originalOperatorDirectionRow
    simp only [actual_original_curve_disk_paths_eq K r]
  constructor
  · intro i
    rw [hc i]
    apply Eq.symm
    exact subdivisionEndpoint_eq_holonomy
      (curveCoefficientPath (𝓡 3) a.1 a.2.2 (G.tori.curve i z.val)
        (G.tori.curve_smooth i z.val z.property)) (fun t => a.2.1 _ _)
      hh (hc i ▸ hsmall i) n hn
  · apply hasFDerivAt_pi.mpr
    intro i
    have hi := curveHolonomy_affine_hasFDerivAt (𝓡 3) A.1 (fun q => (V q).1)
      A.2.1 (fun q => (V q).2.1) A.2.2 (fun q => (V q).2.2)
      (G.tori.curve i z.val) (G.tori.curve_smooth i z.val z.property)
      c hh (hc i ▸ hsmall i) n hn
    change HasFDerivAt (fun d => nativeCylinderEndpoint G A V z d i)
      ((subdivisionEndpointDerivative h (originalOperatorAffineRow G.tori A V i c z) n).comp
        (originalOperatorDirectionRow G.tori V i z)) c
    simpa only [nativeCylinderEndpoint, hc, hE, intrinsicHolonomyTuple,
      ActualFixedArityCylinder.toOriginal, affineConnection, a] using hi

theorem native_signed_disk_rows_have_their_true_profile_chain
    (K : Representative) (r m : ℕ) (G : ActualFixedArityCylinder K r)
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K) (z : ActualDisk)
    (c : Fin m → ℝ) (D : (Fin m → ℝ) →L[ℝ] ActualProfiles r)
    (hD : HasFDerivAt (nativeCylinderEndpoint G A V z) D c) :
    (intrinsicIntegrand G.toOriginal (affineConnection A V c) z.val =
      G.signedDisk.density z.val * G.profileRealization.scalar (nativeCylinderEndpoint G A V z c)) ∧
    HasFDerivAt (fun a => intrinsicIntegrand G.toOriginal (affineConnection A V a) z.val)
      (G.signedDisk.density z.val •
        (fderiv ℝ G.profileRealization.scalar (nativeCylinderEndpoint G A V z c)).comp D) c := by
  have hc (a : Fin m → ℝ) :
      intrinsicIntegrand G.toOriginal (affineConnection A V a) z.val =
        G.signedDisk.density z.val * G.profileRealization.scalar (nativeCylinderEndpoint G A V z a) := by
    rw [intrinsicIntegrand, dif_pos z.property]
    exact congrArg (fun u : ℝ => G.signedDisk.density z.val * u)
      (actual_captured_profile_realizes_the_native_class K r G
        (intrinsicHolonomyTuple G.toOriginal (affineConnection A V a) z.val z.property)).symm
  refine ⟨hc c, ?_⟩
  rw [funext hc]
  exact ((G.profileRealization.smooth.differentiable (by simp)
    (nativeCylinderEndpoint G A V z c)).hasFDerivAt.comp c hD).const_smul
      (G.signedDisk.density z.val)

/-! A single actual fixed subdivision works over the entire finite tuple,
not an independently chosen subdivision for each torus or disk point. -/

abbrev ActualParamDisk (m : ℕ) := (Fin m → ℝ) × ActualDisk

theorem original_whole_native_affine_tuple_has_one_subdivision
    (K : Representative) (r m : ℕ) (Tn : ℕ → IntrinsicTori K r) (T : IntrinsicTori K r)
    (hT : ∀ i : Fin r, Tendsto (fun n => actualTimeTangentObservation (Tn n) i) atTop
      (𝓝 (actualTimeTangentObservation T i)))
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (S : Set (Fin m → ℝ)) (hS : IsCompact S) :
    let W := S ×ˢ (Set.univ : Set ActualDisk)
    let B := fun p : ActualParamDisk m × Fin r => originalOperatorAffineRow T A V p.2 p.1.1 p.1.2
    let Bn := fun n (p : ActualParamDisk m × Fin r) =>
      originalOperatorAffineRow (Tn n) A V p.2 p.1.1 p.1.2
    ∃ (k : ℕ) (h : ℝ), 0 < h ∧ (k : ℝ) * h = 1 ∧
      (∀ p ∈ W, ∀ i : Fin r, |h| * ‖B (p,i)‖ < 1) ∧
      (∀ᶠ n in atTop, ∀ p ∈ W, ∀ i : Fin r, |h| * ‖Bn n (p,i)‖ < 1) ∧
      TendstoUniformlyOn (fun n p => subdivisionEndpoint h (Bn n p) k)
        (fun p => subdivisionEndpoint h (B p) k) atTop (W ×ˢ Set.univ) ∧
      (∀ j : ℕ,
        let dj := iteratedFDeriv ℝ j (fun b : MatrixCoefficientPath => subdivisionEndpoint h b k)
        TendstoUniformlyOn (fun n p => dj (Bn n p)) (fun p => dj (B p)) atTop (W ×ˢ Set.univ)) := by
  let : CompactSpace ActualDisk := isCompact_iff_compactSpace.mp actual_disk_is_compact
  intro W B Bn
  have hComp : IsCompact (W ×ˢ (Set.univ : Set (Fin r))) :=
    (hS.prod isCompact_univ).prod isCompact_univ
  have hi (i : Fin r) := actual_native_affine_samples_on_one_compact_parameter_set K r m Tn T hT A V S hS i
  let b : Fin r → C(ActualParamDisk m,MatrixCoefficientPath) :=
    fun i => ⟨fun p => B (p,i),(hi i).1⟩
  have hb : Continuous b := continuous_of_discreteTopology
  have hB : Continuous B := continuous_eval.comp ((hb.comp continuous_snd).prodMk continuous_fst)
  have hBn : TendstoUniformlyOn Bn B atTop (W ×ˢ Set.univ) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    have hEach := Filter.eventually_all.mpr (fun i : Fin r =>
      Metric.tendstoUniformlyOn_iff.mp (hi i).2.2.1 ε hε)
    filter_upwards [hEach] with n hn p hp
    exact hn p.2 p.1 hp.1
  obtain ⟨k,h,hh,hkh,hs0,hsn,hv,hj⟩ :=
    the_same_compact_original_coefficients_admit_one_stable_subdivision
      hComp B Bn hB.continuousOn hBn
  refine ⟨k,h,hh,hkh,?_,?_,hv,hj⟩
  · intro p hp i
    exact hs0 (p,i) ⟨hp,Set.mem_univ i⟩
  · filter_upwards [hsn] with n hn p hp i
    exact hn (p,i) ⟨hp,Set.mem_univ i⟩

/-! Exact native uniform transport and first differential after observation
convergence, in the actual finite matrix tuple and operator norm. -/

open private assembleCoordinateDerivatives from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointDiskDerivative

private theorem native_finite_uniform_on
    {X F : Type*} [PseudoMetricSpace F] {r : ℕ} {S : Set X}
    {u : X → Fin r → F} {un : ℕ → X → Fin r → F}
    (h : ∀ i : Fin r, TendstoUniformlyOn (fun n x => un n x i) (fun x => u x i) atTop S) :
    TendstoUniformlyOn un u atTop S := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Filter.eventually_all.mpr (fun i : Fin r =>
    Metric.tendstoUniformlyOn_iff.mp (h i) ε hε)] with n hn x hx
  exact (dist_pi_lt_iff hε).2 (fun i => hn i x hx)

private theorem native_uniform_congr_on_eventually
    {X F : Type*} [PseudoMetricSpace F] {S : Set X}
    {u v : X → F} {un vn : ℕ → X → F}
    (hu : ∀ x ∈ S, u x = v x)
    (hn : ∀ᶠ n in atTop, ∀ x ∈ S, un n x = vn n x)
    (h : TendstoUniformlyOn vn v atTop S) : TendstoUniformlyOn un u atTop S := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hn, Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn hL x hx
  simpa only [hn x hx, hu x hx] using hL x hx

private theorem collapse_actual_one_coefficient_jet
    (f : MatrixCoefficientPath → Matrix2) (x : MatrixCoefficientPath) :
    continuousMultilinearCurryFin1 ℝ MatrixCoefficientPath Matrix2 (iteratedFDeriv ℝ 1 f x) =
      fderiv ℝ f x := by
  apply ContinuousLinearMap.ext
  intro v
  rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]

theorem the_native_compact_cylinder_endpoint_and_its_affine_derivative_converge
    (K : Representative) (r m : ℕ) (Gn : ℕ → ActualFixedArityCylinder K r)
    (G : ActualFixedArityCylinder K r)
    (hT : ∀ i : Fin r, Tendsto (fun n => actualTimeTangentObservation (Gn n).tori i) atTop
      (𝓝 (actualTimeTangentObservation G.tori i)))
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (S : Set (Fin m → ℝ)) (hS : IsCompact S) :
    let W := S ×ˢ (Set.univ : Set ActualDisk)
    let U := fun p : ActualParamDisk m => nativeCylinderEndpoint G A V p.2 p.1
    let Un := fun n (p : ActualParamDisk m) => nativeCylinderEndpoint (Gn n) A V p.2 p.1
    let D := fun p : ActualParamDisk m => fderiv ℝ (nativeCylinderEndpoint G A V p.2) p.1
    let Dn := fun n (p : ActualParamDisk m) => fderiv ℝ (nativeCylinderEndpoint (Gn n) A V p.2) p.1
    ContinuousOn U W ∧ ContinuousOn D W ∧
      TendstoUniformlyOn Un U atTop W ∧ TendstoUniformlyOn Dn D atTop W := by
  let : CompactSpace ActualDisk := isCompact_iff_compactSpace.mp actual_disk_is_compact
  intro W U Un D Dn
  have hW : IsCompact W := hS.prod isCompact_univ
  let B := fun (i : Fin r) (q : ActualParamDisk m) => originalOperatorAffineRow G.tori A V i q.1 q.2
  let Bn := fun n (i : Fin r) (q : ActualParamDisk m) =>
    originalOperatorAffineRow (Gn n).tori A V i q.1 q.2
  let E := fun (i : Fin r) (q : ActualParamDisk m) => originalOperatorDirectionRow G.tori V i q.2
  let En := fun n (i : Fin r) (q : ActualParamDisk m) => originalOperatorDirectionRow (Gn n).tori V i q.2
  have hRows (i : Fin r) :=
    actual_native_affine_samples_on_one_compact_parameter_set K r m
      (fun n => (Gn n).tori) G.tori hT A V S hS i
  obtain ⟨k,h,hh,hkh,small,smalln,hEnd,hEndD⟩ :=
    original_whole_native_affine_tuple_has_one_subdivision K r m
      (fun n => (Gn n).tori) G.tori hT A V S hS
  let T := fun q : ActualParamDisk m => fun i : Fin r => subdivisionEndpoint h (B i q) k
  let Tn := fun n (q : ActualParamDisk m) i => subdivisionEndpoint h (Bn n i q) k
  let L := fun i (q : ActualParamDisk m) => subdivisionEndpointDerivative h (B i q) k
  let Ln := fun n i (q : ActualParamDisk m) => subdivisionEndpointDerivative h (Bn n i q) k
  have hB (i : Fin r) : Continuous (B i) := (hRows i).1
  have hE (i : Fin r) : Continuous (E i) := (hRows i).2.1.comp continuous_snd
  have hEConv (i : Fin r) :
      TendstoUniformlyOn (fun n q => En n i q) (fun q => E i q) atTop W := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp (hRows i).2.2.2 ε hε] with n hn q hq
    exact hn q.2
  have hT0 (i : Fin r) : ContinuousOn (fun q => T q i) W := by
    let O : Set MatrixCoefficientPath := {x | |h| * ‖x‖ < 1}
    have hA : ContinuousOn (fun x => subdivisionEndpoint h x k) O :=
      fun a ha => (subdivisionEndpoint_contDiffAt h a ha k).continuousAt.continuousWithinAt
    exact hA.comp (hB i).continuousOn fun q hq => small q hq i
  have hL0 (i : Fin r) : ContinuousOn (L i) W := by
    let O : Set MatrixCoefficientPath := {x | |h| * ‖x‖ < 1}
    have hA : ContinuousOn (fderiv ℝ (fun x => subdivisionEndpoint h x k)) O :=
      fun a ha => ((subdivisionEndpoint_contDiffAt h a ha k).continuousAt_fderiv (by simp)).continuousWithinAt
    exact ((hA.congr fun a ha => (subdivisionEndpoint_hasFDerivAt h a ha k).fderiv.symm).comp
      (hB i).continuousOn fun q hq => small q hq i)
  have hTConv : TendstoUniformlyOn Tn T atTop W := by
    apply native_finite_uniform_on
    intro i
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hEnd ε hε] with n hn q hq
    exact hn (q,i) ⟨hq,Set.mem_univ i⟩
  have hLConv (i : Fin r) : TendstoUniformlyOn (fun n q => Ln n i q) (L i) atTop W := by
    let hOne := continuousMultilinearCurryFin1 ℝ MatrixCoefficientPath Matrix2
    have hFC := hOne.isometry.uniformContinuous.comp_tendstoUniformlyOn (hEndD 1)
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [smalln, Metric.tendstoUniformlyOn_iff.mp hFC ε hε] with n hn hf q hq
    have hf0 := hf (q,i) ⟨hq,Set.mem_univ i⟩
    dsimp only [hOne, Function.comp_apply] at hf0
    rw [collapse_actual_one_coefficient_jet, collapse_actual_one_coefficient_jet,
      (subdivisionEndpoint_hasFDerivAt h (B i q) (small q hq i) k).fderiv,
      (subdivisionEndpoint_hasFDerivAt h (Bn n i q) (hn q hq i) k).fderiv] at hf0
    exact hf0
  let slot := fun (q : ActualParamDisk m) (i : Fin r) => (L i q).comp (E i q)
  let slotn := fun n (q : ActualParamDisk m) (i : Fin r) => (Ln n i q).comp (En n i q)
  have hSlotC : ContinuousOn slot W := continuousOn_pi.mpr fun i =>
    ContinuousOn.clm_comp (𝕜 := ℝ) (hL0 i) (hE i).continuousOn
  have hSlot : TendstoUniformlyOn slotn slot atTop W := by
    apply native_finite_uniform_on
    intro i
    let comp := fun p : (MatrixCoefficientPath →L[ℝ] Matrix2) × DirectionRows m => p.1.comp p.2
    have hc : Continuous comp := Continuous.clm_comp (𝕜 := ℝ) continuous_fst continuous_snd
    exact uniformly_postcompose_at_compact_image hW ((hL0 i).prodMk (hE i).continuousOn)
      (native_uniform_pair_on (hLConv i) (hEConv i)) comp (fun _ _ => hc.continuousAt)
  let assemble := assembleCoordinateDerivatives m r
  have hDSlot : TendstoUniformlyOn (fun n q => assemble (slotn n q))
      (fun q => assemble (slot q)) atTop W :=
    uniformly_postcompose_at_compact_image hW hSlotC hSlot assemble (fun _ _ => assemble.continuous.continuousAt)
  have hTrue (q : ActualParamDisk m) (hq : q ∈ W) :
      U q = T q ∧ D q = assemble (slot q) := by
    have h := actual_native_cylinder_has_its_true_endpoint_jet_on_one_subdivision
      K r m G A V q.2 q.1 h k hh hkh (small q hq)
    exact ⟨funext h.1,h.2.fderiv⟩
  have hTrueN : ∀ᶠ n in atTop, ∀ q ∈ W,
      Un n q = Tn n q ∧ Dn n q = assemble (slotn n q) := by
    filter_upwards [smalln] with n hn q hq
    have h := actual_native_cylinder_has_its_true_endpoint_jet_on_one_subdivision
      K r m (Gn n) A V q.2 q.1 h k hh hkh (hn q hq)
    exact ⟨funext h.1,h.2.fderiv⟩
  refine ⟨(continuousOn_pi.mpr hT0).congr (fun q hq => (hTrue q hq).1),
    (assemble.continuous.comp_continuousOn hSlotC).congr (fun q hq => (hTrue q hq).2),?_,?_⟩
  · exact native_uniform_congr_on_eventually (fun q hq => (hTrue q hq).1)
      (hTrueN.mono fun n hn q hq => (hn q hq).1) hTConv
  · exact native_uniform_congr_on_eventually (fun q hq => (hTrue q hq).2)
      (hTrueN.mono fun n hn q hq => (hn q hq).2) hDSlot

/-! Profile variation is evaluated at the same native SU₂ tuple; the profile
itself varies on a fixed compact box, separately from its matrix input. -/

private theorem uniform_profile_evaluation_at_same_compact_points {X E F : Type*}
    [TopologicalSpace X] [PseudoMetricSpace E] [PseudoMetricSpace F]
    {S : Set X} (hS : IsCompact S) {U : X → E} {Un : ℕ → X → E}
    (hU : ContinuousOn U S) (hu : TendstoUniformlyOn Un U atTop S)
    {K : Set E} (hIn : ∀ᶠ n in atTop, MapsTo (Un n) S K)
    {P : E → F} {Pn : ℕ → E → F} (hP : Continuous P)
    (hp : TendstoUniformlyOn Pn P atTop K) :
    TendstoUniformlyOn (fun n x => Pn n (Un n x)) (fun x => P (U x)) atTop S := by
  have hTransport := uniformly_postcompose_at_compact_image hS hU hu P (fun _ _ => hP.continuousAt)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hIn, Metric.tendstoUniformlyOn_iff.mp hp (ε/2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp hTransport (ε/2) (half_pos hε)] with n hn hProf hMove x hx
  have h1 : dist (Pn n (Un n x)) (P (Un n x)) < ε/2 := by
    simpa only [dist_comm] using hProf (Un n x) (hn hx)
  have h2 : dist (P (Un n x)) (P (U x)) < ε/2 := by
    simpa only [dist_comm] using hMove x hx
  have h3 := (dist_triangle (Pn n (Un n x)) (P (Un n x)) (P (U x))).trans_lt (add_lt_add h1 h2)
  simpa only [dist_comm, add_halves] using h3

/-! The original signed density multiplies actual class-value and differential
without factoring to a different gauge or disk. -/

open private actual_su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative

private theorem actual_matrix_profile_chart_is_compact (r : ℕ) :
    IsCompact {u : ActualProfiles r | ‖u‖ ≤ 2} := by
  have he : {u : ActualProfiles r | ‖u‖ ≤ 2} =
      Metric.closedBall (0 : ActualProfiles r) 2 := by
    ext u
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  rw [he]
  exact isCompact_closedBall _ _

private theorem native_cylinder_endpoints_are_in_actual_profile_chart
    {K : Representative} {r m : ℕ} (G : ActualFixedArityCylinder K r)
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (z : ActualDisk) (c : Fin m → ℝ) :
    nativeCylinderEndpoint G A V z c ∈ {u : ActualProfiles r | ‖u‖ ≤ 2} := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).2
  intro i
  exact (actual_su2_norm_le_one
    (intrinsicHolonomyTuple G.toOriginal (affineConnection A V c) z.val z.property i)).trans (by norm_num)

private theorem profile_uniform_of_compact_reads
    {K : Representative} {r : ℕ}
    (Gn : ℕ → ActualFixedArityCylinder K r) (G : ActualFixedArityCylinder K r)
    (ho : ActualCompactCylinderObservationConvergence Gn G) :
    TendstoUniformlyOn (fun n => (Gn n).profileRealization.scalar)
        G.profileRealization.scalar atTop {u : ActualProfiles r | ‖u‖ ≤ 2} ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (Gn n).profileRealization.scalar)
        (fderiv ℝ G.profileRealization.scalar) atTop {u : ActualProfiles r | ‖u‖ ≤ 2} := by
  let : CompactSpace (ActualProfileChart r) :=
    isCompact_iff_compactSpace.mp (actual_matrix_profile_chart_is_compact r)
  have h0 := uniform_read_of_compact_continuous_maps ho.profile
  have h1 := uniform_read_of_compact_continuous_maps ho.profileDifferential
  constructor
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp h0 ε hε] with n hn y hy
    exact hn ⟨y,hy⟩
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp h1 ε hε] with n hn y hy
    exact hn ⟨y,hy⟩

def actualSignedOriginalRow {K : Representative} {r m : ℕ}
    (G : ActualFixedArityCylinder K r) (A : SmoothConnection K)
    (V : Fin m → SmoothConnection K) (c : Fin m → ℝ) (z : ℂ) : ℝ :=
  intrinsicIntegrand G.toOriginal (affineConnection A V c) z

def actualSignedOriginalDifferentialRow {K : Representative} {r m : ℕ}
    (G : ActualFixedArityCylinder K r) (A : SmoothConnection K)
    (V : Fin m → SmoothConnection K) (c : Fin m → ℝ) (z : ℂ) :
    (Fin m → ℝ) →L[ℝ] ℝ :=
  if ‖z‖ ≤ 1 then fderiv ℝ (fun t => actualSignedOriginalRow G A V t z) c else 0

theorem the_same_original_signed_generator_rows_have_their_uniform_compact_first_limit
    (K : Representative) (r m : ℕ) (Gn : ℕ → ActualFixedArityCylinder K r)
    (G : ActualFixedArityCylinder K r) (ho : ActualCompactCylinderObservationConvergence Gn G)
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (S : Set (Fin m → ℝ)) (hS : IsCompact S) :
    let W := S ×ˢ (Set.univ : Set ActualDisk)
    TendstoUniformlyOn (fun n (p : ActualParamDisk m) => actualSignedOriginalRow (Gn n) A V p.1 p.2.val)
      (fun p => actualSignedOriginalRow G A V p.1 p.2.val) atTop W ∧
    TendstoUniformlyOn
      (fun n (p : ActualParamDisk m) => actualSignedOriginalDifferentialRow (Gn n) A V p.1 p.2.val)
      (fun p => actualSignedOriginalDifferentialRow G A V p.1 p.2.val) atTop W := by
  let : CompactSpace ActualDisk := isCompact_iff_compactSpace.mp actual_disk_is_compact
  intro W
  have hW : IsCompact W := hS.prod isCompact_univ
  let U := fun p : ActualParamDisk m => nativeCylinderEndpoint G A V p.2 p.1
  let Un := fun n (p : ActualParamDisk m) => nativeCylinderEndpoint (Gn n) A V p.2 p.1
  let D := fun p : ActualParamDisk m => fderiv ℝ (nativeCylinderEndpoint G A V p.2) p.1
  let Dn := fun n (p : ActualParamDisk m) => fderiv ℝ (nativeCylinderEndpoint (Gn n) A V p.2) p.1
  obtain ⟨hu,hd,huL,hdL⟩ := the_native_compact_cylinder_endpoint_and_its_affine_derivative_converge
    K r m Gn G ho.curves A V S hS
  have hIn : ∀ᶠ n in atTop, MapsTo (Un n) W {u : ActualProfiles r | ‖u‖ ≤ 2} :=
    Eventually.of_forall fun n p hp => native_cylinder_endpoints_are_in_actual_profile_chart (Gn n) A V p.2 p.1
  have hProf := profile_uniform_of_compact_reads Gn G ho
  let c0 := fun p : ActualParamDisk m => G.profileRealization.scalar (U p)
  let c0n := fun n (p : ActualParamDisk m) => (Gn n).profileRealization.scalar (Un n p)
  let c1 := fun p : ActualParamDisk m => (fderiv ℝ G.profileRealization.scalar (U p)).comp (D p)
  let c1n := fun n (p : ActualParamDisk m) =>
    (fderiv ℝ (Gn n).profileRealization.scalar (Un n p)).comp (Dn n p)
  let w := fun p : ActualParamDisk m => G.signedDisk.density p.2.val
  let wn := fun n (p : ActualParamDisk m) => (Gn n).signedDisk.density p.2.val
  have hwC : Continuous w := (actualSignedDiskObservation G).continuous.comp continuous_snd
  have hw : TendstoUniformlyOn wn w atTop W := by
    have hh := uniform_read_of_compact_continuous_maps ho.density
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp hh ε hε] with n hn p hp
    exact hn p.2
  have h0L : TendstoUniformlyOn c0n c0 atTop W :=
    uniform_profile_evaluation_at_same_compact_points hW hu huL hIn G.profileRealization.smooth.continuous hProf.1
  have h0C : ContinuousOn c0 W := G.profileRealization.smooth.continuous.comp_continuousOn hu
  have hDiffC : Continuous (fderiv ℝ G.profileRealization.scalar) :=
    G.profileRealization.smooth.continuous_fderiv (by simp)
  have hDL := uniform_profile_evaluation_at_same_compact_points hW hu huL hIn hDiffC hProf.2
  let op := fun p : (ActualProfiles r →L[ℝ] ℝ) × ((Fin m → ℝ) →L[ℝ] ActualProfiles r) =>
    p.1.comp p.2
  have hop : Continuous op := Continuous.clm_comp (𝕜 := ℝ) continuous_fst continuous_snd
  have h1C : ContinuousOn c1 W := ContinuousOn.clm_comp (𝕜 := ℝ) (hDiffC.comp_continuousOn hu) hd
  have h1L : TendstoUniformlyOn c1n c1 atTop W :=
    uniformly_postcompose_at_compact_image hW ((hDiffC.comp_continuousOn hu).prodMk hd)
      (native_uniform_pair_on hDL hdL) op (fun _ _ => hop.continuousAt)
  let mul := fun p : ℝ × ℝ => p.1 * p.2
  have hmul : Continuous mul := continuous_fst.mul continuous_snd
  let smul := fun p : ℝ × ((Fin m → ℝ) →L[ℝ] ℝ) => p.1 • p.2
  have hsmul : Continuous smul := continuous_fst.smul continuous_snd
  have hR0 : TendstoUniformlyOn (fun n p => wn n p * c0n n p) (fun p => w p * c0 p) atTop W :=
    uniformly_postcompose_at_compact_image hW (hwC.continuousOn.prodMk h0C) (native_uniform_pair_on hw h0L)
      mul (fun _ _ => hmul.continuousAt)
  have hR1 : TendstoUniformlyOn (fun n p => wn n p • c1n n p) (fun p => w p • c1 p) atTop W :=
    uniformly_postcompose_at_compact_image hW (hwC.continuousOn.prodMk h1C) (native_uniform_pair_on hw h1L)
      smul (fun _ _ => hsmul.continuousAt)
  have hFormula (G' : ActualFixedArityCylinder K r) (p : ActualParamDisk m) :
      actualSignedOriginalRow G' A V p.1 p.2.val =
        G'.signedDisk.density p.2.val * G'.profileRealization.scalar (nativeCylinderEndpoint G' A V p.2 p.1) ∧
      actualSignedOriginalDifferentialRow G' A V p.1 p.2.val =
        G'.signedDisk.density p.2.val •
          (fderiv ℝ G'.profileRealization.scalar (nativeCylinderEndpoint G' A V p.2 p.1)).comp
            (fderiv ℝ (nativeCylinderEndpoint G' A V p.2) p.1) := by
    -- For each original atom the true affine holonomy is smooth on the whole parameter space.
    have h0 := KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative.the_same_original_boundary_intrinsic_generator_has_its_actual_ambient_class_derivative K G'.toOriginal
    obtain ⟨_,_,_,_,_,hVar⟩ := h0
    have hSmooth : ContDiff ℝ (∞ : ℕ∞ω) (nativeCylinderEndpoint G' A V p.2) :=
      (hVar m A V p.2.val p.2.property).1
    have dh : DifferentiableAt ℝ (nativeCylinderEndpoint G' A V p.2) p.1 :=
      (hSmooth.differentiable (by simp)) p.1
    have hChain := native_signed_disk_rows_have_their_true_profile_chain K r m G' A V p.2 p.1 _ dh.hasFDerivAt
    refine ⟨hChain.1, ?_⟩
    rw [actualSignedOriginalDifferentialRow, if_pos p.2.property]
    exact hChain.2.fderiv
  refine ⟨native_uniform_congr_on_eventually (fun p _ => (hFormula G p).1)
      (Eventually.of_forall fun n p _ => (hFormula (Gn n) p).1) hR0, ?_⟩
  exact native_uniform_congr_on_eventually (fun p _ => (hFormula G p).2)
    (Eventually.of_forall fun n p _ => (hFormula (Gn n) p).2) hR1

/-! Original value and first affine jet from compact geometric observations,
using the true signed disk integral and original derivative read. -/

private theorem integral_eq_original_closed_disk_of_zero
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : ℂ → Y) (hf : ∀ z : ℂ, ¬ ‖z‖ ≤ 1 → f z = 0) :
    (∫ z : ℂ, f z) = ∫ z in {z : ℂ | ‖z‖ ≤ 1}, f z := by
  let s : Set ℂ := {z | ‖z‖ ≤ 1}
  change (∫ z : ℂ, f z) = ∫ z in s, f z
  rw [← integral_indicator actual_disk_is_compact.measurableSet]
  congr 1
  funext z
  by_cases hz : z ∈ s
  · exact (indicator_of_mem hz f).symm
  · rw [indicator_of_notMem hz f,hf z hz]

theorem the_same_original_cylinder_values_and_first_affine_jets_follow_compact_observations
    (K : Representative) (r : ℕ) (Gn : ℕ → ActualFixedArityCylinder K r)
    (G : ActualFixedArityCylinder K r) (ho : ActualCompactCylinderObservationConvergence Gn G)
    (m : ℕ) (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (S : Set (Fin m → ℝ)) (hS : IsCompact S) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ c ∈ S, ∀ j : ℕ, j ≤ 1 →
      ‖iteratedFDeriv ℝ j (fun y =>
        intrinsicValue (Gn n).toOriginal (affineConnection A V y) -
          intrinsicValue G.toOriginal (affineConnection A V y)) c‖ < ε := by
  let v (H : ActualFixedArityCylinder K r) (c : Fin m → ℝ) :=
    intrinsicValue H.toOriginal (affineConnection A V c)
  let R (H : ActualFixedArityCylinder K r) := actualSignedOriginalRow H A V
  let D (H : ActualFixedArityCylinder K r) := actualSignedOriginalDifferentialRow H A V
  let W := S ×ˢ (Set.univ : Set ActualDisk)
  let s : Set ℂ := {z | ‖z‖ ≤ 1}
  have hInt (H : ActualFixedArityCylinder K r) :
      (∀ c, Integrable (R H c) volume ∧ Integrable (D H c) volume) ∧
      ∀ c, HasFDerivAt (v H) (∫ z : ℂ, D H c z) c := by
    have p := KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedFirstVariation.the_same_original_boundary_intrinsic_generator_has_its_actual_integrated_first_variation
      K H.toOriginal m A V
    exact ⟨p.2.1,p.2.2.1⟩
  have hValue (H : ActualFixedArityCylinder K r) (c : Fin m → ℝ) :
      v H c = ∫ z in s, R H c z :=
    integral_eq_original_closed_disk_of_zero (R H c)
      (fun z hz => by simp [R,actualSignedOriginalRow,intrinsicIntegrand,hz])
  have hDiff (H : ActualFixedArityCylinder K r) (c : Fin m → ℝ) :
      HasFDerivAt (v H) (∫ z in s, D H c z) c := by
    have hE := integral_eq_original_closed_disk_of_zero (D H c)
      (fun z hz => by simp [D,actualSignedOriginalDifferentialRow,hz])
    exact hE ▸ ((hInt H).2 c)
  have hv := the_same_original_signed_generator_rows_have_their_uniform_compact_first_limit
    K r m Gn G ho A V S hS
  have hr0 : ∀ ε > 0, ∀ᶠ n in atTop, ∀ c ∈ S, ∀ z : ActualDisk,
      ‖R (Gn n) c z.val - R G c z.val‖ < ε := by
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv.1 ε hε] with n hn c hc z
    simpa only [dist_eq_norm, norm_sub_rev] using hn (c,z) ⟨hc,Set.mem_univ z⟩
  have hr1 : ∀ ε > 0, ∀ᶠ n in atTop, ∀ c ∈ S, ∀ z : ActualDisk,
      ‖D (Gn n) c z.val - D G c z.val‖ < ε := by
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv.2 ε hε] with n hn c hc z
    simpa only [dist_eq_norm, norm_sub_rev] using hn (c,z) ⟨hc,Set.mem_univ z⟩
  have h0 := the_actual_closed_disk_integral_preserves_its_uniform_observation_limit
    (R G) (fun n => R (Gn n)) (fun c _ => (hInt G).1 c |>.1.integrableOn)
    (fun n c _ => (hInt (Gn n)).1 c |>.1.integrableOn) hr0
  have h1 := the_actual_closed_disk_integral_preserves_its_uniform_observation_limit
    (D G) (fun n => D (Gn n)) (fun c _ => (hInt G).1 c |>.2.integrableOn)
    (fun n c _ => (hInt (Gn n)).1 c |>.2.integrableOn) hr1
  intro ε hε
  filter_upwards [h0 ε hε,h1 ε hε] with n hn hn' c hc j hj
  have hj0 : j = 0 ∨ j = 1 := by omega
  rcases hj0 with hj0|hj1
  · subst j
    rw [norm_iteratedFDeriv_zero]
    change ‖v (Gn n) c - v G c‖ < ε
    rw [hValue (Gn n) c,hValue G c]
    exact hn c hc
  · subst j
    rw [norm_iteratedFDeriv_one]
    change ‖fderiv ℝ (v (Gn n) - v G) c‖ < ε
    rw [((hDiff (Gn n) c).sub (hDiff G c)).fderiv]
    exact hn' c hc

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability
