import KnotHolonomy.ProofExecution20261113.OriginalEndConeCompactChartsHaveTheirActualFirstJetEstimate
import KnotHolonomy.Dots.Development.SphereIntegration.ComplementTubeBall
import KnotHolonomy.Dots.Development.SphereIntegration.TubeArclengthSpatialChart

/-! A finite buffered axis and regular chart cover of the same original cone end. -/

noncomputable section

open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators Matrix ENNReal
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.FullContracts20261013

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalEndConeHasItsActualFiniteRegularAndAxisCover

private abbrev P (K : Representative) := Complement K
private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev I := 𝓡 3
private abbrev Iₑ := 𝓘(ℝ,E)
private abbrev ext {K : Representative} (q : P K) := extChartAt I q

/-- The open arc with a positive real-part buffer inside the actual longitude chart. -/
def smallerArc (c : Circle) : Set Circle := {s | (1 / 2 : ℝ) < (↑(c⁻¹ * s) : ℂ).re}

/-- The same tube ball and the actual inverse longitude, with the buffered arc. -/
def axisRegion (K : Representative) (R : ℝ) (c : Circle) : Set (P K) :=
  complementTubeBall K R ∩ (fun q : P K => (tubeInverse K q).1) ⁻¹' smallerArc c

/-- The physical restriction region in the original axis plateau estimate. -/
def axisPlateauRegion (K : Representative) (R : ℝ) (c : Circle) : Set (P K) :=
  complementTubeBall K R ∩ {q : P K | (tubeInverse K q).1 ∈ tubeLongitudeArc c}

/-- The buffered region in the actual arclength chart, with the normal axis filled in. -/
def axisCoordinateRegion (K : Representative) (R : ℝ) (c : Circle) : Set E :=
  tubeArclengthSpatialRegion K c R ∩
    (fun w => ((tubeArclengthSpatialChart K c).symm w).1) ⁻¹' smallerArc c

/-- The normalized chart region from the original regular first-jet estimate. -/
def regularDomain {K : Representative} (q : P K) (L : E ≃L[ℝ] E) (r : ℝ) : Set (P K) :=
  (ext q).source ∩ (fun p : P K => L.symm (ext q p - ext q q)) ⁻¹' Metric.ball (0 : E) r

open scoped Classical in
/-- The original regular estimate with its witnesses exposed for this particular chart. -/
def RegularChartEstimate (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (q : P K)
    (L : E ≃L[ℝ] E) (r m M C : ℝ) : Prop :=
  let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
  let W := WithLp 2 (E × ℝ)
  let μ := patchedConeMeasure K (n : ℝ)
  let g := BoundaryConeMetric.metric K (n : ℝ) hn
  let e := patchedConeFrame K (n : ℝ) 1
  let D := trivialNativeCovariantDerivative (M := P K) I ℝ
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let s := SourceCoordinateDensity.coordinates K 1
  let ρ₀ := SourceCoordinateDensity.density K (n : ℝ) 1
  let rows := fun J : V =>
    let curl := (WithLp.toLp 2 (![J (1,2) - J (2,1),J (2,0) - J (0,2),
      J (0,1) - J (1,0)] : Fin 3 → ℝ) : E)
    let div := -(∑ i : Fin 3, J (i,i))
    (WithLp.toLp 2 (curl,div) : W)
  let c := ext q
  let x := c q
  0 < r ∧ 0 < m ∧ 0 < M ∧ 0 < C ∧
  (∀ i : Fin 3, mfderiv Iₑ I c.symm x (L (basis i)) = e q i) ∧
  let z := fun w : E => x + L w
  let U := regularDomain q L r
  let ψ := fun w : E => s (c.symm (z w))
  let ρ := fun w : E => |(fderiv ℝ ψ w).toLinearMap.det| * ρ₀ (ψ w)
  (∀ w ∈ Metric.closedBall (0 : E) r, z w ∈ c.target ∧ m ≤ ρ w ∧ ρ w ≤ M) ∧
  Measure.map (fun p : P K => L.symm (c p - x)) (μ.restrict U) =
    ((volume : Measure E).restrict (Metric.ball 0 r)).withDensity (fun w => ENNReal.ofReal (ρ w)) ∧
  ∀ a : (p : P K) → TangentSpace I p →L[ℝ] ℝ,
    let T := fun p : P K => ContinuousMultilinearMap.ofSubsingleton ℝ
      (TangentSpace I p) ℝ (0 : Fin 1) (a p)
    CovariantSobolev.SmoothTensor ℝ T →
    (∃ S : Set (P K), IsCompact S ∧ S ⊆ U ∧ ∀ p ∉ S, a p = 0) →
    let coef := fun (i : Fin 3) (w : E) =>
      if w ∈ Metric.ball (0 : E) r then
        a (c.symm (z w)) (mfderiv Iₑ I c.symm (z w) (L (basis i)))
      else 0
    let du := fun w : E => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
      fderiv ℝ (coef ij.2) w (basis ij.1)) : V)
    let α := fun p : P K => (WithLp.toLp 2 (fun i : Fin 3 => a p (e p i)) : E)
    let Q := fun p : P K => rows (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
      CovariantSobolev.jetAt ℝ g D T 1 p ![e p ij.1,e p ij.2]))
    (∀ i, ContDiff ℝ ∞ (coef i) ∧ HasCompactSupport (coef i)) ∧
    ∃ (hdu : MemLp du 2 (volume : Measure E)) (hα : MemLp α 2 μ) (hQ : MemLp Q 2 μ),
      ‖hdu.toLp du‖ ≤ C * (‖hQ.toLp Q‖ + ‖hα.toLp α‖)

/-- A selected chart and the whole original regular estimate for its exact parameters. -/
structure RegularChartData (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (q : P K) where
  L : E ≃L[ℝ] E
  r : ℝ
  m : ℝ
  M : ℝ
  C : ℝ
  estimate : RegularChartEstimate K n hn q L r m M C

def ExpectedWholeB2377 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ (hn : (n : ℝ) ≠ 0) (R : ℝ),
    0 < R → R ≤ innerRadius K →
    ∃ (A : Finset Circle) (Q : Finset (P K)) (F : ∀ q : P K, RegularChartData K n hn q),
      (⋃ c ∈ A, smallerArc c) = Set.univ ∧
      (∀ c ∈ A, closure (smallerArc c) ⊆ tubeLongitudeArc c ∧
        IsOpen (axisRegion K (R / 2) c) ∧ MeasurableSet (axisRegion K (R / 2) c) ∧
        axisRegion K (R / 2) c ⊆ axisPlateauRegion K R c ∧
        MeasurableSet (axisPlateauRegion K R c) ∧
        IsOpen (axisCoordinateRegion K (R / 2) c) ∧
        IsCompact (closure (axisCoordinateRegion K (R / 2) c)) ∧
        closure (axisCoordinateRegion K (R / 2) c) ⊆ tubeArclengthSpatialRegion K c R ∧
        ∀ q : P K, q ∈ axisRegion K (R / 2) c ↔
          ∃ w ∈ axisCoordinateRegion K (R / 2) c,
            ((tubeArclengthSpatialChart K c).symm w).2 ≠ 0 ∧
            tubeMap K (tubeSourceCover n ((tubeArclengthSpatialChart K c).symm w)) = (q : S3)) ∧
      IsCompact (complementTubeBall K (R / 2))ᶜ ∧
      (complementTubeBall K (R / 2))ᶜ ⊆
        (⋃ q ∈ Q, regularDomain q (F q).L ((F q).r / 2)) ∧
      (∀ q ∈ Q, q ∈ regularDomain q (F q).L ((F q).r / 2) ∧
        IsOpen (regularDomain q (F q).L ((F q).r / 2)) ∧
        MeasurableSet (regularDomain q (F q).L ((F q).r / 2)) ∧
        MeasurableSet (regularDomain q (F q).L (F q).r) ∧
        IsCompact (closure (regularDomain q (F q).L ((F q).r / 2))) ∧
        closure (regularDomain q (F q).L ((F q).r / 2)) ⊆ regularDomain q (F q).L (F q).r) ∧
      (⋃ c ∈ A, axisRegion K (R / 2) c) ∪
        (⋃ q ∈ Q, regularDomain q (F q).L ((F q).r / 2)) = Set.univ

private theorem rotation_real_continuous (c : Circle) :
    Continuous (fun s : Circle => (↑(c⁻¹ * s) : ℂ).re) :=
  Complex.continuous_re.comp (tubeLongitudeRotation_contMDiff c).continuous

private theorem smallerArc_open (c : Circle) : IsOpen (smallerArc c) :=
  isOpen_lt continuous_const (rotation_real_continuous c)

private theorem smallerArc_mem_self (c : Circle) : c ∈ smallerArc c := by
  change (1 / 2 : ℝ) < (↑(c⁻¹ * c) : ℂ).re
  rw [inv_mul_cancel]
  norm_num

private theorem smallerArc_closure (c : Circle) : closure (smallerArc c) ⊆ tubeLongitudeArc c := by
  have h : closure (smallerArc c) ⊆ {s : Circle | (1 / 2 : ℝ) ≤ (↑(c⁻¹ * s) : ℂ).re} :=
    closure_minimal (fun s hs => show (1 / 2 : ℝ) ≤ (↑(c⁻¹ * s) : ℂ).re from le_of_lt hs)
      (isClosed_le continuous_const (rotation_real_continuous c))
  intro s hs
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (h hs)

private theorem actual_axis_open (K : Representative) {R : ℝ} (hR : R ≤ tubeRadius K)
    {S : Set Circle} (hS : IsOpen S) :
    IsOpen (complementTubeBall K R ∩ (fun q : P K => (tubeInverse K q).1) ⁻¹' S) :=
  ((tubeInverse_contMDiffOn K).continuousOn.fst.mono
      (complementTubeBall_subset K hR)).isOpen_inter_preimage
    (complementTubeBall_isOpen K hR) hS

private theorem axis_region_subset_plateau (K : Representative) (c : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    axisRegion K (R / 2) c ⊆ axisPlateauRegion K R c := by
  have hHalf : R / 2 ≤ tubeRadius K := by linarith
  rintro p ⟨hp, hs⟩
  obtain ⟨ht, hr⟩ := (mem_complementTubeBall_iff K hHalf p).mp hp
  exact ⟨(mem_complementTubeBall_iff K hRt p).mpr ⟨ht, by linarith⟩,
    smallerArc_closure c (subset_closure hs)⟩

private theorem axis_coordinate_geometry (K : Representative) (c : Circle) {R : ℝ} (hR : 0 < R) :
    IsOpen (axisCoordinateRegion K (R / 2) c) ∧
      IsCompact (closure (axisCoordinateRegion K (R / 2) c)) ∧
      closure (axisCoordinateRegion K (R / 2) c) ⊆ tubeArclengthSpatialRegion K c R := by
  let D := tubeArclengthChart K c
  let H := arclengthSpatialCoordinates
  let J := D '' closure (smallerArc c)
  let B := H '' (J ×ˢ Metric.closedBall (0 : E2) (R / 2))
  have hsource : closure (smallerArc c) ⊆ D.source := smallerArc_closure c
  have hJ : IsCompact J :=
    isClosed_closure.isCompact.image_of_continuousOn (D.continuousOn.mono hsource)
  have hB : IsCompact B := (hJ.prod (isCompact_closedBall _ _)).image H.continuous
  have hO : IsOpen (axisCoordinateRegion K (R / 2) c) :=
    (tubeArclengthSpatialRegion_isOpen _ _ _).inter
      ((smallerArc_open c).preimage (tubeArclengthSpatialChart_symm_contMDiff K c).continuous.fst)
  have hOB : axisCoordinateRegion K (R / 2) c ⊆ B := by
    rintro w ⟨hw, hs⟩
    change (H.symm w).1 ∈ D.target ∧ (H.symm w).2 ∈ Metric.ball (0 : E2) (R / 2) at hw
    change D.symm (H.symm w).1 ∈ smallerArc c at hs
    refine ⟨H.symm w, ⟨⟨D.symm (H.symm w).1, subset_closure hs, D.right_inv hw.1⟩,
      Metric.ball_subset_closedBall hw.2⟩, H.apply_symm_apply w⟩
  have hBW : B ⊆ tubeArclengthSpatialRegion K c R := by
    rintro w ⟨u, ⟨⟨s, hs, he⟩, hu⟩, rfl⟩
    change (H.symm (H u)).1 ∈ D.target ∧ (H.symm (H u)).2 ∈ Metric.ball (0 : E2) R
    rw [H.symm_apply_apply, ← he]
    exact ⟨D.map_source (hsource hs), Metric.closedBall_subset_ball (by linarith) hu⟩
  exact ⟨hO, hB.closure_of_subset hOB, (closure_minimal hOB hB.isClosed).trans hBW⟩

private theorem axis_region_covered_image (K : Representative) (n : ℕ) (hn : 0 < n)
    (c : Circle) {R : ℝ} (hRt : R ≤ tubeRadius K) (q : P K) :
    q ∈ axisRegion K R c ↔
      ∃ w ∈ axisCoordinateRegion K R c, ((tubeArclengthSpatialChart K c).symm w).2 ≠ 0 ∧
        tubeMap K (tubeSourceCover n ((tubeArclengthSpatialChart K c).symm w)) = (q : S3) := by
  let A := tubeArclengthSpatialChart K c
  let D := tubeArclengthChart K c
  let H := arclengthSpatialCoordinates
  constructor
  · rintro ⟨hq, hs⟩
    obtain ⟨ht, hr⟩ := (mem_complementTubeBall_iff K hRt q).mp hq
    obtain ⟨v, hv⟩ := NormalCone.coverMap_surjective (Nat.ne_of_gt hn) (tubeInverse K q).2
    have hvnorm : ‖v‖ = ‖(tubeInverse K q).2‖ := by
      rw [← hv, NormalCone.coverMap_norm]
    have hvne : v ≠ 0 := by
      intro hz
      apply tubeInverse_normal_ne_zero K ht
      rw [hz, norm_zero] at hvnorm
      exact norm_eq_zero.mp hvnorm.symm
    let x : Source := ((tubeInverse K q).1, v)
    have hx : x ∈ A.source := by
      change x ∈ (tubeArclengthSpatialChart K c).source
      rw [tubeArclengthSpatialChart_source]
      exact smallerArc_closure c (subset_closure hs)
    have htarget : (H.symm (A x)).1 ∈ D.target := by
      have h := A.map_source hx
      change A x ∈ (tubeArclengthSpatialChart K c).target at h
      rw [tubeArclengthSpatialChart_target] at h
      exact h
    have hnormal : ‖(H.symm (A x)).2‖ < R := by
      change ‖(A.symm (A x)).2‖ < R
      rw [A.left_inv hx]
      simpa only [x, hvnorm] using hr
    have hball : (H.symm (A x)).2 ∈ Metric.ball (0 : E2) R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hnormal
    refine ⟨A x, ⟨⟨htarget, hball⟩, ?_⟩, ?_, ?_⟩
    · change (A.symm (A x)).1 ∈ smallerArc c
      rw [A.left_inv hx]
      exact hs
    · change (A.symm (A x)).2 ≠ 0
      rw [A.left_inv hx]
      exact hvne
    · change tubeMap K (tubeSourceCover n (A.symm (A x))) = (q : S3)
      rw [A.left_inv hx]
      have he : tubeSourceCover n x = tubeInverse K q := Prod.ext rfl hv
      rw [he]
      exact tubeInverse_right_inv K ht
  · rintro ⟨w, ⟨hw, hs⟩, _, he⟩
    let x := A.symm w
    change (H.symm w).1 ∈ D.target ∧ (H.symm w).2 ∈ Metric.ball (0 : E2) R at hw
    have hnorm : ‖(tubeSourceCover n x).2‖ < R := by
      change ‖NormalCone.coverMap n x.2‖ < R
      rw [NormalCone.coverMap_norm]
      change ‖(H.symm w).2‖ < R
      simpa only [Metric.mem_ball, dist_zero_right] using hw.2
    have hInv : tubeInverse K q = tubeSourceCover n x := by
      unfold tubeInverse
      rw [← he]
      exact (tubularHomeomorph K).left_inv (hnorm.trans_le hRt)
    refine ⟨⟨tubeSourceCover n x, hnorm, he⟩, ?_⟩
    change (tubeInverse K q).1 ∈ smallerArc c
    rw [hInv]
    exact hs

private def chosenRegularChart (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (q : P K) :
    RegularChartData K n hn q := Classical.choice (by
  have h :=
    OriginalEndConeCompactChartsHaveTheirActualFirstJetEstimate.the_same_original_end_cone_compact_charts_have_their_actual_first_jet_estimate K n hn q
  obtain ⟨L, r, m, M, C, h⟩ := h
  exact ⟨⟨L, r, m, M, C, h⟩⟩)

private theorem regular_domain_open {K : Representative} (q : P K) (L : E ≃L[ℝ] E) (r : ℝ) :
    IsOpen (regularDomain q L r) := by
  have h : ContinuousOn (fun p : P K => L.symm (ext q p - ext q q)) (ext q).source :=
    L.symm.continuous.comp_continuousOn ((continuousOn_extChartAt q).sub continuousOn_const)
  exact h.isOpen_inter_preimage (isOpen_extChartAt_source q) Metric.isOpen_ball

private theorem regular_geometry {K : Representative} {n : ℕ} {hn : (n : ℝ) ≠ 0}
    (q : P K) (D : RegularChartData K n hn q) :
    q ∈ regularDomain q D.L (D.r / 2) ∧
      IsCompact (closure (regularDomain q D.L (D.r / 2))) ∧
      closure (regularDomain q D.L (D.r / 2)) ⊆ regularDomain q D.L D.r := by
  let c := ext q
  let z := fun w : E => c q + D.L w
  let point := fun w : E => c.symm (z w)
  let B := point '' Metric.closedBall (0 : E) (D.r / 2)
  have h := D.estimate
  have hr : 0 < D.r := h.1
  have htarget : ∀ w ∈ Metric.closedBall (0 : E) D.r, z w ∈ c.target :=
    fun w hw => (h.2.2.2.2.2.1 w hw).1
  have hsmall : ∀ w ∈ Metric.closedBall (0 : E) (D.r / 2), z w ∈ c.target :=
    fun w hw => htarget w (Metric.closedBall_subset_closedBall (by linarith) hw)
  have hB : IsCompact B := (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm q).comp
      (continuous_const.add D.L.continuous).continuousOn hsmall)
  have hinner : regularDomain q D.L (D.r / 2) ⊆ B := by
    rintro p ⟨hp, hw⟩
    refine ⟨D.L.symm (c p - c q), Metric.ball_subset_closedBall hw, ?_⟩
    change c.symm (c q + D.L (D.L.symm (c p - c q))) = p
    rw [D.L.apply_symm_apply, show c q + (c p - c q) = c p by abel, c.left_inv hp]
  have houter : B ⊆ regularDomain q D.L D.r := by
    rintro p ⟨w, hw, rfl⟩
    refine ⟨c.map_target (hsmall w hw), ?_⟩
    change D.L.symm (c (c.symm (z w)) - c q) ∈ Metric.ball (0 : E) D.r
    rw [c.right_inv (hsmall w hw)]
    change D.L.symm (c q + D.L w - c q) ∈ Metric.ball (0 : E) D.r
    rw [add_sub_cancel_left, D.L.symm_apply_apply]
    exact Metric.closedBall_subset_ball (by linarith) hw
  refine ⟨⟨mem_extChartAt_source q, ?_⟩,
    hB.closure_of_subset hinner, (closure_minimal hinner hB.isClosed).trans houter⟩
  change D.L.symm (c q - c q) ∈ Metric.ball (0 : E) (D.r / 2)
  simpa only [sub_self, map_zero, Metric.mem_ball, dist_self] using (half_pos hr)

theorem the_same_original_end_cone_has_its_actual_finite_regular_and_axis_cover :
    ExpectedWholeB2377 := by
  classical
  intro K n hnpos hn R hR hRinner
  have hRt : R ≤ tubeRadius K :=
    hRinner.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  have hHalf : R / 2 ≤ tubeRadius K := by linarith
  obtain ⟨A, hA⟩ := isCompact_univ.elim_finite_subcover smallerArc smallerArc_open
    (fun c _ => mem_iUnion.mpr ⟨c, smallerArc_mem_self c⟩)
  let F := chosenRegularChart K n hn
  let U := fun q : P K => regularDomain q (F q).L ((F q).r / 2)
  have hU (q : P K) : IsOpen (U q) := regular_domain_open q (F q).L ((F q).r / 2)
  have hExterior := complementTubeBall_compl_isCompact K (half_pos hR) hHalf
  obtain ⟨Q, hQ⟩ := hExterior.elim_finite_subcover U hU
    (fun q _ => mem_iUnion.mpr ⟨q, (regular_geometry q (F q)).1⟩)
  refine ⟨A, Q, F, Set.Subset.antisymm (subset_univ _) hA, ?_, hExterior, hQ, ?_, ?_⟩
  · intro c _
    have hO : IsOpen (axisRegion K (R / 2) c) := actual_axis_open K hHalf (smallerArc_open c)
    have hV : IsOpen (axisPlateauRegion K R c) := actual_axis_open K hRt (tubeLongitudeArc_isOpen c)
    obtain ⟨hCoordOpen, hCoordCompact, hCoordSub⟩ := axis_coordinate_geometry K c hR
    exact ⟨smallerArc_closure c, hO, hO.measurableSet, axis_region_subset_plateau K c hR hRt,
      hV.measurableSet, hCoordOpen, hCoordCompact, hCoordSub,
      axis_region_covered_image K n hnpos c hHalf⟩
  · intro q _
    obtain ⟨hq, hCompact, hSub⟩ := regular_geometry q (F q)
    exact ⟨hq, hU q, (hU q).measurableSet, (regular_domain_open q (F q).L (F q).r).measurableSet,
      hCompact, hSub⟩
  · apply Set.Subset.antisymm (subset_univ _)
    intro q _
    by_cases hq : q ∈ complementTubeBall K (R / 2)
    · obtain ⟨c, hc, hs⟩ := mem_iUnion₂.mp (hA (mem_univ (tubeInverse K q).1))
      exact Or.inl (mem_iUnion₂.mpr ⟨c, hc, hq, hs⟩)
    · exact Or.inr (hQ hq)

end KnotHolonomy.ProofExecution20261113.OriginalEndConeHasItsActualFiniteRegularAndAxisCover
