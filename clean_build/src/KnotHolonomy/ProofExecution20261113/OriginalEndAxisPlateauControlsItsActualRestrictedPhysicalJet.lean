import KnotHolonomy.ProofExecution20261113.OriginalEndAxisPlateauUsesItsActualPhysicalGraphEnergy
import KnotHolonomy.ProofExecution20261113.OriginalEndScalarCoreKeepsItsActualAxisArclengthJets
import KnotHolonomy.ProofExecution20261113.OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
import KnotHolonomy.ProofExecution20261113.OriginalEndConeHasItsActualFiniteRegularAndAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalEndPlateauSetsHaveTheirActualGraphCutoffs

/-! The actual plateau estimate on a smaller physical patch of the original cone end. -/

noncomputable section

open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal InnerProductSpace BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration ReferenceConnection
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndAxisPlateauControlsItsActualRestrictedPhysicalJet


private abbrev P3 (K : Representative) := KnotHolonomy.Family.KnotComplement.Complement K
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open OriginalEndConeHasItsActualFiniteRegularAndAxisCover
  (smallerArc axisCoordinateRegion axisRegion axisPlateauRegion)

def ExpectedWholeB2382 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let JSpace := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let ASource := ℝ × E2
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let e := patchedConeFrame K (n : ℝ) 1
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let U₀ := fun r : ℝ => Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) r
    let Φ₀ := fun (s : Circle) (x : ASource) =>
      tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
    let R₀ := fun (c : CompatibleCover.deckSubgroup n) (x : ASource) =>
      (x.1, CompatibleCover.normalRotation c.val x.2)
    ∀ a : (q : P) → TangentSpace (𝓡 3) q →L[ℝ] ℝ,
      let T := fun q : P => ContinuousMultilinearMap.ofSubsingleton ℝ
        (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
      let read0 := fun q : P => (WithLp.toLp 2 (fun i => a q (e q i)) : E)
      let read1 := fun q : P => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        CovariantSobolev.jetAt ℝ g D T 1 q ![e q ij.1,e q ij.2]) : JSpace)
      CovariantSobolev.SmoothTensor ℝ T →
      (∀ s : Circle, ∃ r : ℝ, 0 < r ∧ r ≤ tubeRadius K ∧
        ∃ β : ASource → ASource →L[ℝ] ℝ, ContDiffOn ℝ ∞ β (U₀ r) ∧
        (∀ c x, x ∈ U₀ r → ∀ v : ASource, β (R₀ c x) (R₀ c v) = β x v) ∧
        ∀ x ∈ U₀ r, x.2 ≠ 0 → ∃ hx : Φ₀ s x ∉ range K, ∀ v : ASource,
          let q : P := ⟨Φ₀ s x,hx⟩
          β x v = a q ((mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse
            (mfderiv 𝓘(ℝ,ASource) (𝓡 3) (Φ₀ s) x
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))) →
      MemLp read0 2 μ → MemLp read1 2 μ →
      ∀ (c : Circle) (R : ℝ), 0 < R → R ≤ innerRadius K →
        let A := tubeArclengthSpatialChart K c
        let W := tubeArclengthSpatialRegion K c R
        let V := axisPlateauRegion K R c
        let Φ : E → S3 := fun x => tubeMap K (tubeSourceCover n (A.symm x))
        let U := W ∩ {x : E | (A.symm x).2 ≠ 0}
        let O := axisCoordinateRegion K (R / 2) c
        let Vsmall := axisRegion K (R / 2) c
        ∃ α : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ α W ∧
          (∀ x ∈ U, ∃ hx : Φ x ∉ range K,
            let q : P := ⟨Φ x,hx⟩
            let J := (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse.comp
              ((mfderiv 𝓘(ℝ,E) (𝓡 3) Φ x).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
            (∀ u : E, α x u = a q (J u)) ∧
            ∀ i j : Fin 3, fderiv ℝ α x (b i) (b j) =
              CovariantSobolev.jetAt ℝ g D T 1 q ![J (b i),J (b j)]) ∧
          let ν := (volume : Measure E).restrict W
          let X := fun x : E => (WithLp.toLp 2 (fun i => α x (b i)) : E)
          let Y := fun x : E => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
            fderiv ℝ α x (b ij.1) (b ij.2)) : JSpace)
          MemLp X 2 ν ∧ MemLp Y 2 ν ∧
          (∫ x, ‖X x‖ ^ 2 ∂ν) = (n : ℝ) * (∫ q in V, ‖read0 q‖ ^ 2 ∂μ) ∧
          (∫ x, ‖Y x‖ ^ 2 ∂ν) = (n : ℝ) * (∫ q in V, ‖read1 q‖ ^ 2 ∂μ) ∧
          let Z := WithLp 2 (E × ℝ)
          let rows := fun v : JSpace =>
            (WithLp.toLp 2
              ((WithLp.toLp 2 (![v (1,2)-v (2,1),v (2,0)-v (0,2),v (0,1)-v (1,0)] :
                Fin 3 → ℝ) : E), -(∑ i : Fin 3, v (i,i))) : Z)
          let pointRows := fun x => rows (Y x)
          let physicalRows := fun q => rows (read1 q)
          MemLp pointRows 2 ν ∧ MemLp physicalRows 2 (μ.restrict V) ∧
          (∀ x ∈ U, ∀ hx : Φ x ∉ range K,
            ‖pointRows x‖ = ‖physicalRows ⟨Φ x,hx⟩‖) ∧
          (∫ x, ‖pointRows x‖ ^ 2 ∂ν) =
            (n : ℝ) * (∫ q in V, ‖physicalRows q‖ ^ 2 ∂μ) ∧
          (∀ x ∈ U, ∀ hx : Φ x ∉ range K,
            x ∈ O ↔ (⟨Φ x,hx⟩ : P) ∈ Vsmall) ∧
          (∫ x in O, ‖Y x‖ ^ 2 ∂volume) = (n : ℝ) * (∫ q in Vsmall, ‖read1 q‖ ^ 2 ∂μ) ∧
          ∀ (χ : E → ℝ) (C : Set E) (aMax dMax : ℝ),
            ContDiff ℝ ∞ χ → IsCompact C → C ⊆ W → (∀ x ∉ C, χ x = 0) →
            0 ≤ aMax → 0 ≤ dMax →
            (∀ x ∈ W, |χ x| ≤ aMax ∧ ‖fderiv ℝ χ x‖ ≤ dMax) →
            (∀ x ∈ O, χ x = 1) →
            Real.sqrt (∫ q in Vsmall, ‖read1 q‖ ^ 2 ∂μ) ≤
              aMax * Real.sqrt (∫ q in V, ‖physicalRows q‖ ^ 2 ∂μ) +
                4 * dMax * Real.sqrt (∫ q in V, ‖read0 q‖ ^ 2 ∂μ)

set_option backward.isDefEq.respectTransparency false

open OriginalEndAxisPlateauUsesItsActualPhysicalGraphEnergy
  (the_same_original_end_axis_plateau_uses_its_actual_physical_graph_energy)
open OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
  (the_original_end_axis_cover_has_its_actual_flat_arclength_geometry)
open private physicalDerivative physical_read_sq measure_cover_l2 from
  KnotHolonomy.ProofExecution20261113.OriginalEndScalarCoreKeepsItsActualAxisArclengthJets
open private spatial_region_data from
  KnotHolonomy.ProofExecution20261113.OriginalEndAxisCoverHasItsActualFlatArclengthGeometry

open private smallerArc_open actual_axis_open axis_region_subset_plateau axis_coordinate_geometry from
  KnotHolonomy.ProofExecution20261113.OriginalEndConeHasItsActualFiniteRegularAndAxisCover

private theorem smaller_regions (K : Representative) (c : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    let O := axisCoordinateRegion K (R / 2) c
    let W := tubeArclengthSpatialRegion K c R
    let Vsmall := axisRegion K (R / 2) c
    let V := axisPlateauRegion K R c
    IsOpen O ∧ O ⊆ W ∧ MeasurableSet Vsmall ∧ Vsmall ⊆ V := by
  intro O W Vsmall V
  obtain ⟨hO, _, hClosedW⟩ := axis_coordinate_geometry K c hR
  have hHalf : R / 2 ≤ tubeRadius K := by linarith
  have hSmall : IsOpen Vsmall := actual_axis_open K hHalf (smallerArc_open c)
  exact ⟨hO, subset_closure.trans hClosedW, hSmall.measurableSet,
    axis_region_subset_plateau K c hR hRt⟩

private theorem smaller_membership (K : Representative) (n : ℕ) (c : Circle) {R : ℝ}
    (hR : 0 < R) (hRt : R ≤ tubeRadius K) (x : E3)
    (hx : x ∈ tubeArclengthSpatialRegion K c R)
    (hp : tubeMap K (tubeSourceCover n ((tubeArclengthSpatialChart K c).symm x)) ∉ range K) :
    x ∈ axisCoordinateRegion K (R / 2) c ↔
      (⟨tubeMap K (tubeSourceCover n ((tubeArclengthSpatialChart K c).symm x)),hp⟩ : P3 K) ∈
        axisRegion K (R / 2) c := by
  let z := (tubeArclengthSpatialChart K c).symm x
  let q : P3 K := ⟨tubeMap K (tubeSourceCover n z),hp⟩
  let H := arclengthSpatialCoordinates
  have hHalf : R / 2 ≤ tubeRadius K := by linarith
  have hRadius : ‖z.2‖ < R := (spatial_region_data K c hx).2
  have hCovered : ‖(tubeSourceCover n z).2‖ < tubeRadius K := by
    change ‖NormalCone.coverMap n z.2‖ < tubeRadius K
    rw [NormalCone.coverMap_norm]
    exact hRadius.trans_le hRt
  have hTube : q ∈ puncturedTube K := ⟨tubeSourceCover n z, hCovered, rfl⟩
  have hInverse : tubeInverse K q = tubeSourceCover n z :=
    (tubularHomeomorph K).left_inv hCovered
  have hRadial : x ∈ tubeArclengthSpatialRegion K c (R / 2) ↔ ‖z.2‖ < R / 2 := by
    refine ⟨fun h => (spatial_region_data K c h).2, ?_⟩
    intro hSmall
    change (H.symm x).1 ∈ (tubeArclengthChart K c).target ∧
      (H.symm x).2 ∈ Metric.ball (0 : E2) (R / 2)
    change (H.symm x).1 ∈ (tubeArclengthChart K c).target ∧
      (H.symm x).2 ∈ Metric.ball (0 : E2) R at hx
    change ‖(H.symm x).2‖ < R / 2 at hSmall
    exact ⟨hx.1, by simpa only [Metric.mem_ball, dist_zero_right] using hSmall⟩
  change (x ∈ tubeArclengthSpatialRegion K c (R / 2) ∧ z.1 ∈ smallerArc c) ↔
    q ∈ complementTubeBall K (R / 2) ∧ (tubeInverse K q).1 ∈ smallerArc c
  rw [hRadial, mem_complementTubeBall_iff K hHalf q, hInverse]
  change (‖z.2‖ < R / 2 ∧ z.1 ∈ smallerArc c) ↔
    (q ∈ puncturedTube K ∧ ‖NormalCone.coverMap n z.2‖ < R / 2) ∧ z.1 ∈ smallerArc c
  simp only [NormalCone.coverMap_norm, hTube, true_and]

private theorem integral_indicator_norm_sq {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    (f : X → Y) {S : Set X} (hS : MeasurableSet S) (μ : Measure X) :
    (∫ x, ‖S.indicator f x‖ ^ 2 ∂μ) = ∫ x in S, ‖f x‖ ^ 2 ∂μ := by
  calc
    _ = ∫ x, S.indicator (fun y => ‖f y‖ ^ 2) x ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        by_cases hx : x ∈ S <;> simp [hx]
    _ = _ := integral_indicator hS

private theorem cancel_sqrt_degree {degree lhs graph value aMax dMax : ℝ}
    (hDegree : 0 < degree)
    (h : Real.sqrt degree * lhs ≤
      aMax * (Real.sqrt degree * graph) + 4 * dMax * (Real.sqrt degree * value)) :
    lhs ≤ aMax * graph + 4 * dMax * value := by
  apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.2 hDegree)).mp
  calc
    _ ≤ aMax * (Real.sqrt degree * graph) + 4 * dMax * (Real.sqrt degree * value) := h
    _ = _ := by ring

set_option maxHeartbeats 7500000 in
theorem the_same_original_end_axis_plateau_controls_its_actual_restricted_physical_jet :
    ExpectedWholeB2382 := by
  intro K n hnpos hn P E JSpace ASource μ g D e b U₀ Φ₀ R₀ a T read0 read1 hT hLocal h0 h1
    c R hR hInner A W V Φ U O Vsmall
  obtain ⟨α, hSmooth, hNative, hX, hY, hXInt, hYInt, hPoint, hPhysical, hRowNorm, hRowInt, hCut⟩ :=
    the_same_original_end_axis_plateau_uses_its_actual_physical_graph_energy K n hnpos hn a hT
      hLocal h0 h1 c R hR hInner
  obtain ⟨_, hOpenU, hAvoid, _, hGeom, hΦMeas, hOffAxis, hMap⟩ :=
    the_original_end_axis_cover_has_its_actual_flat_arclength_geometry K n hnpos hn c R hR hInner
  have hRt : R ≤ tubeRadius K :=
    hInner.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  obtain ⟨hOpenO, hOW, hSmallMeas, hSmallV⟩ := smaller_regions K c hR hRt
  have hRelation (x : E) (hx : x ∈ U) (hp : Φ x ∉ range K) :
      x ∈ O ↔ (⟨Φ x,hp⟩ : P) ∈ Vsmall :=
    smaller_membership K n c hR hRt x hx.1 hp
  let ν := (volume : Measure E).restrict W
  let Y (x : E) : JSpace := WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => fderiv ℝ α x (b ij.1) (b ij.2))
  have hYNorm (x : E) (hx : x ∈ U) (hp : Φ x ∉ range K) :
      ‖Y x‖ = ‖read1 ⟨Φ x,hp⟩‖ := by
    let q : P := ⟨Φ x,hp⟩
    let J := physicalDerivative K n c x hp
    have hSq := physical_read_sq K n hn a hT q J (hGeom x hx hp).1 (hGeom x hx hp).2
    obtain ⟨_, _, hCov⟩ := hNative x hx
    have hRead : Y x = WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        CovariantSobolev.jetAt ℝ g D T 1 q ![J (b ij.1),J (b ij.2)]) :=
      congrArg (WithLp.toLp 2) (funext fun ij => hCov ij.1 ij.2)
    rw [hRead]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq.2
  have hUae : ∀ᵐ x ∂ν, x ∈ U := by
    change ∀ᵐ x ∂((volume : Measure E).restrict W), x ∈ U
    rw [hOffAxis]
    exact ae_restrict_mem hOpenU.measurableSet
  have hIndNorm : ∀ᵐ x ∂ν, ∃ hp : Φ x ∉ range K,
      ‖O.indicator Y x‖ = ‖Vsmall.indicator read1 ⟨Φ x,hp⟩‖ := by
    filter_upwards [hUae] with x hx
    let hp := hAvoid x hx
    refine ⟨hp, ?_⟩
    have hmem := hRelation x hx hp
    by_cases hO : x ∈ O
    · simp only [indicator_of_mem hO, indicator_of_mem (hmem.mp hO)]
      exact hYNorm x hx hp
    · simp only [indicator_of_notMem hO, indicator_of_notMem (mt hmem.mpr hO), norm_zero]
  obtain ⟨_, hIndInt⟩ := measure_cover_l2 n Φ ν μ V hΦMeas hMap
    (O.indicator Y) (Vsmall.indicator read1)
    (hY.aestronglyMeasurable.indicator hOpenO.measurableSet) (h1.indicator hSmallMeas) hIndNorm
  have hSmallEq : (∫ x in O, ‖Y x‖ ^ 2 ∂volume) =
      (n : ℝ) * (∫ q in Vsmall, ‖read1 q‖ ^ 2 ∂μ) := by
    change (∫ x : E, ‖O.indicator Y x‖ ^ 2 ∂ν) =
      (n : ℝ) * (∫ q : P, ‖Vsmall.indicator read1 q‖ ^ 2 ∂(μ.restrict V)) at hIndInt
    have hLeft : ν.restrict O = (volume : Measure E).restrict O :=
      Measure.restrict_restrict_of_subset hOW
    rw [integral_indicator_norm_sq Y hOpenO.measurableSet ν,
      integral_indicator_norm_sq read1 hSmallMeas (μ.restrict V),
      hLeft, Measure.restrict_restrict_of_subset hSmallV] at hIndInt
    exact hIndInt
  refine ⟨α, hSmooth, hNative, hX, hY, hXInt, hYInt, hPoint, hPhysical, hRowNorm, hRowInt,
    hRelation, hSmallEq, ?_⟩
  intro χ C aMax dMax hχ hC hCW hZero hA hB hSize hOne
  have hScaled := hCut χ C aMax dMax hχ hC hCW hZero hA hB hSize O hOpenO hOW hOne
  rw [hSmallEq] at hScaled
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  simp only [Real.sqrt_mul hnReal.le] at hScaled
  exact cancel_sqrt_degree hnReal hScaled

def ExpectedWithActualCutoffB2382 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let JSpace := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let ASource := ℝ × E2
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let e := patchedConeFrame K (n : ℝ) 1
    let U₀ := fun r : ℝ => Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) r
    let Φ₀ := fun (s : Circle) (x : ASource) =>
      tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
    let R₀ := fun (c : CompatibleCover.deckSubgroup n) (x : ASource) =>
      (x.1, CompatibleCover.normalRotation c.val x.2)
    ∀ a : (q : P) → TangentSpace (𝓡 3) q →L[ℝ] ℝ,
      let T := fun q : P => ContinuousMultilinearMap.ofSubsingleton ℝ
        (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
      let read0 := fun q : P => (WithLp.toLp 2 (fun i => a q (e q i)) : E)
      let read1 := fun q : P => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        CovariantSobolev.jetAt ℝ g D T 1 q ![e q ij.1,e q ij.2]) : JSpace)
      CovariantSobolev.SmoothTensor ℝ T →
      (∀ s : Circle, ∃ r : ℝ, 0 < r ∧ r ≤ tubeRadius K ∧
        ∃ β : ASource → ASource →L[ℝ] ℝ, ContDiffOn ℝ ∞ β (U₀ r) ∧
        (∀ c x, x ∈ U₀ r → ∀ v : ASource, β (R₀ c x) (R₀ c v) = β x v) ∧
        ∀ x ∈ U₀ r, x.2 ≠ 0 → ∃ hx : Φ₀ s x ∉ range K, ∀ v : ASource,
          let q : P := ⟨Φ₀ s x,hx⟩
          β x v = a q ((mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse
            (mfderiv 𝓘(ℝ,ASource) (𝓡 3) (Φ₀ s) x
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))) →
      MemLp read0 2 μ → MemLp read1 2 μ →
      ∀ (c : Circle) (R : ℝ), 0 < R → R ≤ innerRadius K →
        let W := tubeArclengthSpatialRegion K c R
        let V := axisPlateauRegion K R c
        let O := axisCoordinateRegion K (R / 2) c
        let Vsmall := axisRegion K (R / 2) c
        let Z := WithLp 2 (E × ℝ)
        let rows := fun v : JSpace =>
          (WithLp.toLp 2
            ((WithLp.toLp 2 (![v (1,2)-v (2,1),v (2,0)-v (0,2),v (0,1)-v (1,0)] :
              Fin 3 → ℝ) : E), -(∑ i : Fin 3, v (i,i))) : Z)
        let physicalRows := fun q => rows (read1 q)
        ∃ (χ : E → ℝ) (dMax : ℝ),
          let C := tsupport χ
          ContDiff ℝ ∞ χ ∧ IsCompact C ∧ MeasurableSet C ∧ C ⊆ W ∧
          (∀ x ∉ C, χ x = 0) ∧ (∀ x ∈ O, χ x = 1) ∧
          (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
          Measurable χ ∧ Measurable (fderiv ℝ χ) ∧ HasCompactSupport (fderiv ℝ χ) ∧
          0 ≤ dMax ∧ (∀ x, |χ x| ≤ 1 ∧ ‖fderiv ℝ χ x‖ ≤ dMax) ∧
          Real.sqrt (∫ q in Vsmall, ‖read1 q‖ ^ 2 ∂μ) ≤
            Real.sqrt (∫ q in V, ‖physicalRows q‖ ^ 2 ∂μ) +
              4 * dMax * Real.sqrt (∫ q in V, ‖read0 q‖ ^ 2 ∂μ)

open OriginalEndPlateauSetsHaveTheirActualGraphCutoffs
  (the_same_original_axis_plateau_has_its_actual_graph_cutoff)

/-- The published cutoff on the same buffered coordinate patch yields its physical bound. -/
theorem the_same_original_axis_patch_has_its_actual_cutoff_and_restricted_physical_jet_bound :
    ExpectedWithActualCutoffB2382 := by
  intro K n hnpos hn P E JSpace ASource μ g D e U₀ Φ₀ R₀ a T read0 read1 hT hLocal h0 h1
    c R hR hInner W V O Vsmall Z rows physicalRows
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hEstimate⟩ :=
    the_same_original_end_axis_plateau_controls_its_actual_restricted_physical_jet K n hnpos hn
      a hT hLocal h0 h1 c R hR hInner
  obtain ⟨_, hClosure, hClosedW⟩ := axis_coordinate_geometry K c hR
  obtain ⟨χ, dMax, hSmooth, hCompact, hMeasC, hCW, hZero, hOne, hRange, hχ, hD, hDCompact, hd, hBounds⟩ :=
    (the_same_original_axis_plateau_has_its_actual_graph_cutoff K c R).2.2 O hClosure hClosedW
  refine ⟨χ, dMax, hSmooth, hCompact, hMeasC, hCW, hZero, hOne, hRange, hχ, hD, hDCompact, hd, hBounds, ?_⟩
  simpa only [one_mul] using
    hEstimate χ (tsupport χ) 1 dMax hSmooth hCompact hCW hZero zero_le_one hd
      (fun x _ => hBounds x) hOne

end KnotHolonomy.ProofExecution20261113.OriginalEndAxisPlateauControlsItsActualRestrictedPhysicalJet
