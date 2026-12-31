import KnotHolonomy.ProofExecution20261113.OriginalASDSmallGaugeHasItsActualNativeAdjointLogarithm
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualFiniteFrobeniusDeck
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndHasItsNormalizedLocalGaugeJetCore
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientDeletedAxisH1L4
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFullAxisSobolev

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 24000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualNormalizedCoverCores
universe u

private def expectedType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  let Z := Model 4;
  let A := EuclideanSpace ℝ (Fin ASDWeightedGauge.endCoefficientDimension);
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let W := fun k : ℕ => Fin k → Fin 4;
  let w₀ : W 0 := fun i => Fin.elim0 i;
  let δ := fun (v : Z → A) (i : Fin 4) (x : Z) => fderiv ℝ v x (dir i);
  let δword := fun (word : List (Fin 4)) (v : Z → A) =>
    word.foldr (fun i v => fun x => δ v i x) v;
  let Test := fun (O : Set Z) (v : Z → A) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  let op := ASDAdjoint.FrobeniusEnd.toEnd V;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0;
  let SU := fun a : X =>
    (∀ v w : V, inner ℂ (op a v) (op a w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (op a v) (op a w) = twoDet v w;
  S.GeometryConditions →
  ∀ (s : Completion.Surface disk),
    let ACh := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν ACh.chart;
    let U₀ := ASDAdjoint.OffAxisSource (G := G) ν ACh.chart;
    letI : ∀ z : Z, Decidable (z ∈ U₀) := fun _ => Classical.propDecidable _;
    let c := ACh.chart.chart.symm (Completion.surfaceMap disk s);
    let Axis := {z : Z | ASDGeometry.normalProjection z = 0};
    let ρ := fun z : Z => OriginalASDDataToCoulombQuotient.originalConeVolumeDensity
      ν (S.metricData.surfaceMetrics s) (c+z);
    let fiberRead := fun (z : U₀) (t : Y (ASDAdjoint.coverPoint ν ACh.chart z)) =>
      let q := ASDAdjoint.coverPoint ν ACh.chart z;
      let F := ACh.unitaryFrame z;
      ofOp (F.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) t).comp
          F.symm.toContinuousLinearEquiv.toContinuousLinearMap));
    (∃ r : ℝ, 0 < r ∧ r < Real.pi ∧ Metric.closedBall c r ⊆ U) ∧
    ∃ (enc : X ≃ₗᵢ[ℝ] A)
      (Gamma : Subgroup ((Z ≃ₗᵢ[ℝ] Z) × (A ≃ₗᵢ[ℝ] A))) (_ : Fintype Gamma),
      let decode := enc.symm.toContinuousLinearEquiv;
      let act := fun (h : Gamma) (f : Z → A) (x : Z) => h.val.2 (f (h.val.1.symm x));
      let IsActual := fun (h : Gamma) (k : ℤ) =>
        (∀ z : Z, h.val.1 z = ASDAdjoint.deckCoordinates ν k z) ∧
        ∀ (T : X) (v : V), op (enc.symm (h.val.2 (enc T))) v =
          ASDAdjoint.deckUnitaryAction ν ACh.ell k
            (op T (ASDAdjoint.deckUnitaryAction ν ACh.ell (-k) v));
      (∀ h : Gamma, ∃ k : ℤ, IsActual h k) ∧
      (∀ k : ℤ, ∃ h : Gamma, IsActual h k) ∧
      ∀ (radius radius₀ : ℝ), 0 < radius → radius < Real.pi →
        Metric.closedBall c radius ⊆ U → 0 < radius₀ → radius₀ < radius →
      let B := Metric.ball (0 : Z) radius;
      let Q := Metric.closedBall (0 : Z) radius₀;
      let phys := ((volume : Measure Z).restrict B).withDensity (fun x => ENNReal.ofReal (ρ x));
      let δphys := fun (v : Z → A) (i : Fin 4) (x : Z) =>
        δ v i x + (fderiv ℝ ρ x (dir i) / ρ x) • v x;
      ∀ (gc : SmoothMetric (n := 4) Z)
        (D : Z → Z →L[ℝ] X →L[ℝ] X),
        (∀ (z : U₀) (u v : Z), gc.tensor z.val
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
          S.metricData.metric.tensor (ASDAdjoint.coverPoint ν ACh.chart z)
            (ASDAdjoint.coverTangent ν ACh.chart z u) (ASDAdjoint.coverTangent ν ACh.chart z v)) →
        (∀ v : Z, ContDiffOn ℝ ∞
          (fun z => (D z v : ASDWeightedGauge.EndModel →L[ℝ] ASDWeightedGauge.EndModel)) U) →
        (∀ t : ASDWeightedGauge.EndSection E, ASDWeightedGauge.SmoothEndSection E H t →
          let a : Z → X := fun z => if hz : z ∈ U₀ then
            fiberRead ⟨z,hz⟩ (t (ASDAdjoint.coverPoint ν ACh.chart ⟨z,hz⟩)) else 0;
          ContDiffOn ℝ ∞ a U₀ ∧
          ∀ (z : U₀) (v : Z), fderiv ℝ a z.val v + D z.val v (a z.val) =
            fiberRead z (S.nativeEnd.val t (ASDAdjoint.coverPoint ν ACh.chart z)
              (ASDAdjoint.coverTangent ν ACh.chart z v))) →
      let D' := fun (i : Fin 4) (z : Z) =>
        enc.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((D (c+z) (dir i)).comp enc.symm.toContinuousLinearEquiv.toContinuousLinearMap);
      let Γ' := fun (z : Z) (i j l : Fin 4) =>
        (OriginalASDDataToCoulombQuotient.originalCoverChristoffelLinear gc
          (c+z) (dir i) (dir j)).ofLp l;
      let correction := fun (k : ℕ) (i : Fin 4) (w : W k) (u : W k → A) (x : Z) =>
        D' i x (u w) - ∑ l : Fin k, ∑ j : Fin 4, Γ' x i (w l) j • u (Function.update w l j);
      ∀ (vGauge : ASDWeightedGauge.ContinuousGauge E) (m : ℕ)
        (T : ∀ k : ℕ, CovariantSobolev.Tensor (n := 4) (V := Y) k)
        (J : ∀ k : ℕ, W k → Lp A 2 phys), 4 ≤ m →
        T 0 = ASDWeightedGauge.gaugeTensor E vGauge →
      let read := fun (k : ℕ) (w : W k) (z : Z) =>
        if hz : z ∈ U₀ then
          let q := ASDAdjoint.coverPoint ν ACh.chart ⟨z,hz⟩;
          fiberRead ⟨z,hz⟩ (T k q (fun l => ASDAdjoint.coverTangent ν ACh.chart
            ⟨z,hz⟩ (dir (w l))))
        else 0;
      (∀ k w, (fun z : Z => J k w z) =ᵐ[phys] (fun z => enc (read k w (c+z)))) →
      (∀ (k : ℕ), k < m → ∀ (i : Fin 4) (w : W k) (v : Z → A), Test (B \ Axis) v →
        (∫ x : Z, inner ℝ (J (k+1) (Fin.cons i w) x) (v x) ∂phys) =
          -(∫ x : Z, inner ℝ (J k w x) (δphys v i x) ∂phys) +
          (∫ x : Z, inner ℝ (correction k i w (fun a => J k a x) x) (v x) ∂phys)) →
      ∃ (Dcov : ∀ k : ℕ, (Z → A) → W k → Z → A),
            (∀ v, Dcov 0 v w₀ = v) ∧
            (∀ (k : ℕ) (v : Z → A) (i : Fin 4) (w : W k) (x : Z),
              Dcov (k+1) v (Fin.cons i w) x = δ (Dcov k v w) i x +
                correction k i w (fun a => Dcov k v a x) x) ∧
            ∃ (P : X →L[ℝ] X) (R : X → X) (χ : ℝ → ℝ),
              ContDiff ℝ ∞ R ∧
              (∀ a, R a = (Real.sqrt (‖P a‖ ^ 2 + χ (‖P a‖ ^ 2)))⁻¹ • P a) ∧
              ∃ (Kc : Set Z) (raw normalized : ℕ → Z → A) (u : Z → A) (n₀ : ℕ),
                IsCompact Kc ∧ Kc ⊆ B ∧
                (∀ n, ContDiff ℝ ∞ (raw n) ∧ HasCompactSupport (raw n) ∧ tsupport (raw n) ⊆ Kc ∧
                  ∀ h : Gamma, act h (raw n) = raw n) ∧
                (∀ n, normalized n = fun x => decode.symm (R (decode (raw n x)))) ∧
                (∀ n, ContDiff ℝ ∞ (normalized n) ∧ HasCompactSupport (normalized n) ∧
                  tsupport (normalized n) ⊆ Kc ∧ ∀ h : Gamma, act h (normalized n) = normalized n) ∧
                Continuous u ∧ TendstoUniformly raw u atTop ∧
                (∀ h : Gamma, act h u = u) ∧
                ((fun x : Z => u x) =ᵐ[phys.restrict Q] fun x => J 0 w₀ x) ∧
                ((fun x : Z => u x) =ᵐ[phys.restrict Q] fun x => enc (read 0 w₀ (c+x))) ∧
                (∀ x ∈ Q, SU (decode (u x))) ∧
                (∀ n ≥ n₀, ∀ x ∈ Q, SU (decode (normalized n x))) ∧
                TendstoUniformlyOn normalized u atTop Q ∧
                ∃ (ordinary : List (Fin 4) → Lp A 2 phys)
                  (rawOrd : List (Fin 4) → ℕ → Lp A 2 phys)
                  (actual : ∀ k : ℕ, W k → Lp A 2 phys)
                  (normNative : ∀ k : ℕ, W k → ℕ → Lp A 2 phys),
                  (∀ word, word.length ≤ m →
                    (∀ n, (fun x : Z => rawOrd word n x) =ᵐ[phys] δword word (raw n)) ∧
                    Tendsto (rawOrd word) atTop (nhds (ordinary word))) ∧
                  ∀ k, k ≤ m → ∀ w : W k,
                    ((fun x : Z => actual k w x) =ᵐ[phys.restrict Q] fun x => J k w x) ∧
                    ((fun x : Z => actual k w x) =ᵐ[phys.restrict Q] fun x => enc (read k w (c+x))) ∧
                    (∀ n, (fun x : Z => normNative k w n x) =ᵐ[phys] Dcov k (normalized n) w) ∧
                    Tendsto (normNative k w) atTop (nhds (actual k w))


open OriginalASDDataToCoulombQuotient
open private coverGram baseGram coverGram_det quarter_turn_value base_deck
  from KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity
open private actual_su_in_unitary_frame
  from KnotHolonomy.ProofExecution20261113.OriginalASDSmallGaugeHasItsActualNativeAdjointLogarithm
open private deck_action_has_unitary_frame
  from KnotHolonomy.ProofExecution20261113.OriginalASDEndRetractionGivesItsActualSmoothGauge
open private op_ofOp determinantPair
  from KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction

set_option Elab.async false
set_option maxHeartbeats 1200000

private abbrev Coord := Model 4

private def literalCoverGram (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Coord) : Matrix (Fin 4) (Fin 4) ℝ :=
  let B := ASDGeometry.baseCoordinates
  let N := ASDGeometry.normalProjection
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
  let J : Model 2 → Model 2 := fun x =>
    WithLp.toLp 2 (fun (i : Fin 2) => if i = 0 then -x 1 else x 0)
  let shear := fun u : Coord => N u + (a (B z) (B u) / (ν : ℝ)) • J (N z)
  fun i j =>
    b.tensor (B z) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (B z)).symm (B (d i)))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (B z)).symm (B (d j))) +
      inner ℝ (shear (d i)) (shear (d j))

private theorem density_eq_scaled_gram (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) :
    originalConeVolumeDensity ν b = fun z => (ν : ℝ)⁻¹ * Real.sqrt (literalCoverGram ν b a z).det := by
  funext z
  have hShear (u : Coord) :
      ASDGeometry.normalProjection u +
        (a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates u) / (ν : ℝ)) •
          (WithLp.toLp 2 (fun (i : Fin 2) =>
            if i = 0 then -(ASDGeometry.normalProjection z) 1 else (ASDGeometry.normalProjection z) 0) :
            Model 2) = originalCoverNormalShear ν a z u := by
    rw [← quarter_turn_value, originalCoverNormalShear, div_eq_mul_inv,
      mul_comm (a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates u))]
  have hG : literalCoverGram ν b a z = coverGram ν b a z := by
    ext i j
    unfold literalCoverGram coverGram originalFullAxisConePairing
    simp only [hShear]
  have hB : baseGram b (ASDGeometry.baseCoordinates z) =
      originalSurfaceMetricGram b (ASDGeometry.baseCoordinates z) := by
    ext i j
    simp only [baseGram, originalSurfaceMetricGram, EuclideanSpace.basisFun_apply]
  simp only [originalConeVolumeDensity, hG, coverGram_det, hB]

private theorem centered_closed_ball (c : Coord) (r : ℝ) (z : Coord) :
    c + z ∈ Metric.closedBall c r ↔ z ∈ Metric.closedBall (0 : Coord) r := by
  simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero]
  rw [show c + z - c = z by abel]

private theorem original_open_radius {U : Set Coord} (hU : IsOpen U) {c : Coord} (hc : c ∈ U) :
    ∃ r : ℝ, 0 < r ∧ r < Real.pi ∧ Metric.closedBall c r ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hc)
  let r := min (ε / 2) (Real.pi / 2)
  exact ⟨r, lt_min (half_pos hε) (half_pos Real.pi_pos),
    (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos),
    (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hε))).trans hεU⟩

private theorem closed_ball_in_box {r : ℝ} (hr : r < Real.pi) :
    Metric.closedBall (0 : Coord) r ⊆ {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi} := by
  intro x hx i
  have hxnorm : ‖x‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hxi : ‖x.ofLp i‖ ≤ ‖x‖ := PiLp.norm_apply_le (p := 2) x i
  exact abs_lt.mp (by simpa only [Real.norm_eq_abs] using hxi.trans_lt (hxnorm.trans_lt hr))

private theorem actual_split_axis :
    {x : Coord | (WithLp.ofLp (originalActualComplexNormalSplit x)).2 = 0} =
      {x : Coord | ASDGeometry.normalProjection x = 0} := by
  ext x
  change (WithLp.ofLp (originalActualComplexNormalSplit x)).2 = 0 ↔
    ASDGeometry.normalProjection x = 0
  rw [original_actual_complex_normal_split_normal_value]
  constructor
  · intro hx
    apply Complex.orthonormalBasisOneI.repr.symm.injective
    exact hx.trans (map_zero _).symm
  · intro hx
    rw [hx, map_zero]

private theorem weight_pull {M N : Measure Coord} {e : Coord → Coord}
    (he : MeasurePreserving e M N) {w : Coord → ℝ≥0∞} (hw : Measurable w) :
    MeasurePreserving e (M.withDensity (w ∘ e)) (N.withDensity w) := by
  refine ⟨he.measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply he.measurable hS, withDensity_apply _ (hS.preimage he.measurable),
    withDensity_apply _ hS]
  calc
    _ = ∫⁻ x, w x ∂(Measure.map e (M.restrict (e ⁻¹' S))) :=
      (lintegral_map hw he.measurable).symm
    _ = _ := by rw [(he.restrict_preimage hS).map_eq]

private theorem isometry_preserves_weighted_ball (e : Coord ≃ₗᵢ[ℝ] Coord)
    (r : ℝ) {ρ : Coord → ℝ} (hρ : Measurable ρ) (hInv : ∀ x, ρ (e x) = ρ x) :
    let μ := ((volume : Measure Coord).restrict (Metric.ball 0 r)).withDensity
      (fun x => ENNReal.ofReal (ρ x));
    MeasurePreserving e μ μ := by
  intro μ
  let B := Metric.ball (0 : Coord) r
  let w : Coord → ℝ≥0∞ := fun x => ENNReal.ofReal (ρ x)
  have hB : (e : Coord → Coord) ⁻¹' B = B := by
    ext x
    simp only [Set.mem_preimage, B, Metric.mem_ball, dist_zero_right, e.norm_map]
  have hVol : MeasurePreserving (e : Coord → Coord) volume volume :=
    LinearIsometryEquiv.measurePreserving e
  have hBase := hVol.restrict_preimage (Metric.isOpen_ball (x := (0 : Coord)) (ε := r)).measurableSet
  change MeasurePreserving (e : Coord → Coord) (volume.restrict (e ⁻¹' B)) (volume.restrict B)
    at hBase
  rw [hB] at hBase
  have hWeight : w ∘ (e : Coord → Coord) = w :=
    funext fun x => congrArg ENNReal.ofReal (hInv x)
  have hW := weight_pull (w := w) hBase hρ.ennreal_ofReal
  rw [hWeight] at hW
  exact hW

private theorem actual_deck_preserves_det (ν ell : ℕ) (k : ℤ) (v w : SU2Model) :
    determinantPair (ASDAdjoint.deckUnitaryAction ν ell k v)
      (ASDAdjoint.deckUnitaryAction ν ell k w) = determinantPair v w := by
  let U := KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.deckGauge
    ell (ASDAdjoint.deckCircle ν k)
  let M : Matrix (Fin 2) (Fin 2) ℂ := U
  have hDet : M.det = 1 := U.property.2
  rw [Matrix.det_fin_two] at hDet
  have hVal (x : SU2Model) (i : Fin 2) :
      ASDAdjoint.deckUnitaryAction ν ell k x i = M i 0 * x 0 + M i 1 * x 1 := by
    simp only [ASDAdjoint.deckUnitaryAction, WithLp.ofLp_toLp, Fin.sum_univ_two, M, U]
  calc
    _ = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * determinantPair v w := by
      simp only [determinantPair, hVal]
      ring
    _ = _ := by rw [hDet, one_mul]


set_option linter.style.haveILetI false in
set_option maxHeartbeats 2100000 in
theorem the_same_original_weak_end_jets_have_their_normalized_cores_on_the_actual_centered_cover :
    expectedType.{u} := by
  classical
  intro K disk ν omega S G M E H V X Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  intro Z A dir W w₀ δ δword Test op ofOp twoDet SU hGeo s ACh U U₀
  letI : ∀ z : Z, Decidable (z ∈ U₀) := fun _ => Classical.propDecidable _
  intro c Axis ρ fiberRead
  obtain ⟨enc, Gamma, fintypeGamma, hDeck, hEveryDeck, hc, hcAxis, _, hFix, _, _, hSlot⟩ :=
    OriginalASDEndCoverHasItsActualFiniteFrobeniusDeck.the_same_original_cover_deck_acts_on_all_actual_frobenius_tensor_slots
      S s
  change ASDGeometry.normalProjection c = 0 at hcAxis
  letI : Fintype Gamma := fintypeGamma
  have hUOpen : IsOpen U := ACh.uniformizing_open
  have hRadius := original_open_radius hUOpen hc
  refine ⟨hRadius,enc,Gamma,fintypeGamma,hDeck,hEveryDeck,?_⟩
  let decode : A ≃L[ℝ] X := enc.symm.toContinuousLinearEquiv
  let act (h : Gamma) (f : Z → A) (x : Z) := h.val.2 (f (h.val.1.symm x))
  let conj (e : V ≃ₗᵢ[ℂ] V) (a : X) :=
    ofOp (e.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((op a).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap))
  choose index hDeckSpace hDeckEnd using hDeck
  have hUnitary (h : Gamma) :=
    deck_action_has_unitary_frame ν ACh.ell (index h)
  choose deck hDeckUnitary hDeckUnitaryInv using hUnitary
  have hDeckSU (h : Gamma) : SU (ofOp (deck h).toContinuousLinearEquiv.toContinuousLinearMap) := by
    have hOp : op (ofOp (deck h).toContinuousLinearEquiv.toContinuousLinearMap) =
        (deck h).toContinuousLinearEquiv.toContinuousLinearMap := op_ofOp _
    refine ⟨?_,?_⟩
    · intro v w
      change inner ℂ (op (ofOp _) v) (op (ofOp _) w) = inner ℂ v w
      rw [hOp]
      exact (deck h).inner_map_map v w
    · intro v w
      change determinantPair (op (ofOp _) v) (op (ofOp _) w) = determinantPair v w
      rw [hOp]
      exact (congrArg₂ determinantPair (hDeckUnitary h v) (hDeckUnitary h w)).trans
        (actual_deck_preserves_det ν ACh.ell (index h) v w)
  have hDecode (h : Gamma) (a : A) : decode (h.val.2 a) = conj (deck h) (decode a) := by
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv V).injective
    apply ContinuousLinearMap.ext
    intro v
    let forward := (deck h).toContinuousLinearEquiv.toContinuousLinearMap
    let backward := (deck h).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let transport := forward.comp ((op (enc.symm a)).comp backward)
    change op (enc.symm (h.val.2 a)) v = op (ofOp transport) v
    rw [show op (ofOp transport) = transport from op_ofOp transport]
    change op (enc.symm (h.val.2 a)) v = (deck h) (op (enc.symm a) ((deck h).symm v))
    rw [hDeckUnitary h, hDeckUnitaryInv h]
    simpa only [enc.apply_symm_apply] using hDeckEnd h (enc.symm a) v

  let b := S.metricData.surfaceMetrics s
  let α := S.metricData.normalConnections s
  let ρ₀ := originalConeVolumeDensity ν b
  let shift (x : Z) := c+x
  have hShift : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
  obtain ⟨hOff,_,_,_,_,hGram,_,_,_,_⟩ :=
    OriginalASDNormalCoverHasItsActualSmoothMetricDensity.the_same_original_normal_cover_metric_extends_with_its_positive_physical_density
      S hGeo s
  change U₀ = U \ Axis at hOff
  change ContDiff ℝ ∞ (fun z => Real.sqrt (literalCoverGram ν b α z).det) at hGram
  have hρ₀ : ContDiff ℝ ∞ ρ₀ := by
    change ContDiff ℝ ∞ (originalConeVolumeDensity ν b)
    rw [density_eq_scaled_gram ν b α]
    exact contDiff_const.mul hGram
  have hρ : ContDiff ℝ ∞ ρ := by
    simpa only [ρ, ρ₀, shift, Function.comp_def] using hρ₀.comp hShift
  have hρpos (x : Z) : 0 < ρ x := original_cone_volume_density_pos hGeo.metric.1 b (shift x)
  have hShiftDeck (h : Gamma) (x : Z) : shift (h.val.1 x) = h.val.1 (shift x) := by
    change c + h.val.1 x = h.val.1 (c + x)
    rw [map_add, (hFix h).1]
  have hρinv (h : Gamma) (x : Z) : ρ (h.val.1 x) = ρ x := by
    change ρ₀ (shift (h.val.1 x)) = ρ₀ (shift x)
    rw [hShiftDeck, hDeckSpace]
    simp only [ρ₀, originalConeVolumeDensity, base_deck]

  intro radius radius₀ hr hrpi hClosed hr₀ hradlt B Q phys δphys
  let U' : Set Z := shift ⁻¹' U
  have hU' : IsOpen U' := hUOpen.preimage hShift.continuous
  have hClosed' : Metric.closedBall (0 : Z) radius ⊆ U' :=
    fun z hz => hClosed ((centered_closed_ball c radius z).2 hz)
  have hBox := closed_ball_in_box hrpi
  have hQ : IsCompact Q := isCompact_closedBall (0 : Z) radius₀
  have hQB : Q ⊆ B := Metric.closedBall_subset_ball hradlt
  have hQMap (h : Gamma) : MapsTo (h.val.1 : Z → Z) Q Q := by
    intro x hx
    simpa only [Q, Metric.mem_closedBall, dist_zero_right, (h.val.1).norm_map] using hx
  have hPhys : ∀ h : Gamma, MeasurePreserving (h.val.1 : Z → Z) phys phys :=
    fun h => isometry_preserves_weighted_ball h.val.1 radius hρ.continuous.measurable (hρinv h)
  have hBallAE : ∀ᵐ x ∂phys, x ∈ B :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem Metric.isOpen_ball.measurableSet (μ := (volume : Measure Z)))
  have hVolAC : phys ≪ (volume : Measure Z) :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have hOffAE : ∀ᵐ x ∂phys, shift x ∈ U₀ := by
    filter_upwards [hBallAE, hVolAC.ae_le original_normal_axis_ae_nonzero] with x hx hxoff
    have hxU : shift x ∈ U := hClosed' (Metric.ball_subset_closedBall hx)
    rw [hOff]
    refine ⟨hxU,?_⟩
    intro he
    apply hxoff
    change ASDGeometry.normalProjection (c+x) = 0 at he
    rwa [map_add, hcAxis, zero_add] at he

  intro gc D hGeom hD hEnd D' Γ' correction vGauge m T J hm hTZero read hJ hWeak
  let Γ := originalCoverChristoffelLinear gc
  let Fwd := enc.toContinuousLinearEquiv.toContinuousLinearMap
  let Bwd := enc.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hD'Smooth (i : Fin 4) : ContDiffOn ℝ ∞ (D' i) U' := by
    have hD0 : ContDiffOn ℝ ∞ (fun z : Z => D (shift z) (dir i)) U' :=
      (hD (dir i)).comp hShift.contDiffOn (fun _ hz => hz)
    have hBwd : ContDiffOn ℝ ∞ (fun _ : Z => Bwd) U' := contDiffOn_const
    have hRight : ContDiffOn ℝ ∞ (fun z : Z => (D (shift z) (dir i)).comp Bwd) U' :=
      hD0.clm_comp hBwd
    have hFwd : ContDiffOn ℝ ∞ (fun _ : Z => Fwd) U' := contDiffOn_const
    exact hFwd.clm_comp hRight
  have hΓ0 (i j l : Fin 4) :
      ContDiff ℝ ∞ (fun z : Z => (Γ z (dir i) (dir j)).ofLp l) := by
    let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) l
    have h := proj.contDiff.comp (original_cover_christoffel_smooth gc (dir i) (dir j))
    simpa only [Γ, proj, Function.comp_def, PiLp.proj_apply,
      original_cover_christoffel_linear_value] using h
  have hΓ'Smooth : ContDiffOn ℝ ∞ Γ' U' := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    apply contDiffOn_pi.mpr
    intro l
    exact ((hΓ0 i j l).comp hShift).contDiffOn


  have hRead0 (z : U₀) :
      read 0 w₀ z.val = fiberRead z
        (T 0 (ASDAdjoint.coverPoint ν ACh.chart z) (fun j =>
          ASDAdjoint.coverTangent ν ACh.chart z (dir (w₀ j)))) :=
    dite_eq_left z.property
  clear_value read
  have hJInvariant (h : Gamma) :
      act h (fun x : Z => J 0 w₀ x) =ᵐ[phys] fun x => J 0 w₀ x := by
    have hInverse : MeasurePreserving (fun x : Z => h.val.1.symm x) phys phys :=
      hPhys h⁻¹
    have hInvRead := hInverse.quasiMeasurePreserving.ae (hJ 0 w₀)
    have hInvOff := hInverse.quasiMeasurePreserving.ae hOffAE
    filter_upwards [hJ 0 w₀, hInvRead, hOffAE, hInvOff] with x hx hix hxOff hiOff
    let z : U₀ := ⟨shift (h.val.1.symm x),hiOff⟩
    let y : U₀ := ⟨shift x,hxOff⟩
    have hPosition : y.val = h.val.1 z.val := by
      change shift x = h.val.1 (shift (h.val.1.symm x))
      rw [← hShiftDeck h, (h.val.1).apply_symm_apply]
    let v : Fin 0 → Z := fun j => dir (w₀ j)
    have hEmpty : (fun j => h.val.1 (v j)) = v := Subsingleton.elim _ _
    have hReal := hSlot 0 (T 0) h z y hPosition v
    rw [hEmpty] at hReal
    have hEq : enc (read 0 w₀ y.val) = h.val.2 (enc (read 0 w₀ z.val)) := by
      rw [hRead0 y,hRead0 z]
      exact hReal
    change h.val.2 (J 0 w₀ (h.val.1.symm x)) = J 0 w₀ x
    rw [hix,hx]
    exact hEq.symm
  have hSUOff (z : U₀) : SU (read 0 w₀ z.val) := by
    let q := ASDAdjoint.coverPoint ν ACh.chart z
    let F := ACh.unitaryFrame z
    have hValue (v : V) : op (read 0 w₀ z.val) v = F (vGauge.map q (F.symm v)) := by
      rw [hRead0 z, hTZero]
      rfl
    have hGauge := actual_su_in_unitary_frame F (E.bundle.determinant q.val)
      (E.bundle.determinant_nonzero q.val) (vGauge.map q)
      (vGauge.hermitian q) (vGauge.determinant q)
    refine ⟨?_,?_⟩
    · intro v w
      change inner ℂ (op (read 0 w₀ z.val) v) (op (read 0 w₀ z.val) w) = inner ℂ v w
      rw [hValue v,hValue w]
      exact hGauge.1 v w
    · intro v w
      change determinantPair (op (read 0 w₀ z.val) v) (op (read 0 w₀ z.val) w) =
        determinantPair v w
      rw [hValue v,hValue w]
      exact hGauge.2 v w
  have hReadQ (k : ℕ) (w : W k) :
      (fun x : Z => J k w x) =ᵐ[phys.restrict Q] fun x => enc (read k w (c+x)) :=
    ae_restrict_of_ae (s := Q) (hJ k w)
  have hSUQ : ∀ᵐ x ∂phys.restrict Q, SU (decode (J 0 w₀ x)) := by
    filter_upwards [hReadQ 0 w₀, ae_restrict_of_ae (s := Q) hOffAE] with x hx hz
    rw [hx]
    change SU (enc.symm (enc (read 0 w₀ (c+x))))
    rw [enc.symm_apply_apply]
    exact hSUOff ⟨shift x,hz⟩
  let splitAxis : Set Z := {x : Z | (WithLp.ofLp (originalActualComplexNormalSplit x)).2 = 0}
  have hAxis : splitAxis = Axis := actual_split_axis
  have hWeakSplit (k : ℕ) (hk : k < m) (i : Fin 4) (w : W k) (v : Z → A)
      (hv : Test (B \ splitAxis) v) :
      (∫ x : Z, inner ℝ (J (k+1) (Fin.cons i w) x) (v x) ∂phys) =
        -(∫ x : Z, inner ℝ (J k w x) (δphys v i x) ∂phys) +
        (∫ x : Z, inner ℝ (correction k i w (fun a => J k a x) x) (v x) ∂phys) := by
    rw [hAxis] at hv
    exact hWeak k hk i w v hv
  have hCore :=
    OriginalASDNativeEndHasItsNormalizedLocalGaugeJetCore.the_original_end_weak_jets_have_one_strong_normalized_local_gauge_core
      Gamma radius hr hBox originalActualComplexNormalSplit Q hQ hQB hQMap ρ
      hρ.continuous.measurable hρ.contDiffOn hρ.continuous.continuousOn (fun x _ => hρpos x)
      (fun h x _ => hρinv h x) U' hU' hClosed' D' Γ' hD'Smooth hΓ'Smooth
      m J hJInvariant hWeakSplit hm ⟨radius₀,hr₀,hradlt,rfl⟩ decode deck hDeckSU hDecode hSUQ
  obtain ⟨Dcov,hD0,hDstep,P,R,χ,hRSmooth,hRFormula,Kc,raw,normalized,u,n₀,
    hKc,hKcB,hRaw,hNormEq,hNorm,hUcont,hUnif,hUEq,hUae,hUSU,hNSU,hUnifOn,
    ordinary,rawOrd,actual,normNative,hOrd,hNative⟩ := hCore
  refine ⟨Dcov,hD0,hDstep,P,R,χ,hRSmooth,hRFormula,Kc,raw,normalized,u,n₀,
    hKc,hKcB,hRaw,hNormEq,hNorm,hUcont,hUnif,hUEq,hUae,hUae.trans (hReadQ 0 w₀),
    hUSU,hNSU,hUnifOn,ordinary,rawOrd,actual,normNative,hOrd,?_⟩
  intro k hk w
  obtain ⟨hAE,hNormAE,hLim⟩ := hNative k hk w
  exact ⟨hAE,hAE.trans (hReadQ k w),hNormAE,hLim⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualNormalizedCoverCores
