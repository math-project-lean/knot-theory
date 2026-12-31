import KnotHolonomy.ProofExecution20261113.OriginalIntrinsicClassFunctionsHaveTheirActualAmbientRealization
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
import KnotHolonomy.ProofExecution20261113.OriginalCompactGaugeLimitKeepsItsActualDeckAction

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Matrix Manifold
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalOrderedClutchKeepsItsSameEquivariantHomotopyAndWinding

universe u

def ExpectedActualType0 : Prop := (
  let S := ↥(Metric.sphere (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) 1)
  let axisRead := fun z : Circle => WithLp.toLp 2
      (![Complex.re (z : ℂ), Complex.im (z : ℂ), 0, 0] : Fin 4 → ℝ)
    
     ∃ i : Circle → S, Continuous i ∧ (∀ z, (i z).1 = axisRead z) ∧
       ∀ z, KnotHolonomy.FullContracts20261013.ASDGeometry.normalProjection (i z).1 = 0
)

def ExpectedActualType1 : Prop := (
  let I := Set.Icc (0 : ℝ) 1
  let t₀ : I := ⟨0, by norm_num [I]⟩
  let t₁ : I := ⟨1, by norm_num [I]⟩
  ∀ (P Q : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
    ‖(P : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) - (Q : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)‖ < 1 →
    let affine := fun t : I => (1 - (t : ℝ)) • (P : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) + (t : ℝ) • (Q : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
    let rowNorm := fun M : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 => Real.sqrt (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2)
    ∃ H : I → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2, Continuous H ∧ H t₀ = P ∧ H t₁ = Q ∧
      ∀ t, 0 < rowNorm (affine t) ∧ (H t : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) = (rowNorm (affine t))⁻¹ • affine t
)

def ExpectedActualType2 : Prop := (
  ∀ (ν ell : ℕ) [NeZero ν] (G : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
     0 < 2 * ell → 2 * ell < ν →
     (∀ d : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν, KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell d * G = G * KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell d) →
     let M := (G : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
     M 0 1 = 0 ∧ M 1 0 = 0 ∧ ‖M 0 0‖ = 1
)

def ExpectedActualType3 : Prop := (
  let I := Set.Icc (0 : ℝ) 1
  let t₀ : I := ⟨0, by norm_num [I]⟩
  let t₁ : I := ⟨1, by norm_num [I]⟩
  let S := ↥(Metric.sphere (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) 1)
  let K := Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) 1
  ∀ (ν ell : ℕ) [NeZero ν] (O : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 ≃ₗᵢ[ℝ] KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
    let τ := KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell
    ∀ (r : ℝ) (W : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
    0 < r → r ≤ 1 →
    (∀ k, ContinuousOn (W k) K) →
    (∀ k d x, x ∈ K → W k (O d x) = τ d * W k x * (τ d)⁻¹) →
    (∀ k, let h := fun (t : I) (x : S) => W k (((t : ℝ) * r) • x.1)
      Continuous (fun q : I × S => h q.1 q.2) ∧
      (∀ x : S, h t₀ x = W k 0 ∧ h t₁ x = W k (r • x.1)) ∧
      ∀ t d (x y : S), y.1 = O d x.1 → h t y = τ d * h t x * (τ d)⁻¹)
)

def ExpectedActualType4 : Prop := (
  let I := Set.Icc (0 : ℝ) 1
  let t₀ : I := ⟨0, by norm_num [I]⟩
  let t₁ : I := ⟨1, by norm_num [I]⟩
  let S := ↥(Metric.sphere (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) 1)
  let K := Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) 1
  ∀ (ν ell : ℕ) [NeZero ν] (O : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 ≃ₗᵢ[ℝ] KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
    let τ := KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell
    ∀ (r : ℝ) (W : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
    0 < r → r ≤ 1 →
    (∀ k, ContinuousOn (W k) K) →
    (∀ k d x, x ∈ K → W k (O d x) = τ d * W k x * (τ d)⁻¹) →
    ∀ (J : ℕ → S → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) (L : S → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
    let prod := fun k (x : S) => W k (r • x.1) * J k x
    let cUp := fun x : S => (L x)⁻¹
    (∀ k, Continuous (J k)) →
    (∀ k d (x y : S), y.1 = O d x.1 → J k y = τ d * J k x * (τ d)⁻¹) →
    TendstoUniformly (fun k x => (prod k x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) (fun x => (L x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) atTop →
    ((∀ k, let h := fun (t : I) (x : S) => W k (((t : ℝ) * r) • x.1)
      Continuous (fun q : I × S => h q.1 q.2) ∧
      (∀ x : S, h t₀ x = W k 0 ∧ h t₁ x = W k (r • x.1)) ∧
      ∀ t d (x y : S), y.1 = O d x.1 → h t y = τ d * h t x * (τ d)⁻¹)) ∧
    Continuous L ∧
    (∀ d (x y : S), y.1 = O d x.1 → L y = τ d * L x * (τ d)⁻¹) ∧
    ∀ᶠ k in atTop, ∃ H : I → S → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2,
      Continuous (fun q : I × S => H q.1 q.2) ∧
      (∀ x : S, H t₀ x = (J k x)⁻¹ ∧ H t₁ x = cUp x) ∧
      (∀ t d (x y : S), y.1 = O d x.1 → H t y = τ d * H t x * (τ d)⁻¹) ∧
      (0 < 2 * ell → 2 * ell < ν →
        ∀ t (x : S), KnotHolonomy.FullContracts20261013.ASDGeometry.normalProjection x.1 = 0 →
          (∀ d, O d x.1 = x.1) →
          let g := (H t x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
          g 0 1 = 0 ∧ g 1 0 = 0 ∧ ‖g 0 0‖ = 1)
)

def ExpectedActualType5 : Prop := (
  let I := Set.Icc (0 : ℝ) 1
  let t₀ : I := ⟨0, by norm_num [I]⟩
  let t₁ : I := ⟨1, by norm_num [I]⟩
  let S := ↥(Metric.sphere (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) 1)
  let K := Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) 1
  ∀ (ν ell : ℕ) [NeZero ν] (O : KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.DeckGroup ν → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 ≃ₗᵢ[ℝ] KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4),
    let τ := KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions.actualFiniteDeckLift ν ell
    let axisRead := fun z : Circle => WithLp.toLp 2
      (![Complex.re (z : ℂ), Complex.im (z : ℂ), 0, 0] : Fin 4 → ℝ)
    ∀ (r : ℝ) (W : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
    0 < r → r ≤ 1 →
    (∀ k, ContinuousOn (W k) K) →
    (∀ k d x, x ∈ K → W k (O d x) = τ d * W k x * (τ d)⁻¹) →
    ∀ (J : ℕ → S → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) (L : S → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
    let prod := fun k (x : S) => W k (r • x.1) * J k x
    let cUp := fun x : S => (L x)⁻¹
    (∀ k, Continuous (J k)) →
    (∀ k d (x y : S), y.1 = O d x.1 → J k y = τ d * J k x * (τ d)⁻¹) →
    TendstoUniformly (fun k x => (prod k x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) (fun x => (L x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) atTop →
    (∀ d z, O d (axisRead z) = axisRead z) →
    0 < 2 * ell → 2 * ell < ν →
    ∃ θaxis : Circle → S, Continuous θaxis ∧ (∀ z, (θaxis z).1 = axisRead z) ∧
    ∃ phaseInf : Circle → Circle,
      Continuous phaseInf ∧ (∀ z, (phaseInf z : ℂ) = (cUp (θaxis z) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) 0 0) ∧
      ∀ᶠ k in atTop, ∃ phase : Circle → Circle,
        Continuous phase ∧ (∀ z, (phase z : ℂ) = (((J k (θaxis z))⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) 0 0) ∧
        ∃ (m : ℤ) (f g gInv : C(I, ℝ)),
          f t₀ = 0 ∧ g t₀ = 0 ∧ gInv t₀ = 0 ∧
          f t₁ = (m : ℝ) * (2 * Real.pi) ∧ g t₁ = (m : ℝ) * (2 * Real.pi) ∧
          gInv t₁ = -(m : ℝ) * (2 * Real.pi) ∧
          ∀ t : I,
            let z := Circle.exp (2 * Real.pi * (t : ℝ))
            Circle.exp (f t) = phase z * (phase 1)⁻¹ ∧
            Circle.exp (g t) = phaseInf z * (phaseInf 1)⁻¹ ∧
            Circle.exp (gInv t) = (phaseInf z)⁻¹ * phaseInf 1
)

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup actualFiniteDeckLift)

private abbrev UnitInterval := Icc (0 : ℝ) 1
private abbrev UnitSphere := ↥(Metric.sphere (0 : E4) 1)

theorem the_actual_continuous_whole_ball_gauge_contracts_its_same_sphere_trace :
    ExpectedActualType3 := by
  intro ν ell _ O τ r W hr hr1 hW hDeck k h
  have radial_mem (t : UnitInterval) (x : UnitSphere) :
      (((t : ℝ) * r) • x.1) ∈ Metric.closedBall (0 : E4) 1 := by
    have hx : ‖x.1‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using x.property
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg t.property.1 hr.le), hx, mul_one]
    exact (mul_le_of_le_one_left hr.le t.property.2).trans hr1
  let radial (q : UnitInterval × UnitSphere) := ((q.1 : ℝ) * r) • q.2.1
  have hc : Continuous radial :=
    ((continuous_subtype_val.comp continuous_fst).mul_const r).smul
      (continuous_subtype_val.comp continuous_snd)
  refine ⟨continuousOn_univ.mp ((hW k).comp hc.continuousOn
    (fun q _ => radial_mem q.1 q.2)), ?_, ?_⟩
  · intro x
    constructor
    · change W k ((0 * r) • x.1) = W k 0
      rw [zero_mul, zero_smul]
    · change W k ((1 * r) • x.1) = W k (r • x.1)
      rw [one_mul]
  · intro t d x y hxy
    change W k (((t : ℝ) * r) • y.1) =
      τ d * W k (((t : ℝ) * r) • x.1) * (τ d)⁻¹
    rw [hxy, ← map_smul]
    exact hDeck k d _ (radial_mem t x)

open KnotHolonomy.FullContracts20261013

open private vector_norm_sq from
  KnotHolonomy.ProofExecution20261113.OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates
open private normalProjection_apply from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

private def orderedAxisRead (z : Circle) : E4 :=
  WithLp.toLp 2 (![Complex.re (z : ℂ), Complex.im (z : ℂ), 0, 0] : Fin 4 → ℝ)

private theorem orderedAxisRead_norm (z : Circle) : ‖orderedAxisRead z‖ = 1 := by
  have h := Complex.sq_norm_sub_sq_re (z : ℂ)
  rw [Circle.norm_coe] at h
  have hsq := vector_norm_sq (orderedAxisRead z)
  simp [orderedAxisRead] at hsq
  change ‖orderedAxisRead z‖ ^ 2 = _ at hsq
  nlinarith [norm_nonneg (orderedAxisRead z)]

private theorem orderedAxisRead_cont : Continuous orderedAxisRead := by
  unfold orderedAxisRead
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact Complex.continuous_re.comp continuous_subtype_val
  · exact Complex.continuous_im.comp continuous_subtype_val
  · exact continuous_const
  · exact continuous_const

theorem the_actual_ordered_axis_circle_embeds_in_its_same_three_sphere :
    ExpectedActualType0 := by
  have hs : ∀ z : Circle, orderedAxisRead z ∈ Metric.sphere (0 : E4) 1 := by
    intro z
    rw [Metric.mem_sphere, dist_zero_right]
    exact orderedAxisRead_norm z
  refine ⟨fun z => ⟨orderedAxisRead z, hs z⟩, orderedAxisRead_cont.subtype_mk _, fun _ => rfl, ?_⟩
  intro z
  change ASDGeometry.normalProjection (orderedAxisRead z) = 0
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · change (ASDGeometry.normalProjection (orderedAxisRead z)).ofLp 0 = (0 : ℝ)
    rw [(normalProjection_apply _).1]
    rfl
  · change (ASDGeometry.normalProjection (orderedAxisRead z)).ofLp 1 = (0 : ℝ)
    rw [(normalProjection_apply _).2]
    rfl

open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover (deckGauge circleDiagonal_coe)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
  (the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)

open private rowEnergy rowEnergy_unit from
  KnotHolonomy.ProofExecution20261113.OriginalIntrinsicClassFunctionsHaveTheirActualAmbientRealization

theorem the_actual_original_nonscalar_deck_has_its_ordered_diagonal_centralizer :
    ExpectedActualType2 := by
  intro ν ell _ G hPos hLess hComm M
  have hν : 0 < (ν : ℝ) := by exact_mod_cast (lt_trans hPos hLess)
  have hell₀ : 0 < ell := by omega
  have hell : 0 < (ell : ℝ) := by exact_mod_cast hell₀
  have hn : 2 * (ell : ℝ) < (ν : ℝ) := by exact_mod_cast hLess
  have hπ : 0 < 2 * Real.pi := by positivity
  let t : ℝ := (ell : ℝ) * (2 * Real.pi / (ν : ℝ))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht2 : t + t < 2 * Real.pi := by
    have h := mul_lt_mul_of_pos_left ((div_lt_one hν).2 hn) hπ
    calc
      t + t = (2 * Real.pi) * (2 * (ell : ℝ) / (ν : ℝ)) := by
        dsimp [t]
        ring
      _ < (2 * Real.pi) * 1 := h
      _ = _ := mul_one _
  let c : Circle := (ASDAdjoint.deckCircle ν 1 ^ ell)⁻¹
  have hphase : Circle.exp t = c⁻¹ := by
    simp [t, c, ASDAdjoint.deckCircle]
  have hdistinct : (c : ℂ) ≠ (c : ℂ)⁻¹ := by
    intro he
    have hc : c = c⁻¹ := Subtype.ext (by simpa only [Circle.coe_inv] using he)
    have hp : Circle.exp (t + t) = 1 := calc
      Circle.exp (t + t) = c⁻¹ * c⁻¹ := by rw [Circle.exp_add, hphase]
      _ = c⁻¹ * c := congrArg (fun z : Circle => c⁻¹ * z) hc.symm
      _ = 1 := inv_mul_cancel _
    have ht2pos : 0 < t + t := add_pos ht ht
    have hinj := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by rw [sub_zero])
    exact (ne_of_gt ht2pos) (hinj ⟨ht2pos.le, ht2⟩ ⟨le_rfl, hπ⟩ (hp.trans Circle.exp_zero.symm))
  let d : DeckGroup ν := Multiplicative.ofAdd ((1 : ℤ) : ZMod ν)
  obtain ⟨_O, _hO, _hi, _hr, _h1, _hmul, hlift, _rest⟩ :=
    the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν ell
  let D : Matrix2 := !![(c : ℂ), 0; 0, (c : ℂ)⁻¹]
  have hD : (actualFiniteDeckLift ν ell d : Matrix2) = D := by
    rw [show actualFiniteDeckLift ν ell d = deckGauge ell (ASDAdjoint.deckCircle ν 1) from hlift 1]
    exact circleDiagonal_coe c
  have hd : D * M = M * D := by
    have hm := congrArg (fun U : SU2 => (U : Matrix2)) (hComm d)
    change (actualFiniteDeckLift ν ell d : Matrix2) * M =
      M * (actualFiniteDeckLift ν ell d : Matrix2) at hm
    simpa only [hD] using hm
  have h01 : M 0 1 = 0 := by
    have he : (c : ℂ) * M 0 1 = M 0 1 * (c : ℂ)⁻¹ := by
      simpa [D, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hd 0) 1
    have hprod : ((c : ℂ) - (c : ℂ)⁻¹) * M 0 1 = 0 := by linear_combination he
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hdistinct)
  have h10 : M 1 0 = 0 := by
    have he : (c : ℂ)⁻¹ * M 1 0 = M 1 0 * (c : ℂ) := by
      simpa [D, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hd 1) 0
    have hprod : ((c : ℂ)⁻¹ - (c : ℂ)) * M 1 0 = 0 := by linear_combination he
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hdistinct.symm)
  refine ⟨h01, h10, ?_⟩
  have hrows : Complex.normSq (M 0 0) + Complex.normSq (M 0 1) = 1 := rowEnergy_unit G
  rw [h01] at hrows
  have hs : ‖M 0 0‖ ^ 2 = 1 := by simpa only [Complex.sq_norm, map_zero, add_zero] using hrows
  nlinarith [norm_nonneg (M 0 0)]

end KnotHolonomy.ProofExecution20261113.OriginalOrderedClutchKeepsItsSameEquivariantHomotopyAndWinding

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology BigOperators

namespace KnotHolonomy.ProofExecution20261113.OrderedClutchCircleLift

private abbrev I := Icc (0 : ℝ) 1
private def t₀ : I := ⟨0, by norm_num⟩
private def t₁ : I := ⟨1, by norm_num⟩

private def clamp (n i : ℕ) (t : I) : I :=
  ⟨min t.1 ((i : ℝ) / (n : ℝ)), ⟨le_min t.2.1 (by positivity), (min_le_left _ _).trans t.2.2⟩⟩

private theorem clamp_continuous (n i : ℕ) : Continuous (clamp n i) :=
  (continuous_subtype_val.min continuous_const).subtype_mk _

private theorem clamp_first (n : ℕ) (t : I) : clamp n 0 t = t₀ := by
  apply Subtype.ext
  change min t.1 (((0 : ℕ) : ℝ) / (n : ℝ)) = 0
  rw [Nat.cast_zero, zero_div, min_eq_right t.2.1]

private theorem clamp_last (n : ℕ) (hn : 0 < n) (t : I) : clamp n n t = t := by
  apply Subtype.ext
  change min t.1 ((n : ℝ) / (n : ℝ)) = t.1
  rw [div_self (by exact_mod_cast hn.ne'), min_eq_left t.2.2]

private theorem clamp_at_zero (n i : ℕ) : clamp n i t₀ = t₀ := by
  apply Subtype.ext
  change min (0 : ℝ) ((i : ℝ) / (n : ℝ)) = 0
  exact min_eq_left (by positivity)

private theorem clamp_step_dist (n i : ℕ) (t : I) :
    dist (clamp n (i + 1) t) (clamp n i t) ≤ 1 / (n : ℝ) := by
  change |min t.1 (((i + 1 : ℕ) : ℝ) / (n : ℝ)) - min t.1 ((i : ℝ) / (n : ℝ))| ≤ _
  have hmono : (i : ℝ) / (n : ℝ) ≤ (((i + 1 : ℕ) : ℝ) / (n : ℝ)) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min_left _ hmono))]
  rcases le_total t.1 ((i : ℝ) / (n : ℝ)) with h | h
  · rw [min_eq_left (h.trans hmono), min_eq_left h, sub_self]
    positivity
  · rw [min_eq_right h]
    calc
      _ ≤ (((i + 1 : ℕ) : ℝ) / (n : ℝ)) - (i : ℝ) / (n : ℝ) :=
        sub_le_sub_right (min_le_right _ _) _
      _ = _ := by push_cast; ring

private theorem phase_ratio_in_slitPlane (a b : Circle) (h : dist a b < 1) :
    ((a / b : Circle) : ℂ) ∈ Complex.slitPlane := by
  have hd : ‖((a / b : Circle) : ℂ) - 1‖ = dist a b := by
    change ‖((a / b : Circle) : ℂ) - 1‖ = dist (a : ℂ) (b : ℂ)
    rw [Circle.coe_div, div_sub_one (Circle.coe_ne_zero b), norm_div, Circle.norm_coe,
      div_one, dist_eq_norm]
  have hr := Complex.abs_re_le_norm (((a / b : Circle) : ℂ) - 1)
  have hlt := lt_of_le_of_lt hr (hd ▸ h)
  rw [Complex.sub_re, Complex.one_re] at hlt
  exact Or.inl (by linarith [(abs_lt.mp hlt).1])

private theorem exp_steps (z : ℕ → Circle) (n : ℕ) :
    Circle.exp (∑ i ∈ Finset.range n, Complex.arg ((z (i + 1) / z i : Circle) : ℂ)) =
      z n / z 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Circle.exp_add, ih, Circle.exp_arg]
    exact div_mul_div_cancel' _ _ _

/-- A single continuous real lift over an entire based family and its common endpoint. -/
theorem based_circle_loop_family_has_one_integer_endpoint (F : I × I → Circle)
    (hF : Continuous F) (h₀ : ∀ s, F (s, t₀) = 1) (h₁ : ∀ s, F (s, t₁) = 1) :
    ∃ G : C(I × I, ℝ),
      (∀ s, G (s, t₀) = 0) ∧ (∀ s t, Circle.exp (G (s, t)) = F (s, t)) ∧
      ∃ m : ℤ, ∀ s, G (s, t₁) = (m : ℝ) * (2 * Real.pi) := by
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have : ConnectedSpace I := isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num))
  obtain ⟨δ, hδ, hUC⟩ := (Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hF)) 1 zero_lt_one
  obtain ⟨n, hmesh⟩ := exists_nat_one_div_lt hδ
  let N := n + 1
  have hN : 0 < N := Nat.zero_lt_succ n
  have hmesh' : 1 / (N : ℝ) < δ := by simpa only [N, Nat.cast_add, Nat.cast_one] using hmesh
  let sample (i : ℕ) (q : I × I) := F (q.1, clamp N i q.2)
  have hc (i : ℕ) : Continuous (sample i) :=
    hF.comp (continuous_fst.prodMk ((clamp_continuous N i).comp continuous_snd))
  let step (i : ℕ) (q : I × I) := sample (i + 1) q / sample i q
  have hcstep (i : ℕ) : Continuous (fun q => Complex.arg ((step i q : Circle) : ℂ)) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have hdist : dist (q.1, clamp N (i + 1) q.2) (q.1, clamp N i q.2) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact (clamp_step_dist N i q.2).trans_lt hmesh'
    have hcut := phase_ratio_in_slitPlane _ _ (hUC hdist)
    have hratio : Continuous (fun q : I × I => (step i q : ℂ)) :=
      continuous_subtype_val.comp ((hc (i + 1)).div' (hc i))
    have harg : ContinuousAt Complex.arg (step i q : ℂ) :=
      Complex.continuousAt_arg hcut
    exact ContinuousAt.comp (f := fun q : I × I => (step i q : ℂ)) (x := q) harg hratio.continuousAt
  let G : C(I × I, ℝ) := ⟨fun q => ∑ i ∈ Finset.range N,
    Complex.arg ((step i q : Circle) : ℂ),
    continuous_finsetSum _ (fun i _ => hcstep i)⟩
  have hG₀ (s : I) : G (s, t₀) = 0 := by
    change (∑ i ∈ Finset.range N, Complex.arg ((step i (s, t₀) : Circle) : ℂ)) = 0
    simp [step, sample, clamp_at_zero]
  have hGexp (s t : I) : Circle.exp (G (s, t)) = F (s, t) := by
    calc
      _ = sample N (s, t) / sample 0 (s, t) := exp_steps (fun i => sample i (s, t)) N
      _ = _ := by simp [sample, clamp_first, clamp_last N hN, h₀]
  have hgEnd (s : I) : ∃ m : ℤ, G (s, t₁) = (m : ℝ) * (2 * Real.pi) :=
    Circle.exp_eq_one.mp ((hGexp s t₁).trans (h₁ s))
  let M := AddSubgroup.zmultiples (2 * Real.pi)
  have hmem (s : I) : G (s, t₁) ∈ M := by
    obtain ⟨m, hm⟩ := hgEnd s
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, by rw [zsmul_eq_mul, hm]⟩
  let endRead (s : I) : M := ⟨G (s, t₁), hmem s⟩
  have : DiscreteTopology M := NormedSpace.discreteTopology_zmultiples _
  have hcont : Continuous endRead :=
    (G.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  have hconstant (s : I) : endRead s = endRead t₀ :=
    (isConnected_range hcont).isPreconnected.subsingleton ⟨s, rfl⟩ ⟨t₀, rfl⟩
  obtain ⟨m, hm⟩ := hgEnd t₀
  refine ⟨G, hG₀, hGexp, m, fun s => ?_⟩
  exact (congrArg Subtype.val (hconstant s)).trans hm


theorem inverse_circle_loop_has_opposite_angle_endpoint (F : I × I → Circle)
    (hF : Continuous F) (h₀ : ∀ s, F (s, t₀) = 1) (h₁ : ∀ s, F (s, t₁) = 1) :
    ∃ (m : ℤ) (f g gInv : C(I, ℝ)),
      f t₀ = 0 ∧ g t₀ = 0 ∧ gInv t₀ = 0 ∧
      f t₁ = (m : ℝ) * (2 * Real.pi) ∧ g t₁ = (m : ℝ) * (2 * Real.pi) ∧
      gInv t₁ = -(m : ℝ) * (2 * Real.pi) ∧
      ∀ t : I, Circle.exp (f t) = F (t₀, t) ∧ Circle.exp (g t) = F (t₁, t) ∧
        Circle.exp (gInv t) = (F (t₁, t))⁻¹ := by
  obtain ⟨G, hz, hexp, m, hend⟩ := based_circle_loop_family_has_one_integer_endpoint F hF h₀ h₁
  let f : C(I, ℝ) := G.comp ⟨fun t => (t₀, t), continuous_const.prodMk continuous_id⟩
  let g : C(I, ℝ) := G.comp ⟨fun t => (t₁, t), continuous_const.prodMk continuous_id⟩
  let gInv : C(I, ℝ) := ⟨fun t => -g t, g.continuous.neg⟩
  refine ⟨m, f, g, gInv, hz t₀, hz t₁, ?_, hend t₀, hend t₁, ?_, ?_⟩
  · change -G (t₁, t₀) = 0
    rw [hz, neg_zero]
  · change -G (t₁, t₁) = -(m : ℝ) * (2 * Real.pi)
    rw [hend, neg_mul]
  · intro t
    refine ⟨hexp t₀ t, hexp t₁ t, ?_⟩
    change Circle.exp (-G (t₁, t)) = _
    rw [Circle.exp_neg, hexp]


end KnotHolonomy.ProofExecution20261113.OrderedClutchCircleLift


namespace KnotHolonomy.ProofExecution20261113.OriginalOrderedClutchKeepsItsSameEquivariantHomotopyAndWinding

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open KnotHolonomy.ProofExecution20261113.OrderedClutchCircleLift
  (inverse_circle_loop_has_opposite_angle_endpoint)

private def timeZero : UnitInterval := ⟨0, by norm_num⟩
private def timeOne : UnitInterval := ⟨1, by norm_num⟩

private def positiveLoop (t : UnitInterval) : Circle := Circle.exp (2 * Real.pi * (t : ℝ))

private theorem positiveLoop_continuous : Continuous positiveLoop :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)

private theorem positiveLoop_zero : positiveLoop timeZero = 1 := by
  change Circle.exp (2 * Real.pi * 0) = 1
  rw [mul_zero, Circle.exp_zero]

private theorem positiveLoop_one : positiveLoop timeOne = 1 := by
  change Circle.exp (2 * Real.pi * 1) = 1
  rw [mul_one, Circle.exp_two_pi]

private theorem continuous_first_entry (F : Type*) [TopologicalSpace F]
    {U : F → SU2} (hU : Continuous U) :
    Continuous (fun x => (U x : Matrix2) 0 0) := by
  have hval : Continuous (fun x => (U x : Matrix2)) := continuous_subtype_val.comp hU
  have hrow : Continuous (fun M : Matrix2 => M (0 : Fin 2)) := continuous_apply 0
  exact (continuous_apply (0 : Fin 2)).comp (hrow.comp hval)

private theorem ordered_angle_contract_from_fixed_axis_clutch (hclutch : ExpectedActualType4) :
    ExpectedActualType5 := by
  intro ν ell _ O τ axisRead r W hr h_r hW hWdeck J L prod cUp hJ hJdeck hUlt hAxis hPos hLess
  obtain ⟨θ, hθ, hθread, hθnormal⟩ :=
    the_actual_ordered_axis_circle_embeds_in_its_same_three_sphere
  have hfix (d : DeckGroup ν) (z : Circle) : O d (θ z).1 = (θ z).1 := by
    simpa only [hθread] using hAxis d z
  obtain ⟨_, hL, _, hLate⟩ :=
    hclutch ν ell O r W hr h_r hW hWdeck J L hJ hJdeck hUlt
  obtain ⟨kInf, HInf, hHInf, hEndInf, _, hDiagInf⟩ := hLate.exists
  have hInfNorm (z : Circle) : ‖(HInf timeOne (θ z) : Matrix2) 0 0‖ = 1 :=
    (hDiagInf hPos hLess timeOne (θ z) (hθnormal z) (fun d => hfix d z)).2.2
  let phaseInf (z : Circle) : Circle :=
    ⟨(HInf timeOne (θ z) : Matrix2) 0 0, by
      change (HInf timeOne (θ z) : Matrix2) 0 0 ∈ Metric.sphere (0 : ℂ) 1
      rw [Metric.mem_sphere, dist_zero_right]
      exact hInfNorm z⟩
  have hInfCont : Continuous phaseInf :=
    (continuous_first_entry Circle
      (hHInf.comp (continuous_const.prodMk hθ))).subtype_mk _
  have hInfRead (z : Circle) : (phaseInf z : ℂ) = (cUp (θ z) : Matrix2) 0 0 :=
    congrArg (fun U : SU2 => (U : Matrix2) 0 0) (hEndInf (θ z)).2
  refine ⟨θ, hθ, hθread, phaseInf, hInfCont, hInfRead, ?_⟩
  filter_upwards [hLate] with k h
  obtain ⟨H, hH, hEnds, _hDeck, hDiag⟩ := h
  have hPnorm (p : UnitInterval × Circle) : ‖(H p.1 (θ p.2) : Matrix2) 0 0‖ = 1 :=
    (hDiag hPos hLess p.1 (θ p.2) (hθnormal _) (fun d => hfix d _)).2.2
  let phaseAt (p : UnitInterval × Circle) : Circle :=
    ⟨(H p.1 (θ p.2) : Matrix2) 0 0, by
      change (H p.1 (θ p.2) : Matrix2) 0 0 ∈ Metric.sphere (0 : ℂ) 1
      rw [Metric.mem_sphere, dist_zero_right]
      exact hPnorm p⟩
  have hP : Continuous phaseAt :=
    (continuous_first_entry (UnitInterval × Circle)
      (hH.comp (continuous_fst.prodMk (hθ.comp continuous_snd)))).subtype_mk _
  let phase (z : Circle) := phaseAt (timeZero, z)
  have hPhase : Continuous phase := hP.comp (continuous_const.prodMk continuous_id)
  have hPhaseRead (z : Circle) :
      (phase z : ℂ) = ((J k (θ z))⁻¹ : SU2).val 0 0 :=
    congrArg (fun U : SU2 => (U : Matrix2) 0 0) (hEnds (θ z)).1
  have hInfEnd (z : Circle) : phaseAt (timeOne, z) = phaseInf z := by
    apply Subtype.ext
    exact (congrArg (fun U : SU2 => (U : Matrix2) 0 0) (hEnds (θ z)).2).trans (hInfRead z).symm
  let F (q : UnitInterval × UnitInterval) :=
    phaseAt (q.1, positiveLoop q.2) / phaseAt (q.1, 1)
  have hF : Continuous F :=
    (hP.comp (continuous_fst.prodMk (positiveLoop_continuous.comp continuous_snd))).div'
      (hP.comp (continuous_fst.prodMk continuous_const))
  have hF₀ (s : UnitInterval) : F (s, timeZero) = 1 := by simp [F, positiveLoop_zero]
  have hF₁ (s : UnitInterval) : F (s, timeOne) = 1 := by simp [F, positiveLoop_one]
  obtain ⟨m, f, g, gInv, hf₀, hg₀, hgi₀, hf₁, hg₁, hgi₁, hlift⟩ :=
    inverse_circle_loop_has_opposite_angle_endpoint F hF hF₀ hF₁
  refine ⟨phase, hPhase, hPhaseRead, m, f, g, gInv, hf₀, hg₀, hgi₀, hf₁, hg₁, hgi₁, ?_⟩
  intro t
  change Circle.exp (f t) = phase (positiveLoop t) * (phase 1)⁻¹ ∧
    Circle.exp (g t) = phaseInf (positiveLoop t) * (phaseInf 1)⁻¹ ∧
    Circle.exp (gInv t) = (phaseInf (positiveLoop t))⁻¹ * phaseInf 1
  obtain ⟨hf, hg, hgi⟩ := hlift t
  change Circle.exp (f t) = F (timeZero, t) at hf
  change Circle.exp (g t) = F (timeOne, t) at hg
  change Circle.exp (gInv t) = (F (timeOne, t))⁻¹ at hgi
  have hFend : F (timeOne, t) = phaseInf (positiveLoop t) / phaseInf 1 := by
    change phaseAt (timeOne, positiveLoop t) / phaseAt (timeOne, 1) = _
    rw [hInfEnd, hInfEnd]
  refine ⟨?_, ?_, ?_⟩
  · change Circle.exp (f t) = phase (positiveLoop t) / phase 1 at hf
    rw [div_eq_mul_inv] at hf
    exact hf
  · rw [hFend, div_eq_mul_inv] at hg
    exact hg
  · rw [hFend, inv_div, div_eq_mul_inv, mul_comm (phaseInf 1)] at hgi
    exact hgi


open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open private quaternionLinear readQuaternion original_su2_read_inverse from
  KnotHolonomy.ProofExecution20261113.OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates
open private rowReadLinear rowEnergy rowEnergy_unit read_norm_sq rowUnit rowUnit_unit
  rowMatrix quaternion_read_eq normalizedRow normalizedRow_smoothAt rowUnit_coe_of_pos
  rowUnit_coe_formula from
  KnotHolonomy.ProofExecution20261113.OriginalIntrinsicClassFunctionsHaveTheirActualAmbientRealization

private def blend (P Q : SU2) (u : ℝ) : Matrix2 :=
  (1 - u) • (P : Matrix2) + u • (Q : Matrix2)

private theorem blend_read (P Q : SU2) (u : ℝ) :
    readQuaternion (blend P Q u) =
      (1 - u) • readQuaternion (P : Matrix2) + u • readQuaternion (Q : Matrix2) := by
  change rowReadLinear (blend P Q u) =
    (1 - u) • rowReadLinear (P : Matrix2) + u • rowReadLinear (Q : Matrix2)
  simp only [blend, map_add, map_smul]

private theorem blend_quaternion (P Q : SU2) (u : ℝ) :
    quaternionLinear (readQuaternion (blend P Q u)) = blend P Q u := by
  rw [blend_read, map_add, map_smul, map_smul]
  have hp := (original_su2_read_inverse (P : Matrix2) P.property).2
  have hq := (original_su2_read_inverse (Q : Matrix2) Q.property).2
  change _ = _ at hp hq
  have hP : quaternionLinear (readQuaternion (P : Matrix2)) = (P : Matrix2) := hp
  have hQ : quaternionLinear (readQuaternion (Q : Matrix2)) = (Q : Matrix2) := hq
  rw [hP, hQ]
  rfl

private theorem entry_le_norm (A : Matrix2) (i j : Fin 2) : ‖A i j‖ ≤ ‖A‖ := by
  let f : Fin 2 → Fin 2 → ℂ := A
  change ‖f i j‖ ≤ ‖f‖
  exact (norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)

private theorem blend_row_pos_of_nonantipodal (P Q : SU2) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1)
    (hne : (Q : Matrix2) ≠ -(P : Matrix2)) : 0 < rowEnergy (blend P Q u) := by
  by_contra! hn
  rw [← read_norm_sq] at hn
  have hz : readQuaternion (blend P Q u) = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (readQuaternion (blend P Q u))]
  have hM : blend P Q u = 0 := by
    rw [← blend_quaternion, hz, map_zero]
  have hp := (original_su2_read_inverse (P : Matrix2) P.property).1
  have hq := (original_su2_read_inverse (Q : Matrix2) Q.property).1
  have hv : (1 - u) • readQuaternion (P : Matrix2) = -(u • readQuaternion (Q : Matrix2)) :=
    eq_neg_of_add_eq_zero_left (by rw [← blend_read, hz])
  have hs := congrArg norm hv
  rw [norm_neg, norm_smul, norm_smul, hp, hq, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hu.2), abs_of_nonneg hu.1, mul_one, mul_one] at hs
  have hu₂ : u = (1 / 2 : ℝ) := by linarith
  have hsum : (1 / 2 : ℝ) • ((P : Matrix2) + (Q : Matrix2)) = 0 := by
    rw [blend, hu₂, show 1 - 1 / 2 = (1 / 2 : ℝ) by norm_num, ← smul_add] at hM
    exact hM
  have hPa : (P : Matrix2) + (Q : Matrix2) = 0 :=
    (smul_eq_zero.mp hsum).resolve_left (by norm_num)
  exact hne (eq_neg_of_add_eq_zero_right hPa)

private theorem blend_row_pos (P Q : SU2) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1)
    (hclose : ‖(P : Matrix2) - (Q : Matrix2)‖ < 1) : 0 < rowEnergy (blend P Q u) := by
  apply blend_row_pos_of_nonantipodal P Q u hu
  intro hAnti
  have hPa : (P : Matrix2) + (Q : Matrix2) = 0 := by rw [hAnti, add_neg_cancel]
  have hd : (P : Matrix2) - (Q : Matrix2) = (2 : ℝ) • (P : Matrix2) := by
    rw [eq_neg_of_add_eq_zero_right hPa, sub_neg_eq_add, two_smul]
  rw [hd, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hclose
  have hpNorm : ‖(P : Matrix2)‖ < (1 / 2 : ℝ) := by linarith
  have e₀ := (entry_le_norm (P : Matrix2) 0 0).trans_lt hpNorm
  have e₁ := (entry_le_norm (P : Matrix2) 0 1).trans_lt hpNorm
  have hrow := rowEnergy_unit P
  unfold rowEnergy at hrow
  rw [← Complex.sq_norm, ← Complex.sq_norm] at hrow
  have s₀ := mul_pos (sub_pos.mpr e₀) (by positivity : 0 < 1 / 2 + ‖(P : Matrix2) 0 0‖)
  have s₁ := mul_pos (sub_pos.mpr e₁) (by positivity : 0 < 1 / 2 + ‖(P : Matrix2) 0 1‖)
  nlinarith only [hrow, s₀, s₁]

private theorem rowUnit_continuous_of_pos {X : Type*} [TopologicalSpace X]
    {F : X → Matrix2} (hF : Continuous F) (hpos : ∀ x, 0 < rowEnergy (F x)) :
    Continuous (fun x => rowUnit (F x)) := by
  have hn : Continuous (fun x => normalizedRow (F x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (normalizedRow_smoothAt _ (hpos x)).continuousAt.comp hF.continuousAt
  have hq : Continuous (fun x => quaternionLinear (normalizedRow (F x))) :=
    quaternionLinear.toContinuousLinearMap.continuous.comp hn
  apply continuous_induced_rng.mpr
  change Continuous (fun x => (rowUnit (F x) : Matrix2))
  have he : (fun x => (rowUnit (F x) : Matrix2)) =
      fun x => quaternionLinear (normalizedRow (F x)) :=
    funext fun x => rowUnit_coe_of_pos _ (hpos x)
  rw [he]
  exact hq

private theorem normalized_blend_formula (P Q : SU2) (u : ℝ)
    (hu : u ∈ Icc (0 : ℝ) 1) (hclose : ‖(P : Matrix2) - (Q : Matrix2)‖ < 1) :
    (rowUnit (blend P Q u) : Matrix2) =
      (Real.sqrt (rowEnergy (blend P Q u)))⁻¹ • blend P Q u := by
  rw [rowUnit_coe_formula _ (blend_row_pos P Q u hu hclose), ← quaternion_read_eq]
  exact congrArg (fun M : Matrix2 => (Real.sqrt (rowEnergy (blend P Q u)))⁻¹ • M)
    (blend_quaternion P Q u)

/-- The same normalized blend is continuous for a joint family of close pairs. -/
private theorem normalized_family {X : Type*} [TopologicalSpace X]
    (P Q : X → SU2) (u : X → ℝ) (hP : Continuous P) (hQ : Continuous Q)
    (hu : Continuous u) (hint : ∀ x, u x ∈ Icc (0 : ℝ) 1)
    (hclose : ∀ x, ‖(P x : Matrix2) - (Q x : Matrix2)‖ < 1) :
    Continuous (fun x => rowUnit (blend (P x) (Q x) (u x))) := by
  apply rowUnit_continuous_of_pos
  · exact ((continuous_const.sub hu).smul (continuous_subtype_val.comp hP)).add
      (hu.smul (continuous_subtype_val.comp hQ))
  · intro x
    exact blend_row_pos _ _ _ (hint x) (hclose x)

theorem the_actual_nearby_unitary_pair_has_its_normalized_linear_interval : ExpectedActualType1 := by
  intro P Q hclose affine rowNorm
  let I := Icc (0 : ℝ) 1
  let H (t : I) := rowUnit (blend P Q (t : ℝ))
  have hpos (t : I) := blend_row_pos P Q (t : ℝ) t.property hclose
  refine ⟨H, normalized_family (fun _ : I => P) (fun _ : I => Q) Subtype.val
    continuous_const continuous_const continuous_subtype_val (fun t => t.property)
    (fun _ => hclose), ?_, ?_, ?_⟩
  · change rowUnit (blend P Q 0) = P
    simpa only [blend, sub_zero, one_smul, zero_smul, add_zero] using rowUnit_unit P
  · change rowUnit (blend P Q 1) = Q
    simpa only [blend, sub_self, zero_smul, one_smul, zero_add] using rowUnit_unit Q
  · intro t
    have he : rowNorm (affine t) = Real.sqrt (rowEnergy (blend P Q (t : ℝ))) := by
      change Real.sqrt (‖(blend P Q (t : ℝ)) 0 0‖ ^ 2 + ‖(blend P Q (t : ℝ)) 0 1‖ ^ 2) = _
      simp only [Complex.sq_norm, rowEnergy]
    rw [he]
    exact ⟨Real.sqrt_pos.2 (hpos t), normalized_blend_formula P Q (t : ℝ) t.property hclose⟩


open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
  (circleDiagonalHom circleDiagonal_coe)

private theorem diagonal_formula (c : Circle) :
    (circleDiagonalHom c : Matrix2) = !![(c : ℂ), 0; 0, (c : ℂ)⁻¹] :=
  circleDiagonal_coe c

private theorem inverse_diagonal_formula (c : Circle) :
    ((circleDiagonalHom c)⁻¹ : SU2).val = !![(c : ℂ)⁻¹, 0; 0, (c : ℂ)] := by
  rw [← map_inv, diagonal_formula]
  simp only [Circle.coe_inv, inv_inv]

private theorem diagonal_conjugation_rowEnergy (c : Circle) (M : Matrix2) :
    rowEnergy ((circleDiagonalHom c : Matrix2) * M * ((circleDiagonalHom c)⁻¹ : SU2).val) =
      rowEnergy M := by
  rw [diagonal_formula, inverse_diagonal_formula]
  let C : ℂ := c
  let D : Matrix2 := !![C, 0; 0, C⁻¹]
  let Dinv : Matrix2 := !![C⁻¹, 0; 0, C]
  change rowEnergy (D * M * Dinv) = rowEnergy M
  have H00 : (D * M * Dinv) 0 0 = M 0 0 := by
    simp [D, Dinv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    field_simp [show C ≠ 0 from c.coe_ne_zero]
  have H01 : (D * M * Dinv) 0 1 = C * M 0 1 * C := by
    simp [D, Dinv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  unfold rowEnergy
  rw [H00, H01, map_mul, map_mul]
  have hc : Complex.normSq C = 1 := by
    rw [Complex.normSq_eq_norm_sq, show ‖C‖ = 1 from Circle.norm_coe c, one_pow]
  simp only [hc, one_mul, mul_one]

private theorem normalized_blend_commutes_with_actual_diagonal_conjugation
    (c : Circle) (P Q : SU2) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1)
    (hclose : ‖(P : Matrix2) - (Q : Matrix2)‖ < 1) :
    let D := circleDiagonalHom c
    let P' := D * P * D⁻¹
    let Q' := D * Q * D⁻¹
    ‖(P' : Matrix2) - (Q' : Matrix2)‖ < 1 →
    rowUnit (blend P' Q' u) = D * rowUnit (blend P Q u) * D⁻¹ := by
  intro D P' Q' hClose'
  have ha : blend P' Q' u =
      (D : Matrix2) * blend P Q u * (D⁻¹ : SU2).val := by
    change (1-u) • ((D : Matrix2) * (P : Matrix2) * (D⁻¹ : SU2).val) +
      u • ((D : Matrix2) * (Q : Matrix2) * (D⁻¹ : SU2).val) = _
    simp only [blend, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  apply Subtype.ext
  change (rowUnit (blend P' Q' u) : Matrix2) =
    (D : Matrix2) * (rowUnit (blend P Q u) : Matrix2) * (D⁻¹ : SU2).val
  rw [normalized_blend_formula _ _ u hu hClose', normalized_blend_formula _ _ u hu hclose,
    ha, diagonal_conjugation_rowEnergy]
  rw [Matrix.mul_smul, Matrix.smul_mul]



private def leftSpeed (t : UnitInterval) : UnitInterval :=
  ⟨min (2 * (t : ℝ)) 1, ⟨le_min (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) t.property.1) (by norm_num), min_le_right _ _⟩⟩

private def rightSpeed (t : UnitInterval) : UnitInterval :=
  ⟨max (2 * (t : ℝ) - 1) 0,
    ⟨le_max_right _ _, max_le (by linarith [t.property.2]) (by norm_num)⟩⟩

private theorem continuous_leftSpeed : Continuous leftSpeed :=
  ((continuous_subtype_val.const_mul 2).min continuous_const).subtype_mk _

private theorem continuous_rightSpeed : Continuous rightSpeed :=
  (((continuous_subtype_val.const_mul 2).sub continuous_const).max continuous_const).subtype_mk _

private theorem splice_equivariant {D X G : Type*} [TopologicalSpace X] [TopologicalSpace G]
    (rel : D → X → X → Prop) (act : D → G → G)
    (A B : UnitInterval → X → G)
    (hA : Continuous (fun q : UnitInterval × X => A q.1 q.2))
    (hB : Continuous (fun q : UnitInterval × X => B q.1 q.2))
    (hAB : ∀ x, A timeOne x = B timeZero x)
    (eA : ∀ t d x y, rel d x y → A t y = act d (A t x))
    (eB : ∀ t d x y, rel d x y → B t y = act d (B t x)) :
    ∃ F : UnitInterval → X → G,
      Continuous (fun q : UnitInterval × X => F q.1 q.2) ∧
      (∀ x, F timeZero x = A timeZero x ∧ F timeOne x = B timeOne x) ∧
      ∀ t d x y, rel d x y → F t y = act d (F t x) := by
  let F (t : UnitInterval) (x : X) :=
    if (t : ℝ) ≤ 1 / 2 then A (leftSpeed t) x else B (rightSpeed t) x
  refine ⟨F, ?_, ?_, ?_⟩
  · apply Continuous.if_le
      (hA.comp ((continuous_leftSpeed.comp continuous_fst).prodMk continuous_snd))
      (hB.comp ((continuous_rightSpeed.comp continuous_fst).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const
    intro q hq
    change (q.1 : ℝ) = 1 / 2 at hq
    have hl : leftSpeed q.1 = timeOne := by
      apply Subtype.ext
      change min (2 * (q.1 : ℝ)) 1 = 1
      rw [hq]
      norm_num
    have hr : rightSpeed q.1 = timeZero := by
      apply Subtype.ext
      change max (2 * (q.1 : ℝ) - 1) 0 = 0
      rw [hq]
      norm_num
    change A (leftSpeed q.1) q.2 = B (rightSpeed q.1) q.2
    rw [hl, hr]
    exact hAB q.2
  · intro x
    have h0 : leftSpeed timeZero = timeZero := by
      apply Subtype.ext
      norm_num [leftSpeed, timeZero]
    have h1 : rightSpeed timeOne = timeOne := by
      apply Subtype.ext
      norm_num [rightSpeed, timeOne]
    change (if (timeZero : ℝ) ≤ 1/2 then _ else _) = _ ∧
      (if (timeOne : ℝ) ≤ 1/2 then _ else _) = _
    have hz : (timeZero : ℝ) ≤ 1 / 2 := by norm_num [timeZero]
    have ho : ¬((timeOne : ℝ) ≤ 1 / 2) := by norm_num [timeOne]
    rw [ite_eq_left hz, ite_eq_right ho, h0, h1]
    exact ⟨rfl, rfl⟩
  · intro t d x y h
    unfold F
    split_ifs
    · exact eA _ d x y h
    · exact eB _ d x y h

private def conjugate (D P : SU2) : SU2 := D * P * D⁻¹

private theorem conjugate_mul (D P Q : SU2) :
    conjugate D (P * Q) = conjugate D P * conjugate D Q := by
  unfold conjugate
  group

private theorem conjugate_inv (D P : SU2) :
    conjugate D P⁻¹ = (conjugate D P)⁻¹ := by
  unfold conjugate
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
  group

private theorem conjugate_eq_of_commute {D P : SU2} (h : D * P = P * D) :
    conjugate D P = P := by
  rw [conjugate, h, mul_assoc, mul_inv_cancel, mul_one]

private theorem commute_of_conjugate_eq {D P : SU2} (h : conjugate D P = P) :
    D * P = P * D := by
  have hm := congrArg (fun A : SU2 => A * D) h
  simpa only [conjugate, mul_assoc, inv_mul_cancel, mul_one] using hm

private theorem diagonal_lifts_commute (c z : Circle) :
    circleDiagonalHom c * circleDiagonalHom z = circleDiagonalHom z * circleDiagonalHom c := by
  rw [← map_mul, ← map_mul, mul_comm c z]

private theorem normalized_blend_ends (P Q : SU2) :
    rowUnit (blend P Q (timeZero : ℝ)) = P ∧ rowUnit (blend P Q (timeOne : ℝ)) = Q := by
  constructor
  · simpa only [timeZero, blend, sub_zero, one_smul, zero_smul, add_zero] using rowUnit_unit P
  · simpa only [timeOne, blend, sub_self, zero_smul, one_smul, zero_add] using rowUnit_unit Q

private theorem fixed_blend_path {D : Type*} (tau : D → SU2) (P Q : SU2)
    (hne : (Q : Matrix2) ≠ -(P : Matrix2))
    (hP : ∀ d, conjugate (tau d) P = P) (hQ : ∀ d, conjugate (tau d) Q = Q) :
    ∃ F : UnitInterval → SU2, Continuous F ∧ F timeZero = P ∧ F timeOne = Q ∧
      ∀ t d, conjugate (tau d) (F t) = F t := by
  let F (t : UnitInterval) := rowUnit (blend P Q (t : ℝ))
  refine ⟨F, ?_, (normalized_blend_ends P Q).1, (normalized_blend_ends P Q).2, ?_⟩
  · apply rowUnit_continuous_of_pos
    · exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    · exact fun t => blend_row_pos_of_nonantipodal P Q t t.property hne
  · intro t d
    let G := blend P Q (t : ℝ)
    let A := (tau d : Matrix2)
    let B := ((tau d)⁻¹ : SU2).val
    have hp : A * (P : Matrix2) * B = (P : Matrix2) := congrArg Subtype.val (hP d)
    have hq : A * (Q : Matrix2) * B = (Q : Matrix2) := congrArg Subtype.val (hQ d)
    have hg : A * G * B = G := by
      simp only [G, blend, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hp, hq]
    apply Subtype.ext
    change A * (rowUnit G : Matrix2) * B = (rowUnit G : Matrix2)
    have hf : (rowUnit G : Matrix2) = (Real.sqrt (rowEnergy G))⁻¹ • G := by
      rw [rowUnit_coe_formula _ (blend_row_pos_of_nonantipodal P Q t t.property hne),
        ← quaternion_read_eq]
      exact congrArg (fun M : Matrix2 => (Real.sqrt (rowEnergy G))⁻¹ • M)
        (blend_quaternion P Q t)
    rw [hf, Matrix.mul_smul, Matrix.smul_mul, hg]

open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (actualFiniteDeckLift)

private theorem center_path (ν ell : ℕ) [NeZero ν] (P : SU2)
    (hP : ∀ d, conjugate (actualFiniteDeckLift ν ell d) P = P) :
    ∃ F : UnitInterval → SU2, Continuous F ∧ F timeZero = 1 ∧ F timeOne = P ∧
      ∀ t d, conjugate (actualFiniteDeckLift ν ell d) (F t) = F t := by
  let tau := actualFiniteDeckLift ν ell
  have hOne (d) : conjugate (tau d) 1 = 1 := by simp [conjugate]
  by_cases hp : (P : Matrix2) = -(1 : Matrix2)
  · let iCircle : Circle := ⟨Complex.I, by
      change dist Complex.I 0 = 1
      rw [dist_zero_right, Complex.norm_I]⟩
    let M := circleDiagonalHom iCircle
    have hM0 : (M : Matrix2) 0 0 = Complex.I := by
      change (circleDiagonalHom iCircle : Matrix2) 0 0 = Complex.I
      rw [diagonal_formula]
      rfl
    have hMne : (M : Matrix2) ≠ -(1 : Matrix2) := by
      intro hm
      have := congrArg (fun A : Matrix2 => Complex.im (A 0 0)) hm
      simp [hM0] at this
    have hpM : (P : Matrix2) ≠ -(M : Matrix2) := by
      intro hm
      have h := congrArg (fun A : Matrix2 => Complex.im (A 0 0)) (hp.symm.trans hm)
      simp [hM0] at h
    have hM (d) : conjugate (tau d) M = M := by
      apply conjugate_eq_of_commute
      exact diagonal_lifts_commute _ _
    obtain ⟨A, hA, a0, a1, eA⟩ := fixed_blend_path tau 1 M hMne hOne hM
    obtain ⟨B, hB, b0, b1, eB⟩ := fixed_blend_path tau M P hpM hM hP
    obtain ⟨F, hF, h01, hEq⟩ := splice_equivariant
      (fun (_ : DeckGroup ν) (_ _ : Unit) => True) (conjugate ∘ tau)
      (fun t _ => A t) (fun t _ => B t) (hA.comp continuous_fst) (hB.comp continuous_fst)
      (fun _ => a1.trans b0.symm) (fun t d _ _ _ => (eA t d).symm)
      (fun t d _ _ _ => (eB t d).symm)
    exact ⟨fun t => F t Unit.unit, hF.comp (continuous_id.prodMk continuous_const),
      (h01 Unit.unit).1.trans a0, (h01 Unit.unit).2.trans b1,
      fun t d => (hEq t d Unit.unit Unit.unit trivial).symm⟩
  · exact fixed_blend_path tau 1 P hp hOne hP


private theorem continuous_su2_mul {X : Type*} [TopologicalSpace X]
    {P Q : X → SU2} (hP : Continuous P) (hQ : Continuous Q) :
    Continuous (fun x => P x * Q x) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun x => (P x : Matrix2) * (Q x : Matrix2))
  exact (continuous_subtype_val.comp hP).matrix_mul (continuous_subtype_val.comp hQ)

private theorem continuous_su2_inv {X : Type*} [TopologicalSpace X]
    {P : X → SU2} (hP : Continuous P) : Continuous (fun x => (P x)⁻¹) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun x => (P x : Matrix2)ᴴ)
  apply continuous_matrix
  intro i j
  have hF : Continuous (fun x => (P x : Matrix2)) := continuous_subtype_val.comp hP
  have hrow : Continuous (fun M : Matrix2 => M j) := continuous_apply j
  exact Complex.continuous_conj.comp ((continuous_apply i).comp (hrow.comp hF))

private def inverseBlend {X : Type*} (P Q : X → SU2) (t : UnitInterval) (x : X) : SU2 :=
  (rowUnit (blend (P x) (Q x) (t : ℝ)))⁻¹

private theorem continuous_inverseBlend {X : Type*} [TopologicalSpace X]
    (P Q : X → SU2) (hP : Continuous P) (hQ : Continuous Q)
    (close : ∀ x, ‖(P x : Matrix2) - (Q x : Matrix2)‖ < 1) :
    Continuous (fun q : UnitInterval × X => inverseBlend P Q q.1 q.2) := by
  let p (q : UnitInterval × X) := P q.2
  let q (z : UnitInterval × X) := Q z.2
  let u (z : UnitInterval × X) := (z.1 : ℝ)
  have hu : Continuous u := continuous_subtype_val.comp continuous_fst
  exact continuous_su2_inv
    (normalized_family p q u (hP.comp continuous_snd) (hQ.comp continuous_snd)
      hu (fun z => z.1.property) (fun z => close z.2))

set_option maxHeartbeats 850000 in
theorem the_actual_late_comparison_products_preserve_their_same_inverse_clutch : ExpectedActualType4 := by
  intro ν ell _ O tau r W hr hr1 hW hWdeck J L prod cUp hJ hJdeck hUniform
  let rel (d : DeckGroup ν) (x y : UnitSphere) := y.1 = O d x.1
  let act (d : DeckGroup ν) := conjugate (tau d)
  let radial (k : ℕ) (t : UnitInterval) (x : UnitSphere) := W k (((t : ℝ) * r) • x.1)
  have hRad := the_actual_continuous_whole_ball_gauge_contracts_its_same_sphere_trace
    ν ell O r W hr hr1 hW hWdeck
  have hRadC (k) : Continuous (fun q : UnitInterval × UnitSphere => radial k q.1 q.2) :=
    (hRad k).1
  have hRad0 (k) (x : UnitSphere) : radial k timeZero x = W k 0 := ((hRad k).2.1 x).1
  have hRad1 (k) (x : UnitSphere) : radial k timeOne x = W k (r • x.1) := ((hRad k).2.1 x).2
  have hRadEq (k t d x y) (h : rel d x y) : radial k t y = act d (radial k t x) :=
    (hRad k).2.2 t d x y h
  have hProdCont (k) : Continuous (prod k) := by
    apply continuous_su2_mul _ (hJ k)
    have h := (hRadC k).comp (continuous_const.prodMk continuous_id :
      Continuous (fun x : UnitSphere => (timeOne, x)))
    simpa only [Function.comp_def, hRad1] using h
  have hProdEq (k d x y) (h : rel d x y) : prod k y = act d (prod k x) := by
    change W k (r • y.1) * J k y = conjugate (tau d) (W k (r • x.1) * J k x)
    have hw := hRadEq k timeOne d x y h
    rw [hRad1, hRad1] at hw
    rw [hw, hJdeck k d x y h, conjugate_mul]
    rfl
  let p (k : ℕ) (x : UnitSphere) : Fin 2 → Fin 2 → ℂ := (prod k x : Matrix2)
  let q (x : UnitSphere) : Fin 2 → Fin 2 → ℂ := (L x : Matrix2)
  have hPi : TendstoUniformly p q atTop := hUniform
  have hLC : Continuous L :=
    continuous_induced_rng.mpr (hUniform.continuous ((Eventually.of_forall fun k =>
      continuous_subtype_val.comp (hProdCont k)).frequently))
  have hLE (d x y) (h : rel d x y) : L y = act d (L x) := by
    let C := OriginalCompactGaugeLimitKeepsItsActualDeckAction.matrixConjugate (tau d)
    have hC : Continuous C :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    have ht := (hC.tendsto (L x : Matrix2)).comp (hUniform.tendsto_at x)
    have hk (k : ℕ) : C (prod k x : Matrix2) = (prod k y : Matrix2) :=
      congrArg Subtype.val (hProdEq k d x y h).symm
    have hm : Tendsto (fun k => (prod k y : Matrix2)) atTop (𝓝 (C (L x))) := by
      simpa only [Function.comp_def, hk] using ht
    apply Subtype.ext
    exact tendsto_nhds_unique (hUniform.tendsto_at y) hm
  refine ⟨hRad, hLC, hLE, ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp hPi 1 zero_lt_one] with k hk
  have close (x : UnitSphere) : ‖(prod k x : Matrix2) - (L x : Matrix2)‖ < 1 := by
    have hx := hk x
    rw [dist_eq_norm, norm_sub_rev] at hx
    exact hx
  have hCenter (d) : act d (W k 0) = W k 0 := by
    have h := hWdeck k d 0 (Metric.mem_closedBall_self zero_le_one)
    rw [map_zero] at h
    exact h.symm
  obtain ⟨F, hF, f0, f1, fEq⟩ := center_path ν ell (W k 0) hCenter
  obtain ⟨R, hR, rEnds, rEq⟩ := splice_equivariant rel act (fun t _ => F t) (radial k)
    (hF.comp continuous_fst) (hRadC k) (fun x => f1.trans (hRad0 k x).symm)
    (fun t d _ _ _ => (fEq t d).symm) (hRadEq k)
  let A (t : UnitInterval) (x : UnitSphere) := (R t x * J k x)⁻¹
  have hAC : Continuous (fun q : UnitInterval × UnitSphere => A q.1 q.2) :=
    continuous_su2_inv (continuous_su2_mul hR ((hJ k).comp continuous_snd))
  have a0 (x : UnitSphere) : A timeZero x = (J k x)⁻¹ := by
    simp only [A, (rEnds x).1, f0, one_mul]
  have a1 (x : UnitSphere) : A timeOne x = (prod k x)⁻¹ := by
    change (R timeOne x * J k x)⁻¹ = (W k (r • x.1) * J k x)⁻¹
    rw [(rEnds x).2, hRad1]
  have aEq (t d x y) (h : rel d x y) : A t y = act d (A t x) := by
    change (R t y * J k y)⁻¹ = conjugate (tau d) ((R t x * J k x)⁻¹)
    rw [rEq t d x y h, hJdeck k d x y h, conjugate_inv, conjugate_mul]
    rfl
  let B := inverseBlend (prod k) L
  have hBC := continuous_inverseBlend (prod k) L (hProdCont k) hLC close
  have b0 (x : UnitSphere) : B timeZero x = (prod k x)⁻¹ :=
    congrArg (fun U : SU2 => U⁻¹) (normalized_blend_ends (prod k x) (L x)).1
  have b1 (x : UnitSphere) : B timeOne x = cUp x :=
    congrArg (fun U : SU2 => U⁻¹) (normalized_blend_ends (prod k x) (L x)).2
  have bEq (t d x y) (h : rel d x y) : B t y = act d (B t x) := by
    let c := (KnotHolonomy.FullContracts20261013.ASDAdjoint.deckCircle ν
      (Int.ofNat (Multiplicative.toAdd d).val) ^ ell)⁻¹
    have hp : act d (prod k x) = prod k y := (hProdEq k d x y h).symm
    have hl : act d (L x) = L y := (hLE d x y h).symm
    have hc : ‖(act d (prod k x) : Matrix2) - (act d (L x) : Matrix2)‖ < 1 := by
      rw [hp, hl]
      exact close y
    have he : rowUnit (blend (act d (prod k x)) (act d (L x)) t) =
        act d (rowUnit (blend (prod k x) (L x) t)) :=
      normalized_blend_commutes_with_actual_diagonal_conjugation c
        (prod k x) (L x) t t.property (close x) hc
    have he' : rowUnit (blend (prod k y) (L y) t) =
        act d (rowUnit (blend (prod k x) (L x) t)) := by
      simpa only [hp, hl] using he
    calc
      B t y = (act d (rowUnit (blend (prod k x) (L x) t)))⁻¹ :=
        congrArg (fun U : SU2 => U⁻¹) he'
      _ = act d (B t x) := (conjugate_inv (tau d) _).symm
  obtain ⟨H, hH, hEnds, hEq⟩ := splice_equivariant rel act A B hAC hBC
    (fun x => (a1 x).trans (b0 x).symm) aEq bEq
  refine ⟨H, hH, fun x => ⟨(hEnds x).1.trans (a0 x), (hEnds x).2.trans (b1 x)⟩, hEq, ?_⟩
  intro hEll hν t x _ hFix
  apply the_actual_original_nonscalar_deck_has_its_ordered_diagonal_centralizer ν ell (H t x) hEll hν
  intro d
  exact commute_of_conjugate_eq (hEq t d x x (hFix d).symm).symm

theorem the_actual_ordered_inverse_clutch_keeps_its_same_integer_angle_endpoint : ExpectedActualType5 :=
  ordered_angle_contract_from_fixed_axis_clutch the_actual_late_comparison_products_preserve_their_same_inverse_clutch


end KnotHolonomy.ProofExecution20261113.OriginalOrderedClutchKeepsItsSameEquivariantHomotopyAndWinding

#print axioms KnotHolonomy.ProofExecution20261113.OriginalOrderedClutchKeepsItsSameEquivariantHomotopyAndWinding.the_actual_ordered_axis_circle_embeds_in_its_same_three_sphere
#print axioms KnotHolonomy.ProofExecution20261113.OriginalOrderedClutchKeepsItsSameEquivariantHomotopyAndWinding.the_actual_nearby_unitary_pair_has_its_normalized_linear_interval
#print axioms KnotHolonomy.ProofExecution20261113.OriginalOrderedClutchKeepsItsSameEquivariantHomotopyAndWinding.the_actual_original_nonscalar_deck_has_its_ordered_diagonal_centralizer
#print axioms KnotHolonomy.ProofExecution20261113.OriginalOrderedClutchKeepsItsSameEquivariantHomotopyAndWinding.the_actual_continuous_whole_ball_gauge_contracts_its_same_sphere_trace
#print axioms KnotHolonomy.ProofExecution20261113.OriginalOrderedClutchKeepsItsSameEquivariantHomotopyAndWinding.the_actual_late_comparison_products_preserve_their_same_inverse_clutch
#print axioms KnotHolonomy.ProofExecution20261113.OriginalOrderedClutchKeepsItsSameEquivariantHomotopyAndWinding.the_actual_ordered_inverse_clutch_keeps_its_same_integer_angle_endpoint
