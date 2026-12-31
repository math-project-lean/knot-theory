import KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarOneFormHasItsActualGlobalPrimitive
import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphCutoffEnergyUsesItsActualTrace
import KnotHolonomy.FullContracts20261013.BoundaryConeMetric

noncomputable section

open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualSpatialRows

def ExpectedWholeB2343 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n →
    ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let L := EuclideanSpace ℝ (Fin 3)
    let V := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let H := Lp L 2 μ
    let H₁ := Lp V 2 μ
    let W := H × Lp ℝ 2 μ
    let E := ℝ × E2
    let F := ∀ q : P, TangentSpace (𝓡 3) q →L[ℝ] ℝ
    let T := fun (a : F) (q : P) =>
      ContinuousMultilinearMap.ofSubsingleton ℝ
        (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
    let Φ := fun (s : Circle) (x : E) =>
      tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
    let R := fun (c : CompatibleCover.deckSubgroup n) (x : E) =>
      (x.1, CompatibleCover.normalRotation c.val x.2)
    let liftOnAxis := fun (a : F) =>
      ∀ s : Circle,
        ∃ r : ℝ, 0 < r ∧ r ≤ tubeRadius K ∧
          let U : Set E := Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) r
          ∃ α : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ α U ∧
            (∀ c x, x ∈ U → ∀ v : E, α (R c x) (R c v) = α x v) ∧
            ∀ x ∈ U, x.2 ≠ 0 →
              ∃ hx : Φ s x ∉ range K, ∀ v : E,
                let q : P := ⟨Φ s x,hx⟩
                α x v = a q
                  ((mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse
                    (mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x
                      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))
    let readZero := fun (a : F) (q : P) => (WithLp.toLp 2 (fun i => a q (e q i)) : L)
    let readJet := fun (a : F) (q : P) =>
      (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        CovariantSobolev.jetAt ℝ g Dref (T a) 1 q ![e q ij.1,e q ij.2]) : V)
    let Core := {a : F // CovariantSobolev.SmoothTensor ℝ (T a) ∧ liftOnAxis a ∧
      MemLp (readZero a) 2 μ ∧ MemLp (readJet a) 2 μ}
    let graph := fun a : Core => (WithLp.toLp 2
      (a.property.2.2.1.toLp (readZero a.val), a.property.2.2.2.toLp (readJet a.val)) :
        WithLp 2 (H × H₁))
    let X := (Submodule.span ℝ (range graph)).topologicalClosure
    let A := fun (x : X) => (WithLp.ofLp x.val).2
    let curl := fun (v : V) => (![
      v (1,2) - v (2,1), v (2,0) - v (0,2), v (0,1) - v (1,0)] : Fin 3 → ℝ)
    let div := fun (v : V) => -(∑ i : Fin 3, v (i,i))
    ∃ Q : X →L[ℝ] WithLp 2 W,
      (∀ x : X, ∀ᵐ q ∂μ,
        (∀ i : Fin 3, (WithLp.ofLp (Q x)).1 q i = curl (A x q) i) ∧
          (WithLp.ofLp (Q x)).2 q = div (A x q)) ∧
      (∀ x : X, ‖Q x‖ ^ 2 ≤ 4 * ‖A x‖ ^ 2) ∧
      (∀ x : X, ‖Q x‖ ^ 2 = ∫ q, ‖(WithLp.ofLp (Q x)).1 q‖ ^ 2 +
        ((WithLp.ofLp (Q x)).2 q) ^ 2 ∂μ) ∧
      ∀ x : X, Q x = 0 ↔ ∀ᵐ q ∂μ, (∀ i : Fin 3, curl (A x q) i = 0) ∧ div (A x q) = 0

open private integral_norm_sq_eq_lp_norm_sq lp_norm_sq_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphCutoffEnergyUsesItsActualTrace

private abbrev SpatialJet := EuclideanSpace ℝ (Fin 3 × Fin 3)
private abbrev SpatialVector := EuclideanSpace ℝ (Fin 3)

private def curlCoefficients (v : SpatialJet) : Fin 3 → ℝ :=
  ![v (1,2) - v (2,1), v (2,0) - v (0,2), v (0,1) - v (1,0)]

private def divCoefficient (v : SpatialJet) : ℝ :=
  -(∑ i : Fin 3, v (i,i))

private def spatialCurl : SpatialJet →L[ℝ] SpatialVector :=
  let coordinate (ij : Fin 3 × Fin 3) : SpatialJet →L[ℝ] ℝ := EuclideanSpace.proj ij
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi
      (![coordinate (1,2) - coordinate (2,1), coordinate (2,0) - coordinate (0,2),
        coordinate (0,1) - coordinate (1,0)] : Fin 3 → SpatialJet →L[ℝ] ℝ))

private def spatialDiv : SpatialJet →L[ℝ] ℝ :=
  -∑ i : Fin 3, EuclideanSpace.proj (𝕜 := ℝ) (i,i)

private theorem spatialCurl_apply (v : SpatialJet) (i : Fin 3) :
    spatialCurl v i = curlCoefficients v i := by
  fin_cases i <;> rfl

private theorem spatialDiv_apply (v : SpatialJet) :
    spatialDiv v = divCoefficient v := by
  simp only [spatialDiv, divCoefficient, _root_.neg_apply, _root_.sum_apply]
  rfl

private theorem spatial_row_norm_sq_le (v : SpatialJet) :
    ‖spatialCurl v‖ ^ 2 + (spatialDiv v) ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
  have hCurl :
      (v (1,2) - v (2,1)) ^ 2 + (v (2,0) - v (0,2)) ^ 2 + (v (0,1) - v (1,0)) ^ 2 ≤
        2 * ((v (1,2)) ^ 2 + (v (2,1)) ^ 2 + (v (2,0)) ^ 2 +
          (v (0,2)) ^ 2 + (v (0,1)) ^ 2 + (v (1,0)) ^ 2) := by
    nlinarith only [sq_nonneg (v (1,2) + v (2,1)), sq_nonneg (v (2,0) + v (0,2)),
      sq_nonneg (v (0,1) + v (1,0))]
  have hDiv : (-(v (0,0) + v (1,1) + v (2,2))) ^ 2 ≤
      3 * ((v (0,0)) ^ 2 + (v (1,1)) ^ 2 + (v (2,2)) ^ 2) := by
    nlinarith only [sq_nonneg (v (0,0) - v (1,1)), sq_nonneg (v (0,0) - v (2,2)),
      sq_nonneg (v (1,1) - v (2,2))]
  simp only [EuclideanSpace.real_norm_sq_eq, spatialDiv_apply, divCoefficient]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, spatialCurl_apply]
  change (v (1,2) - v (2,1)) ^ 2 + (v (2,0) - v (0,2)) ^ 2 + (v (0,1) - v (1,0)) ^ 2 +
    (-(v (0,0) + v (1,1) + v (2,2))) ^ 2 ≤
    4 * (((v (0,0)) ^ 2 + (v (0,1)) ^ 2 + (v (0,2)) ^ 2) +
      ((v (1,0)) ^ 2 + (v (1,1)) ^ 2 + (v (1,2)) ^ 2) +
      ((v (2,0)) ^ 2 + (v (2,1)) ^ 2 + (v (2,2)) ^ 2))
  nlinarith only [hCurl, hDiv, sq_nonneg (v (0,0)), sq_nonneg (v (0,1)), sq_nonneg (v (0,2)),
    sq_nonneg (v (1,0)), sq_nonneg (v (1,1)), sq_nonneg (v (1,2)),
    sq_nonneg (v (2,0)), sq_nonneg (v (2,1)), sq_nonneg (v (2,2))]

/-- The continuous curl and divergence rows act on the very same measured jet.
Their representatives, energy and vanishing all use that jet's measure. -/
private theorem spatial_rows_on_l2
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X →L[ℝ] Lp SpatialJet 2 μ) :
    ∃ Q : X →L[ℝ] WithLp 2 (Lp SpatialVector 2 μ × Lp ℝ 2 μ),
      (∀ x : X, ∀ᵐ q ∂μ,
        (∀ i : Fin 3, (WithLp.ofLp (Q x)).1 q i = curlCoefficients (A x q) i) ∧
          (WithLp.ofLp (Q x)).2 q = divCoefficient (A x q)) ∧
      (∀ x : X, ‖Q x‖ ^ 2 ≤ 4 * ‖A x‖ ^ 2) ∧
      (∀ x : X, ‖Q x‖ ^ 2 = ∫ q, ‖(WithLp.ofLp (Q x)).1 q‖ ^ 2 +
        ((WithLp.ofLp (Q x)).2 q) ^ 2 ∂μ) ∧
      ∀ x : X, Q x = 0 ↔ ∀ᵐ q ∂μ,
        (∀ i : Fin 3, curlCoefficients (A x q) i = 0) ∧ divCoefficient (A x q) = 0 := by
  let C : X →L[ℝ] Lp SpatialVector 2 μ := (spatialCurl.compLpL 2 μ).comp A
  let D : X →L[ℝ] Lp ℝ 2 μ := (spatialDiv.compLpL 2 μ).comp A
  let Q : X →L[ℝ] WithLp 2 (Lp SpatialVector 2 μ × Lp ℝ 2 μ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp (C.prod D)
  have hPoint (x : X) : ∀ᵐ q ∂μ,
      C x q = spatialCurl (A x q) ∧ D x q = spatialDiv (A x q) := by
    filter_upwards [spatialCurl.coeFn_compLpL (A x), spatialDiv.coeFn_compLpL (A x)] with q hc hd
    exact ⟨hc, hd⟩
  have hRows (x : X) : ∀ᵐ q ∂μ, (∀ i : Fin 3, C x q i = curlCoefficients (A x q) i) ∧
      D x q = divCoefficient (A x q) := by
    filter_upwards [hPoint x] with q hq
    exact ⟨fun i => (congrArg (fun v : SpatialVector => v i) hq.1).trans (spatialCurl_apply _ i),
      hq.2.trans (spatialDiv_apply _)⟩
  have hDivIntegrable (x : X) : Integrable (fun q : P => (D x q) ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using lp_norm_sq_integrable (D x)
  have hDivIntegral (x : X) : (∫ q, (D x q) ^ 2 ∂μ) = ‖D x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using integral_norm_sq_eq_lp_norm_sq (D x)
  have hEnergy (x : X) :
      ‖Q x‖ ^ 2 = ∫ q, ‖C x q‖ ^ 2 + (D x q) ^ 2 ∂μ := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖C x‖ ^ 2 + ‖D x‖ ^ 2 = ∫ q, ‖C x q‖ ^ 2 + (D x q) ^ 2 ∂μ
    rw [integral_add (lp_norm_sq_integrable (C x)) (hDivIntegrable x),
      integral_norm_sq_eq_lp_norm_sq, hDivIntegral]
  refine ⟨Q, hRows, ?_, hEnergy, ?_⟩
  · intro x
    rw [hEnergy]
    calc
      _ ≤ ∫ q, 4 * ‖A x q‖ ^ 2 ∂μ := by
        refine integral_mono_ae ((lp_norm_sq_integrable (C x)).add (hDivIntegrable x))
          ((lp_norm_sq_integrable (A x)).const_mul 4) ?_
        filter_upwards [hPoint x] with q hq
        rw [hq.1, hq.2]
        exact spatial_row_norm_sq_le _
      _ = _ := by rw [integral_const_mul, integral_norm_sq_eq_lp_norm_sq]
  · intro x
    constructor
    · intro hx
      have hc : C x = 0 :=
        congrArg (fun p => (WithLp.ofLp p).1) hx
      have hd : D x = 0 :=
        congrArg (fun p => (WithLp.ofLp p).2) hx
      have hcAE : ∀ᵐ q ∂μ, C x q = 0 := by
        rw [hc]
        exact Lp.coeFn_zero SpatialVector 2 μ
      have hdAE : ∀ᵐ q ∂μ, D x q = 0 := by
        rw [hd]
        exact Lp.coeFn_zero ℝ 2 μ
      filter_upwards [hRows x, hcAE, hdAE] with q hq hC hD
      exact ⟨fun i => (hq.1 i).symm.trans
        (congrArg (fun v : SpatialVector => v i) hC), hq.2.symm.trans hD⟩
    · intro hx
      have hc : C x = 0 := by
        apply Lp.ext
        filter_upwards [hRows x, hx, Lp.coeFn_zero (E := SpatialVector) (p := 2) (μ := μ)]
          with q hq hZero hZeroLp
        change C x q = (0 : Lp SpatialVector 2 μ) q
        rw [hZeroLp]
        ext i
        exact (hq.1 i).trans (hZero.1 i)
      have hd : D x = 0 := by
        apply Lp.ext
        filter_upwards [hRows x, hx, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)]
          with q hq hZero hZeroLp
        change D x q = (0 : Lp ℝ 2 μ) q
        rw [hZeroLp]
        exact hq.2.trans hZero.2
      change WithLp.toLp 2 (C x, D x) = 0
      simp [hc, hd]

set_option maxHeartbeats 2500000 in
theorem the_same_original_end_scalar_one_form_graph_has_its_actual_spatial_rows :
    ExpectedWholeB2343 := by
  intro K n hn hnr P μ g e Dref L V H H₁ W E F T Φ R liftOnAxis readZero readJet Core graph X A curl div
  let projection : WithLp 2 (H × H₁) →L[ℝ] H₁ :=
    (ContinuousLinearMap.snd ℝ H H₁).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H H₁).toContinuousLinearMap
  let readFirstJet : X →L[ℝ] H₁ := projection.comp X.subtypeL
  exact spatial_rows_on_l2 μ readFirstJet

end KnotHolonomy.ProofExecution20261113.OriginalEndScalarOneFormGraphHasItsActualSpatialRows
