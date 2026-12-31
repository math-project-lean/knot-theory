import KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarKernelLiftsItsActualWeakAxisRows
import KnotHolonomy.ProofExecution20261113.SpatialWeakHarmonicRowsHaveTheirActualLocalPrimitive
import KnotHolonomy.ProofExecution20261113.SpatialWeakPrimitivesKeepTheirActualCenteredIsometries
import KnotHolonomy.ProofExecution20261113.OriginalWeakAxisValuesKeepTheirActualDeckCovariance
import KnotHolonomy.ProofExecution20261113.OriginalAxisBallDeckInvariantValuesDescendToTheirActualTube

noncomputable section

open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators Matrix InnerProductSpace Classical
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration ReferenceConnection

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalEndWeakAxisKernelHasItsActualPhysicalLocalPrimitive

set_option linter.unusedVariables false in
def ExpectedWholeB2429 : Prop :=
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
    let value := fun (x : X) => (WithLp.ofLp x.val).1
    let jet := fun (x : X) => (WithLp.ofLp x.val).2
    let curl := fun (v : V) =>
      (![v (1,2) - v (2,1), v (2,0) - v (0,2), v (0,1) - v (1,0)] : Fin 3 → ℝ)
    let div := fun (v : V) => -(∑ i : Fin 3, v (i,i))
    let basis := EuclideanSpace.basisFun (Fin 3) ℝ
    ∀ x : X, (∀ᵐ q ∂μ, (∀ i : Fin 3, curl (jet x q) i = 0) ∧ div (jet x q) = 0) →
      ∀ (c : Circle) (R₁ : ℝ), 0 < R₁ → R₁ ≤ innerRadius K →
        let A := tubeArclengthSpatialChart K c
        let W := tubeArclengthSpatialRegion K c R₁
        let O := OriginalEndConeHasItsActualFiniteRegularAndAxisCover.axisCoordinateRegion K (R₁ / 2) c
        let ν := (volume : Measure L).restrict O
        let Φ₁ := fun z : L => tubeMap K (tubeSourceCover n (A.symm z))
        IsOpen O → IsCompact (closure O) → closure O ⊆ W →
        ∀ a ∈ O, (A.symm a).2 = 0 →
          ∃ (r : ℝ) (prim : S3 → ℝ)
            (off : ∀ z ∈ O, (A.symm z).2 ≠ 0 → Φ₁ z ∉ range K) (u : Lp L 2 ν),
            0 < r ∧ Metric.closedBall a r ⊆ O ∧
            let B := Metric.ball a r
            let V := Φ₁ '' B
            IsOpen V ∧ Φ₁ a ∈ V ∧ ContinuousOn prim V ∧
            (∀ᵐ z ∂ν, ∀ (hz : z ∈ O) (hnz : (A.symm z).2 ≠ 0),
              let q : P := ⟨Φ₁ z,off z hz hnz⟩
              let J := (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse.comp
                ((mfderiv 𝓘(ℝ,L) (𝓡 3) Φ₁ z).comp
                  (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
              ∀ i : Fin 3, u z i =
                ∑ j : Fin 3, value x q j * g.tensor q (J (basis i)) (e q j)) ∧
            ∀ φ : L → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
              ∀ i : Fin 3,
                Integrable (fun z => prim (Φ₁ z) * fderiv ℝ φ z (basis i)) ν ∧
                Integrable (fun z => u z i * φ z) ν ∧
                (∫ z, prim (Φ₁ z) * fderiv ℝ φ z (basis i) ∂ν) =
                  -(∫ z, u z i * φ z ∂ν)

open OriginalEndClosedScalarKernelLiftsItsActualWeakAxisRows (the_original_end_closed_scalar_kernel_lifts_its_actual_weak_axis_rows)
open SpatialWeakHarmonicRowsHaveTheirActualLocalPrimitive (the_same_spatial_weak_harmonic_rows_have_their_actual_local_primitive)
open SpatialWeakPrimitivesKeepTheirActualCenteredIsometries (the_spatial_weak_primitives_keep_their_actual_centered_isometries)
open OriginalWeakAxisValuesKeepTheirActualDeckCovariance (original_weak_axis_values_keep_their_actual_deck_covariance)
open OriginalAxisBallDeckInvariantValuesDescendToTheirActualTube (the_same_original_axis_ball_deck_invariant_values_descend_to_their_actual_tube)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem descended_test_product {a : E3} {r : ℝ} {Φ : E3 → S3}
    {f : E3 → ℝ} {prim : S3 → ℝ}
    (hEq : ∀ z ∈ Metric.closedBall a r, prim (Φ z) = f z)
    {φ : E3 → ℝ} (hφ : tsupport φ ⊆ Metric.ball a r) (w : E3) :
    (fun z => prim (Φ z) * fderiv ℝ φ z w) = fun z => f z * fderiv ℝ φ z w := by
  funext z
  by_cases hz : z ∈ Metric.closedBall a r
  · rw [hEq z hz]
  · have hSupp : tsupport (fun y => fderiv ℝ φ y w) ⊆ Metric.closedBall a r :=
      (tsupport_fderiv_apply_subset ℝ w).trans (hφ.trans Metric.ball_subset_closedBall)
    have hd : fderiv ℝ φ z w = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y w) (fun h => hz (hSupp h))
    simp only [hd, mul_zero]

set_option maxHeartbeats 9000000 in
theorem the_original_end_weak_axis_kernel_has_its_actual_physical_local_primitive :
    ExpectedWholeB2429 := by
  intro K n hnPos hn P μ g e Dref L V H H₁ WGraph E F T Φ R liftOnAxis readZero readJet Core
    graph X value jet curl div basis x hKernel c R₁ hR hInner A W O ν Φ₁ hO hOC hOW a ha hAxis
  obtain ⟨off, u, hRead, hRows⟩ :=
    the_original_end_closed_scalar_kernel_lifts_its_actual_weak_axis_rows
      K n hnPos hn x hKernel c R₁ hR hInner hO hOC hOW
  obtain ⟨b, f, hb, hBO, hf, _, hfWeak⟩ :=
    the_same_spatial_weak_harmonic_rows_have_their_actual_local_primitive
      O hO hOC u hRows a ha
  obtain ⟨deck, hDeck, _, _, hFixed, hCov⟩ :=
    original_weak_axis_values_keep_their_actual_deck_covariance K n hnPos hn c R₁ hR hInner hO hOW
  obtain ⟨_, _, hInv⟩ :=
    the_spatial_weak_primitives_keep_their_actual_centered_isometries O a b hb hBO u f hf hfWeak
  let Half := Metric.ball a (b / 2)
  let r := b / 4
  let B := Metric.ball a r
  let C := Metric.closedBall a r
  have hr : 0 < r := div_pos hb (by norm_num)
  have hCHalf : C ⊆ Half := Metric.closedBall_subset_ball (by dsimp [r]; linarith)
  have hHalfLarge : Half ⊆ Metric.ball a b := Metric.ball_subset_ball (by linarith)
  have hHalfO : Half ⊆ O := hHalfLarge.trans (Metric.ball_subset_closedBall.trans hBO)
  have hCO : C ⊆ O := hCHalf.trans hHalfO
  have hCW : C ⊆ W := hCO.trans (subset_closure.trans hOW)
  have hInvC (d : CompatibleCover.deckSubgroup n) (z : L) (hz : z ∈ C) :
      f (deck d z) = f z := by
    have hCovOnHalf : ∀ᵐ y ∂((volume : Measure L).restrict Half), ∀ w : L,
        (∑ i : Fin 3, u (deck d y) i * (deck d w) i) = ∑ i : Fin 3, u y i * w i :=
      ae_mono (Measure.restrict_mono hHalfO le_rfl) (hCov off (value x) u hRead d)
    exact hInv (deck d) (hFixed d a hAxis) hCovOnHalf z (hCHalf hz)
  obtain ⟨⟨_, _, hOpen, hCenter⟩, hDescend⟩ :=
    the_same_original_axis_ball_deck_invariant_values_descend_to_their_actual_tube
      K n hnPos.ne' c R₁ hR hInner a r hr hAxis hCW
  obtain ⟨prim, hPrim, hPrimEq⟩ :=
    hDescend deck hDeck f (hf.mono (hCHalf.trans hHalfLarge)) hInvC
  have hPrimOpen : ContinuousOn prim (Φ₁ '' B) :=
    hPrim.mono (image_mono Metric.ball_subset_closedBall)
  refine ⟨r, prim, off, u, hr, hCO, hOpen, hCenter, hPrimOpen, hRead, ?_⟩
  intro φ hφ hφK hφB i
  have hB : B ⊆ Metric.ball a b := Metric.ball_subset_closedBall.trans (hCHalf.trans hHalfLarge)
  obtain ⟨hLeft, hRight, hEq⟩ := hfWeak φ hφ hφK (hφB.trans hB) i
  have hProd := descended_test_product hPrimEq hφB (basis i)
  have hProdAe : (fun z => prim (Φ₁ z) * fderiv ℝ φ z (basis i)) =ᵐ[ν]
      fun z => f z * fderiv ℝ φ z (basis i) := Filter.Eventually.of_forall (congrFun hProd)
  exact ⟨hLeft.congr hProdAe.symm, hRight, (integral_congr_ae hProdAe).trans hEq⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndWeakAxisKernelHasItsActualPhysicalLocalPrimitive
