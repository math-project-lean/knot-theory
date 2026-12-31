import KnotHolonomy.ProofExecution20261113.OriginalEndConeHasItsActualFiniteRegularAndAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalEndWeakAxisKernelHasItsActualPhysicalLocalPrimitive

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEndWeakAxisKernelCoversItsActualSingularPoints

set_option linter.unusedVariables false in
def ExpectedWholeB2439 : Prop :=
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
      ∀ (R₁ : ℝ), 0 < R₁ → R₁ ≤ innerRadius K →
        ∀ s : Circle, ∃ c : Circle,
        let A := tubeArclengthSpatialChart K c
        let W := tubeArclengthSpatialRegion K c R₁
        let O := OriginalEndConeHasItsActualFiniteRegularAndAxisCover.axisCoordinateRegion K (R₁ / 2) c
        let ν := (volume : Measure L).restrict O
        let Φ₁ := fun z : L => tubeMap K (tubeSourceCover n (A.symm z))
        IsOpen O ∧ IsCompact (closure O) ∧ closure O ⊆ W ∧
        ∃ a ∈ O, A.symm a = (s, 0) ∧ Φ₁ a = K s ∧
          ∃ (r : ℝ) (prim : S3 → ℝ)
            (off : ∀ z ∈ O, (A.symm z).2 ≠ 0 → Φ₁ z ∉ range K) (u : Lp L 2 ν),
            0 < r ∧ Metric.closedBall a r ⊆ O ∧
            let B := Metric.ball a r
            let V := Φ₁ '' B
            IsOpen V ∧ K s ∈ V ∧ ContinuousOn prim V ∧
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


open OriginalEndConeHasItsActualFiniteRegularAndAxisCover
  (smallerArc axisCoordinateRegion the_same_original_end_cone_has_its_actual_finite_regular_and_axis_cover)
open OriginalEndWeakAxisKernelHasItsActualPhysicalLocalPrimitive
  (the_original_end_weak_axis_kernel_has_its_actual_physical_local_primitive)

/-- Every actual singular point lies in a buffered chart carrying the same weak local primitive. -/
theorem the_original_end_weak_axis_kernel_covers_its_actual_singular_points : ExpectedWholeB2439 := by
  intro K n hnPos hn P μ g e Dref L V H H₁ WGraph E F T Φ R liftOnAxis readZero readJet Core
    graph X value jet curl div basis x hKernel R₁ hR hInner s
  obtain ⟨centers, _, _, hCircle, hGeometry, _⟩ :=
    the_same_original_end_cone_has_its_actual_finite_regular_and_axis_cover K n hnPos hn R₁ hR hInner
  have hs : s ∈ ⋃ c ∈ centers, smallerArc c := by
    rw [hCircle]
    exact mem_univ s
  obtain ⟨c, hc, hArc⟩ := mem_iUnion₂.mp hs
  obtain ⟨hArcClosure, _, _, _, _, hOpen, hCompact, hClosure, _⟩ := hGeometry c hc
  refine ⟨c, ?_⟩
  intro A W O ν Φ₁
  let a : L := A (s, (0 : E2))
  have hSource : (s, (0 : E2)) ∈ A.source := by
    change (s, (0 : E2)) ∈ (tubeArclengthSpatialChart K c).source
    rw [tubeArclengthSpatialChart_source]
    exact hArcClosure (subset_closure hArc)
  have hInverse : A.symm a = (s, 0) := A.left_inv hSource
  have hTarget : (arclengthSpatialCoordinates.symm a).1 ∈ (tubeArclengthChart K c).target := by
    have ht := A.map_source hSource
    change a ∈ (tubeArclengthSpatialChart K c).target at ht
    rw [tubeArclengthSpatialChart_target] at ht
    exact ht
  have hNormal : (arclengthSpatialCoordinates.symm a).2 ∈ Metric.ball (0 : E2) (R₁ / 2) := by
    change (A.symm a).2 ∈ Metric.ball (0 : E2) (R₁ / 2)
    rw [hInverse]
    exact Metric.mem_ball_self (half_pos hR)
  have ha : a ∈ O := by
    change a ∈ axisCoordinateRegion K (R₁ / 2) c
    refine ⟨⟨hTarget, hNormal⟩, ?_⟩
    change (A.symm a).1 ∈ smallerArc c
    rw [hInverse]
    exact hArc
  have hCoverZero : tubeSourceCover n (s, (0 : E2)) = (s, 0) := by
    refine Prod.ext rfl (norm_eq_zero.mp ?_)
    change ‖NormalCone.coverMap n (0 : E2)‖ = 0
    rw [NormalCone.coverMap_norm, norm_zero]
  have hCenter : Φ₁ a = K s := by
    change tubeMap K (tubeSourceCover n (A.symm a)) = K s
    rw [hInverse, hCoverZero, tubeMap_zero]
  have hAxis : (A.symm a).2 = 0 := congrArg Prod.snd hInverse
  obtain ⟨r, prim, off, u, hr, hBall, hVOpen, haV, hPrim, hRead, hWeak⟩ :=
    the_original_end_weak_axis_kernel_has_its_actual_physical_local_primitive
      K n hnPos hn x hKernel c R₁ hR hInner hOpen hCompact hClosure a ha hAxis
  have hsV : K s ∈ Φ₁ '' Metric.ball a r := hCenter ▸ haV
  exact ⟨hOpen, hCompact, hClosure, a, ha, hInverse, hCenter,
    r, prim, off, u, hr, hBall, hVOpen, hsV, hPrim, hRead, hWeak⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndWeakAxisKernelCoversItsActualSingularPoints
