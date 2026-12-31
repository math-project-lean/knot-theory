import KnotHolonomy.ProofExecution20261113.OriginalEndWeakRegularKernelHasItsActualPhysicalLocalPrimitive
import KnotHolonomy.ProofExecution20261113.OriginalEndWeakAxisKernelCoversItsActualSingularPoints
import KnotHolonomy.ProofExecution20261113.OriginalEndAxisPrimitiveHasItsActualOffAxisChartReading
import KnotHolonomy.ProofExecution20261113.OriginalEndRegularPrimitiveHasItsActualOpenChartReading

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEndClosedKernelHasItsActualPhysicalPrimitiveCover

set_option linter.unusedVariables false in
def ExpectedWholeB2448 : Prop :=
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
        let D := fun (i : Fin 3) (f : L → ℝ) (z : L) => fderiv ℝ f z (basis i)
        let J := fun (p : L → P) (z v : L) =>
          mfderiv 𝓘(ℝ,L) (𝓡 3) p z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
        let RegChart := OriginalEndConeHasItsActualFiniteRegularAndAxisCover.RegularChartData K n hn
        ∃ (U : S3 → Set S3) (prim : S3 → S3 → ℝ),
          (∀ p, IsOpen (U p) ∧ p ∈ U p ∧ ContinuousOn (prim p) (U p)) ∧
          (∀ (p : S3) (q : P), q.val ∈ U p →
            ∃ C : OpenPartialHomeomorph L P,
              q ∈ C.target ∧ C.target ⊆ {y : P | y.val ∈ U p} ∧
              ContMDiffOn 𝓘(ℝ,L) (𝓡 3) ∞ C C.source ∧
              ContMDiffOn (𝓡 3) 𝓘(ℝ,L) ∞ C.symm C.target ∧
              let ν := (volume : Measure L).restrict C.source
              ∃ u : Lp L 2 ν,
                (∀ᵐ w ∂ν, ∀ i : Fin 3, u w i = ∑ j : Fin 3,
                  value x (C w) j * g.tensor (C w) (J C w (basis i)) (e (C w) j)) ∧
                ∀ φ : L → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ C.source →
                  ∀ i : Fin 3,
                    Integrable (fun w => prim p (C w).val * D i φ w) ν ∧
                    Integrable (fun w => u w i * φ w) ν ∧
                    (∫ w, prim p (C w).val * D i φ w ∂ν) = -(∫ w, u w i * φ w ∂ν)) ∧
          ∀ q : P, ∃ (C : RegChart q) (r : ℝ),
            let O := Metric.ball (0 : L) (C.r / 2)
            let ν := (volume : Measure L).restrict O
            let chart := extChartAt (𝓡 3) q
            let z := fun w : L => chart q + C.L w
            let point := fun w : L => chart.symm (z w)
            let B := Metric.ball (0 : L) r
            0 < r ∧ Metric.closedBall (0 : L) r ⊆ O ∧
            U q.val = Subtype.val '' (point '' B) ∧
            ∃ u : Lp L 2 ν,
              (∀ᵐ w ∂ν, ∀ i : Fin 3, u w i = ∑ j : Fin 3,
                value x (point w) j * g.tensor (point w)
                  (mfderiv 𝓘(ℝ,L) (𝓡 3) chart.symm (z w) (C.L (basis i))) (e (point w) j)) ∧
              ∀ φ : L → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
                ∀ i : Fin 3,
                  Integrable (fun w => prim q.val (point w).val * D i φ w) ν ∧
                  Integrable (fun w => u w i * φ w) ν ∧
                  (∫ w, prim q.val (point w).val * D i φ w ∂ν) =
                    -(∫ w, u w i * φ w ∂ν)


open KnotHolonomy.Family.KnotComplement
open OriginalEndConeHasItsActualFiniteRegularAndAxisCover (RegularChartData axisCoordinateRegion)

/-- The original local primitives on the axis and its complement determine one open cover with
the same chosen regular charts and weak covectors. -/
theorem the_original_end_closed_kernel_has_its_actual_physical_primitive_cover
    : ExpectedWholeB2448 := by
  classical
  intro K n hnPos hn P μ g e Dref L V H H₁ W E F T Φ R liftOnAxis readZero readJet Core
    graph X value jet curl div basis x hKernel R₁ hR hInner D J RegChart
  have hCurl : ∀ᵐ p ∂μ, ∀ i : Fin 3, curl (jet x p) i = 0 :=
    hKernel.mono fun _ h => h.1
  let Reading (U : Set S3) (prim : S3 → ℝ) : Prop :=
    ∀ (q : P), q.val ∈ U →
      ∃ C : OpenPartialHomeomorph L P,
        q ∈ C.target ∧ C.target ⊆ {y : P | y.val ∈ U} ∧
        ContMDiffOn 𝓘(ℝ,L) (𝓡 3) ∞ C C.source ∧
        ContMDiffOn (𝓡 3) 𝓘(ℝ,L) ∞ C.symm C.target ∧
        let ν := (volume : Measure L).restrict C.source
        ∃ u : Lp L 2 ν,
          (∀ᵐ w ∂ν, ∀ i : Fin 3, u w i = ∑ j : Fin 3,
            value x (C w) j * g.tensor (C w) (J C w (basis i)) (e (C w) j)) ∧
          ∀ φ : L → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ C.source →
            ∀ i : Fin 3,
              Integrable (fun w => prim (C w).val * D i φ w) ν ∧
              Integrable (fun w => u w i * φ w) ν ∧
              (∫ w, prim (C w).val * D i φ w ∂ν) = -(∫ w, u w i * φ w ∂ν)
  let RegularPatch (q : P) (U : Set S3) (prim : S3 → ℝ) : Prop :=
    ∃ (C : RegChart q) (r : ℝ),
      let O := Metric.ball (0 : L) (C.r / 2)
      let ν := (volume : Measure L).restrict O
      let chart := extChartAt (𝓡 3) q
      let z := fun w : L => chart q + C.L w
      let point := fun w : L => chart.symm (z w)
      let B := Metric.ball (0 : L) r
      0 < r ∧ Metric.closedBall (0 : L) r ⊆ O ∧
      U = Subtype.val '' (point '' B) ∧
      ∃ u : Lp L 2 ν,
        (∀ᵐ w ∂ν, ∀ i : Fin 3, u w i = ∑ j : Fin 3,
          value x (point w) j * g.tensor (point w)
            (mfderiv 𝓘(ℝ,L) (𝓡 3) chart.symm (z w) (C.L (basis i))) (e (point w) j)) ∧
        ∀ φ : L → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
          ∀ i : Fin 3,
            Integrable (fun w => prim (point w).val * D i φ w) ν ∧
            Integrable (fun w => u w i * φ w) ν ∧
            (∫ w, prim (point w).val * D i φ w ∂ν) = -(∫ w, u w i * φ w ∂ν)
  have hEach (p : S3) : ∃ (U : Set S3) (prim : S3 → ℝ),
      (IsOpen U ∧ p ∈ U ∧ ContinuousOn prim U) ∧ Reading U prim ∧
      ∀ q : P, q.val = p → RegularPatch q U prim := by
    by_cases hp : p ∈ range K
    · obtain ⟨s, rfl⟩ := hp
      obtain ⟨c, hOpenO, hCompactO, hClosureO, a, ha, hAxis, hCenter,
        r, prim, off, u, hr, hBall, hOpen, hMem, hPrim, hRead, hWeak⟩ :=
        OriginalEndWeakAxisKernelCoversItsActualSingularPoints.the_original_end_weak_axis_kernel_covers_its_actual_singular_points K n hnPos hn x hKernel R₁ hR hInner s
      let A := tubeArclengthSpatialChart K c
      let O := axisCoordinateRegion K (R₁ / 2) c
      let Φ₁ := fun z : L => tubeMap K (tubeSourceCover n (A.symm z))
      let B := Metric.ball a r
      have hBO : B ⊆ O := Metric.ball_subset_closedBall.trans hBall
      have hOW : O ⊆ tubeArclengthSpatialRegion K c R₁ := subset_closure.trans hClosureO
      refine ⟨Φ₁ '' B, prim, ⟨hOpen, hMem, hPrim⟩, ?_, ?_⟩
      · intro q hq
        obtain ⟨C, hqTarget, hSource, hTarget, hSmooth, hSmoothInv, hPrimC, uc, hReadC, hWeakC⟩ :=
          OriginalEndAxisPrimitiveHasItsActualOffAxisChartReading.the_original_end_axis_primitive_has_its_actual_off_axis_chart_reading K n hnPos hn c R₁ hR hInner O B hBO hOW Metric.isOpen_ball
            (value x) u prim off hPrim hRead hWeak q hq
        exact ⟨C, hqTarget, hTarget, hSmooth, hSmoothInv, uc, hReadC, hWeakC⟩
      · intro q hq
        exact (q.property ⟨s, hq.symm⟩).elim
    · let q : P := ⟨p, hp⟩
      obtain ⟨C, r, primP, hr, hBall, hOpen, hMem, hPrim, u, hRead, hWeak⟩ :=
        OriginalEndWeakRegularKernelHasItsActualPhysicalLocalPrimitive.the_same_original_end_weak_regular_kernel_has_its_actual_physical_local_primitive
          K n hnPos hn x hCurl R₁ hR hInner q
      let chart := extChartAt (𝓡 3) q
      let z := fun w : L => chart q + C.L w
      let point := fun w : L => chart.symm (z w)
      let B := Metric.ball (0 : L) r
      let U₀ := point '' B
      let U := (Subtype.val : P → S3) '' U₀
      let prim : S3 → ℝ := fun p' => if hp' : p' ∉ range K then primP ⟨p', hp'⟩ else 0
      have hExtend (y : P) : prim y.val = primP y := by
        have hy : y.val ∉ range K := y.property
        change (if h : y.val ∉ range K then primP ⟨y.val, h⟩ else 0) = primP y
        rw [dite_eq_left hy]
      have hOpenU : IsOpen U := (complement_isOpen K).isOpenMap_subtype_val U₀ hOpen
      have hMemU : p ∈ U := ⟨q, hMem, rfl⟩
      have hContU : ContinuousOn prim U :=
        Topology.IsInducing.subtypeVal.continuousOn_image_iff.mpr
          (hPrim.congr fun y _ => hExtend y)
      obtain ⟨C', hTarget, hSource, hSmooth, hSmoothInv, uc, hReadC, hWeakC⟩ :=
        OriginalEndRegularPrimitiveHasItsActualOpenChartReading.the_original_end_regular_primitive_has_its_actual_open_chart_reading K n hn q C r hr hBall (value x) u primP hPrim hRead hWeak
      refine ⟨U, prim, ⟨hOpenU, hMemU, hContU⟩, ?_, ?_⟩
      · intro y hy
        have hyTarget : y ∈ C'.target := by
          rw [hTarget]
          obtain ⟨y', hy', hyEq⟩ := hy
          exact (Subtype.ext hyEq : y' = y) ▸ hy'
        have hTargetU : C'.target ⊆ {y : P | y.val ∈ U} := by
          intro y hy'
          refine ⟨y, ?_, rfl⟩
          change y ∈ point '' B
          rw [← hTarget]
          exact hy'
        refine ⟨C', hyTarget, hTargetU, hSmooth, hSmoothInv, uc, hReadC, ?_⟩
        intro φ hφ hφc hφSub i
        simpa only [hExtend] using hWeakC φ hφ hφc hφSub i
      · intro y hy
        have hEq : y = q := Subtype.ext hy
        subst y
        refine ⟨C, r, hr, hBall, rfl, u, hRead, ?_⟩
        intro φ hφ hφc hφSub i
        simpa only [hExtend] using hWeak φ hφ hφc hφSub i
  choose U prim hPatch using hEach
  exact ⟨U, prim, fun p => (hPatch p).1, fun p => (hPatch p).2.1,
    fun q => (hPatch q.val).2.2 q rfl⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndClosedKernelHasItsActualPhysicalPrimitiveCover
