import KnotHolonomy.ProofExecution20261113.OriginalEndConeHasItsActualFiniteRegularAndAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalEndClosedScalarKernelHasItsActualWeakRegularPrimitivesInput
import KnotHolonomy.ProofExecution20261113.SpatialRegularWeakJetsHaveTheirActualLocalPrimitive

noncomputable section

open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators Matrix InnerProductSpace Classical
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

open ReferenceConnection

namespace KnotHolonomy.ProofExecution20261113.OriginalEndWeakRegularKernelHasItsActualPhysicalLocalPrimitive

set_option linter.unusedVariables false in
def ExpectedWholeB2430 : Prop :=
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
    let basis := EuclideanSpace.basisFun (Fin 3) ℝ
    ∀ x : X, (∀ᵐ p ∂μ, ∀ i : Fin 3, curl (jet x p) i = 0) →
      ∀ (R : ℝ), 0 < R → R ≤ innerRadius K →
        ∀ q : P,
          ∃ (C : OriginalEndConeHasItsActualFiniteRegularAndAxisCover.RegularChartData K n hn q)
            (r : ℝ) (prim : P → ℝ),
            let O := Metric.ball (0 : L) (C.r / 2)
            let ν := (volume : Measure L).restrict O
            let chart := extChartAt (𝓡 3) q
            let z := fun w : L => chart q + C.L w
            let point := fun w : L => chart.symm (z w)
            let B := Metric.ball (0 : L) r
            let U := point '' B
            0 < r ∧ Metric.closedBall (0 : L) r ⊆ O ∧ IsOpen U ∧ q ∈ U ∧
            ContinuousOn prim U ∧
            ∃ u : Lp L 2 ν,
              (∀ᵐ w ∂ν, ∀ i : Fin 3, u w i = ∑ j : Fin 3,
                value x (point w) j * g.tensor (point w)
                  (mfderiv 𝓘(ℝ,L) (𝓡 3) chart.symm (z w) (C.L (basis i))) (e (point w) j)) ∧
              ∀ φ : L → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
                ∀ i : Fin 3,
                  Integrable (fun w => prim (point w) * fderiv ℝ φ w (basis i)) ν ∧
                  Integrable (fun w => u w i * φ w) ν ∧
                  (∫ w, prim (point w) * fderiv ℝ φ w (basis i) ∂ν) =
                    -(∫ w, u w i * φ w ∂ν)

open OriginalEndConeHasItsActualFiniteRegularAndAxisCover
open private regular_domain_open regular_geometry from
  KnotHolonomy.ProofExecution20261113.OriginalEndConeHasItsActualFiniteRegularAndAxisCover

private abbrev LocalSpace := EuclideanSpace ℝ (Fin 3)

private theorem normalized_ball_readback {K : Representative}
    (q : KnotHolonomy.Family.KnotComplement.Complement K)
    (L : LocalSpace ≃L[ℝ] LocalSpace) (r : ℝ) :
    let chart := extChartAt (𝓡 3) q
    let z := fun w : LocalSpace => chart q + L w
    let point := fun w : LocalSpace => chart.symm (z w)
    let coord := fun p => L.symm (chart p - chart q)
    let B := Metric.ball (0 : LocalSpace) r
    (∀ w ∈ B, z w ∈ chart.target) →
    (∀ w ∈ B, coord (point w) = w) ∧ point '' B = regularDomain q L r := by
  intro chart z point coord B hTarget
  have hRead (w : LocalSpace) (hw : w ∈ B) : coord (point w) = w := by
    change L.symm (chart (chart.symm (z w)) - chart q) = w
    rw [chart.right_inv (hTarget w hw)]
    change L.symm (chart q + L w - chart q) = w
    rw [add_sub_cancel_left, L.symm_apply_apply]
  refine ⟨hRead, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨chart.map_target (hTarget w hw), ?_⟩
    change coord (point w) ∈ B
    rwa [hRead w hw]
  · rintro p ⟨hp, hw⟩
    refine ⟨coord p, hw, ?_⟩
    change chart.symm (chart q + L (L.symm (chart p - chart q))) = p
    rw [L.apply_symm_apply, show chart q + (chart p - chart q) = chart p by abel,
      chart.left_inv hp]

private theorem localized_test_product {B : Set LocalSpace} (f g φ : LocalSpace → ℝ)
    (hfg : EqOn f g B) (hφ : tsupport φ ⊆ B) (v : LocalSpace) :
    (fun w => f w * fderiv ℝ φ w v) = fun w => g w * fderiv ℝ φ w v := by
  funext w
  by_cases hw : w ∈ B
  · rw [hfg hw]
  · simp only [fderiv_of_notMem_tsupport ℝ (fun h => hw (hφ h)), _root_.zero_apply, mul_zero]

/-- A continuous local primitive on the original physical chart, with the same weak value rows. -/
theorem the_same_original_end_weak_regular_kernel_has_its_actual_physical_local_primitive :
    ExpectedWholeB2430 := by
  classical
  intro K n hnpos hn P μ g e Dref L V H H₁ W E F T Φ R liftOnAxis readZero readJet Core graph X
    value jet curl basis x hCurl radius hRadius hInner q
  obtain ⟨_, _, chartData, _⟩ :=
    the_same_original_end_cone_has_its_actual_finite_regular_and_axis_cover
      K n hnpos hn radius hRadius hInner
  let C := chartData q
  have hCpos : 0 < C.r := C.estimate.1
  have hGeometry := regular_geometry q C
  obtain ⟨u, d, hActual, hSymm, hJet⟩ :=
    OriginalEndClosedScalarKernelHasItsActualWeakRegularPrimitivesInput.the_same_original_end_closed_scalar_kernel_has_its_actual_weak_regular_primitives_input
      K n hnpos hn x hCurl q C (regular_domain_open q C.L (C.r / 2)) hGeometry.2.1 hGeometry.2.2
  let O := Metric.ball (0 : L) (C.r / 2)
  have hCompact : IsCompact (closure O) := (isCompact_closedBall (0 : L) (C.r / 2)).of_isClosed_subset
    isClosed_closure (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  obtain ⟨r, f, hr, hrO, hf, _, hWeak⟩ :=
    SpatialRegularWeakJetsHaveTheirActualLocalPrimitive.spatial_regular_weak_jets_have_their_actual_local_primitive
      O Metric.isOpen_ball hCompact u d hSymm hJet 0 (Metric.mem_ball_self (half_pos hCpos))
  let chart := extChartAt (𝓡 3) q
  let z := fun w : L => chart q + C.L w
  let point := fun w : L => chart.symm (z w)
  let coord := fun p : P => C.L.symm (chart p - chart q)
  let prim := f ∘ coord
  let B := Metric.ball (0 : L) r
  have hBO : B ⊆ O := Metric.ball_subset_closedBall.trans hrO
  have hBig : O ⊆ Metric.closedBall (0 : L) C.r := Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (by linarith))
  have hTarget (w : L) (hw : w ∈ B) : z w ∈ chart.target :=
    (C.estimate.2.2.2.2.2.1 w (hBig (hBO hw))).1
  obtain ⟨hReadRaw, hImage⟩ := normalized_ball_readback q C.L r hTarget
  have hRead (w : L) (hw : w ∈ B) : coord (point w) = w := hReadRaw w hw
  have hOpen : IsOpen (point '' B) := by
    rw [hImage]
    exact regular_domain_open q C.L r
  have hCenter : point 0 = q := by
    change chart.symm (chart q + C.L 0) = q
    rw [map_zero, add_zero]
    exact chart.left_inv (mem_extChartAt_source q)
  have hCoord : ContinuousOn coord chart.source :=
    C.L.symm.continuous.comp_continuousOn ((continuousOn_extChartAt q).sub continuousOn_const)
  have hPrim : ContinuousOn prim (point '' B) := by
    apply hf.comp (hCoord.mono ?_) ?_
    · rw [hImage]
      exact inter_subset_left
    · rintro _ ⟨w, hw, rfl⟩
      change coord (point w) ∈ B
      rwa [hRead w hw]
  refine ⟨C, r, prim, hr, hrO, hOpen, ⟨0, Metric.mem_ball_self hr, hCenter⟩, hPrim,
    u, hActual, ?_⟩
  intro φ hφ hK hSupp i
  have hReadB : EqOn (fun w => prim (point w)) f B := by
    intro w hw
    change f (coord (point w)) = f w
    rw [hRead w hw]
  have hProd := localized_test_product (fun w => prim (point w)) f φ hReadB hSupp (basis i)
  rw [hProd]
  exact hWeak φ hφ hK hSupp i

end KnotHolonomy.ProofExecution20261113.OriginalEndWeakRegularKernelHasItsActualPhysicalLocalPrimitive
