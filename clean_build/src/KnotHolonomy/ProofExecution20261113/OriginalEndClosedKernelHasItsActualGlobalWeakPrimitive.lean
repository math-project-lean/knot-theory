import KnotHolonomy.ProofExecution20261113.OriginalEndClosedKernelHasItsActualPhysicalPrimitiveCover
import KnotHolonomy.ProofExecution20261113.OriginalEndWeakChartPrimitiveOverlapDescendsToTheSamePhysicalOpen
import KnotHolonomy.ProofExecution20261113.OriginalEndRegularPrimitiveDifferencesGiveTheirActualGlobalPrimitive
import KnotHolonomy.ProofExecution20261113.OriginalEndGlobalPrimitiveKeepsItsActualRegularWeakGradient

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEndClosedKernelHasItsActualGlobalWeakPrimitive

set_option linter.unusedVariables false in
def ExpectedWholeB2449 : Prop :=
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
      ∀ (R₁ : ℝ), 0 < R₁ → R₁ ≤ innerRadius K → ∀ p₀ : S3,
        ∃ f : C(S3,ℝ), f p₀ = 0 ∧
          ∀ q : P, ∃ C : OriginalEndConeHasItsActualFiniteRegularAndAxisCover.RegularChartData K n hn q,
            let O := Metric.ball (0 : L) (C.r / 2)
            let ν := (volume : Measure L).restrict O
            let chart := extChartAt (𝓡 3) q
            let z := fun w : L => chart q + C.L w
            let point := fun w : L => chart.symm (z w)
            ∃ u : Lp L 2 ν,
              (∀ᵐ w ∂ν, ∀ i : Fin 3, u w i = ∑ j : Fin 3,
                value x (point w) j * g.tensor (point w)
                  (mfderiv 𝓘(ℝ,L) (𝓡 3) chart.symm (z w) (C.L (basis i))) (e (point w) j)) ∧
              ∀ φ : L → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
                ∀ i : Fin 3,
                  Integrable (fun w => f (point w).val * fderiv ℝ φ w (basis i)) ν ∧
                  Integrable (fun w => u w i * φ w) ν ∧
                  (∫ w, f (point w).val * fderiv ℝ φ w (basis i) ∂ν) =
                    -(∫ w, u w i * φ w ∂ν)

open KnotHolonomy.Family.KnotComplement
open OriginalEndConeHasItsActualFiniteRegularAndAxisCover (RegularChartData)

open OriginalEndClosedKernelHasItsActualPhysicalPrimitiveCover
open OriginalEndWeakChartPrimitiveOverlapDescendsToTheSamePhysicalOpen
open OriginalEndRegularPrimitiveDifferencesGiveTheirActualGlobalPrimitive
open OriginalEndGlobalPrimitiveKeepsItsActualRegularWeakGradient

/-- The original physical patch primitives determine one normalized global function with the same regular weak rows. -/
theorem the_same_original_end_closed_kernel_has_its_actual_global_weak_primitive :
    ExpectedWholeB2449 := by
  classical
  intro K n hnPos hn P μ g e Dref L V H H₁ W E F T Φ R liftOnAxis readZero readJet Core
    graph X value jet curl div basis x hKernel R₁ hR hInner p₀
  obtain ⟨U, prim, hPatch, hLocal, hRegular⟩ :=
    the_original_end_closed_kernel_has_its_actual_physical_primitive_cover
      K n hnPos hn x hKernel R₁ hR hInner
  have hIncOpen : IsOpenMap (Subtype.val : P → S3) :=
    (complement_isOpen K).isOpenMap_subtype_val
  have hOverlap (i j p : S3) (hp : p ∈ (U i ∩ U j) \ range K) :
      ∃ N : Set S3, IsOpen N ∧ p ∈ N ∧ N ⊆ (U i ∩ U j) \ range K ∧
        ∀ y ∈ N, prim i y - prim j y = prim i p - prim j p := by
    let q : P := ⟨p,hp.2⟩
    obtain ⟨Ci, hqi, hUi, hCi, hCiInv, ui, hui, hWeaki⟩ := hLocal i q hp.1.1
    obtain ⟨Cj, hqj, hUj, hCj, hCjInv, uj, huj, hWeakj⟩ := hLocal j q hp.1.2
    let fi (y : P) := prim i y.val
    let fj (y : P) := prim j y.val
    have hfi : ContinuousOn fi Ci.target :=
      (hPatch i).2.2.comp continuous_subtype_val.continuousOn hUi
    have hfj : ContinuousOn fj Cj.target :=
      (hPatch j).2.2.comp continuous_subtype_val.continuousOn hUj
    obtain ⟨N, c, hNO, hqN, hNsub, hNConst⟩ :=
      the_original_end_weak_chart_primitive_overlap_descends_to_the_same_physical_open
        K n hnPos hn (value x) q fj fi Cj Ci
        ⟨hqj,hCj,hCjInv,hfj,uj,huj,hWeakj⟩
        ⟨hqi,hCi,hCiInv,hfi,ui,hui,hWeaki⟩
    refine ⟨(Subtype.val : P → S3) '' N, hIncOpen N hNO, ⟨q,hqN,rfl⟩, ?_, ?_⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨⟨hUi (hNsub hy).2,hUj (hNsub hy).1⟩, y.property⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact (hNConst y hy).trans (hNConst q hqN).symm
  obtain ⟨f, hf, _⟩ :=
    the_same_original_end_regular_primitive_differences_give_their_actual_global_primitive.{0}
      K S3 U prim p₀ (fun p => (hPatch p).1) (fun p => ⟨p,(hPatch p).2.1⟩)
      (fun p => (hPatch p).2.2) hOverlap
  refine ⟨f,hf.1,?_⟩
  intro q
  obtain ⟨C,r,hr,hrO,_,uc,hRead,hWeak⟩ := hRegular q
  obtain ⟨N,hNO,hqN,_,hNConst⟩ := hf.2 q.val q.val (hPatch q.val).2.1
  let fLocal (p : P) := prim q.val p.val
  have hClose : ∃ (W : Set P) (c : ℝ),
      IsOpen W ∧ q ∈ W ∧ ∀ p ∈ W, f p.val - fLocal p = c :=
    ⟨Subtype.val ⁻¹' N, f q.val - prim q.val q.val,
      hNO.preimage continuous_subtype_val, hqN, fun p hp => hNConst p.val hp⟩
  obtain ⟨B, _, _, ud, hRows, hGrad⟩ :=
    the_same_original_end_global_primitive_keeps_its_actual_regular_weak_gradient
      K n hn q C r hr hrO (value x) uc fLocal f hRead hWeak hClose
  exact ⟨B,ud,hRows,hGrad⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndClosedKernelHasItsActualGlobalWeakPrimitive
