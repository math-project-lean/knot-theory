import KnotHolonomy.ProofExecution20261113.OriginalNativeEndConnectionIsTheAngularDerivative

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionOrientedNormalFrame CompletionRelativeNormalMetric
open CompletionMetricCompatibleNormalConnection CompletionNativeEndNormalMetric
open OriginalNativeEndConnectionIsTheAngularDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalAngularCoordinatesRotateOnOverlapsAndEnds

-- The inverse uses the transpose of the forward rotation. Derive its
-- components from a left inverse equation, keeping the same u and v.
private theorem inverseComponents (u v : ℝ) (hn : u ^ 2 + v ^ 2 = 1)
    (w y : Model 2)
    (h₀ : w 0 = u * y 0 - v * y 1)
    (h₁ : w 1 = v * y 0 + u * y 1) :
    y 0 = u * w 0 + v * w 1 ∧ y 1 = -v * w 0 + u * w 1 := by
  constructor
  · calc
      y 0 = (u ^ 2 + v ^ 2) * y 0 := by rw [hn, one_mul]
      _ = u * (u * y 0 - v * y 1) + v * (v * y 0 + u * y 1) := by ring
      _ = u * w 0 + v * w 1 := by rw [h₀, h₁]
  · calc
      y 1 = (u ^ 2 + v ^ 2) * y 1 := by rw [hn, one_mul]
      _ = -v * (u * y 0 - v * y 1) + u * (v * y 0 + u * y 1) := by ring
      _ = -v * w 0 + u * w 1 := by rw [h₀, h₁]

-- A linear transformation is determined by its two model columns.
-- Expand only the input on the left, leaving the coordinates on the
-- right unchanged.
private theorem modelColumnExpansion
    (T : Model 2 →L[ℝ] Model 2) (w : Model 2) :
    let B := EuclideanSpace.basisFun (Fin 2) ℝ
    T w = w 0 • T (B 0) + w 1 • T (B 1) := by
  have hw := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr w
  have ht := congrArg T hw.symm
  simpa only [Fin.sum_univ_two, EuclideanSpace.basisFun_repr, map_add, map_smul] using ht

private theorem forwardComponents
    (T : Model 2 →L[ℝ] Model 2)
    (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hcol : ∀ j : Fin 2,
      T (EuclideanSpace.basisFun (Fin 2) ℝ j) =
        A 0 j • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        A 1 j • EuclideanSpace.basisFun (Fin 2) ℝ 1)
    (hrot : A = !![A 0 0, -(A 1 0); A 1 0, A 0 0])
    (w : Model 2) :
    T w 0 = A 0 0 * w 0 - A 1 0 * w 1 ∧
    T w 1 = A 1 0 * w 0 + A 0 0 * w 1 := by
  have h₀ : A 0 1 = -(A 1 0) :=
    congrArg (fun R : Matrix (Fin 2) (Fin 2) ℝ => R 0 1) hrot
  have h₁ : A 1 1 = A 0 0 :=
    congrArg (fun R : Matrix (Fin 2) (Fin 2) ℝ => R 1 1) hrot
  have hw :
      T w = w 0 • T (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
        w 1 • T (EuclideanSpace.basisFun (Fin 2) ℝ 1) :=
    modelColumnExpansion T w
  rw [hcol 0, hcol 1, h₀, h₁] at hw
  rw [hw]
  constructor
  · simp [EuclideanSpace.basisFun_apply]
    ring
  · simp [EuclideanSpace.basisFun_apply]
    ring

-- Both an overlap of two local charts and the end trivialization are
-- changes of coordinates in one and the same real quotient fiber E.
-- Here a and b synthesize vectors, and x and y extract their coordinates.
private theorem changeCoordinates
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (a b : Model 2 →L[ℝ] E) (x y : E →L[ℝ] Model 2)
    (hxa : ∀ w : Model 2, x (a w) = w)
    (hby : ∀ q : E, b (y q) = q)
    (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hcol : ∀ j : Fin 2,
      b (EuclideanSpace.basisFun (Fin 2) ℝ j) =
        ∑ i : Fin 2, A i j • a (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (hrot : A = !![A 0 0, -(A 1 0); A 1 0, A 0 0])
    (hn : (A 0 0) ^ 2 + (A 1 0) ^ 2 = 1)
    (w : Model 2) :
    let u := A 0 0
    let v := A 1 0
    let z := x (b w)
    let t := y (a w)
    z 0 = u * w 0 - v * w 1 ∧ z 1 = v * w 0 + u * w 1 ∧
    t 0 = u * w 0 + v * w 1 ∧ t 1 = -v * w 0 + u * w 1 := by
  let T : Model 2 →L[ℝ] Model 2 := x.comp b
  let B := EuclideanSpace.basisFun (Fin 2) ℝ
  have hT : ∀ j : Fin 2, T (B j) = A 0 j • B 0 + A 1 j • B 1 := by
    intro j
    change x (b (EuclideanSpace.basisFun (Fin 2) ℝ j)) = _
    rw [hcol j, Fin.sum_univ_two]
    simp only [map_add, map_smul, hxa, B]
  have hforward := forwardComponents T A hT hrot
  have hbackward : T (y (a w)) = w := by
    change x (b (y (a w))) = w
    rw [hby, hxa]
  have hi := hforward (y (a w))
  rw [hbackward] at hi
  have h₁ := inverseComponents _ _ hn w (y (a w)) hi.1 hi.2
  have h₀ := hforward w
  exact ⟨h₀.1, h₀.2, h₁⟩

-- The synthesis map used in normalCoordinates_spec has precisely the
-- two frame vectors as columns, with no normalization factor.
set_option maxHeartbeats 650000 in
private theorem normalVectorColumn :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (a p : Completion.Surface d) (j : Fin 2),
    normalVector d a p (EuclideanSpace.basisFun (Fin 2) ℝ j) =
      orientedNormalFrame d a j p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro a p j
  have hexp (w : Model 2) :
      normalVector d a p w =
        w 0 • orientedNormalFrame d a 0 p + w 1 • orientedNormalFrame d a 1 p := by
    simp [normalVector, innerSL_apply_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  rw [hexp]
  fin_cases j <;> simp [EuclideanSpace.basisFun_apply]

-- Read the actual overlap from chart b in chart a and from chart a
-- in chart b. The reverse direction needs the chart b reconstruction
-- identity on all of the fiber.
set_option maxHeartbeats 650000 in
private theorem overlap :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let U := localBaseSet d
  ∀ (a b p : Completion.Surface d), p ∈ U a ∩ U b →
    let u := frameTransition d a b p 0 0
    let v := frameTransition d a b p 1 0
    ∀ w : Model 2,
      let z := normalCoordinates d a p (normalVector d b p w)
      let y := normalCoordinates d b p (normalVector d a p w)
      z 0 = u * w 0 - v * w 1 ∧ z 1 = v * w 0 + u * w 1 ∧
      y 0 = u * w 0 + v * w 1 ∧ y 1 = -v * w 0 + u * w 1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro a b p hp w
  let A := frameTransition d a b p
  have hA := (frameTransition_spec d a b).2 p hp
  have hxa := (normalCoordinates_spec d a p hp.1).1
  have hby := (normalCoordinates_spec d b p hp.2).2.1
  have hc : ∀ j : Fin 2,
      normalVector d b p (EuclideanSpace.basisFun (Fin 2) ℝ j) =
        ∑ i : Fin 2, A i j • normalVector d a p (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
    intro j
    simp only [normalVectorColumn]
    exact hA.2.2.1 j
  exact changeCoordinates (normalVector d a p) (normalVector d b p)
    (normalCoordinates d a p) (normalCoordinates d b p) hxa hby A hc
    hA.2.2.2.1 hA.2.2.2.2 w

-- The native equivalence takes the place of the first chart. The
-- target fiber is over the same embedded surface point in both maps.
set_option maxHeartbeats 650000 in
private theorem endCoordinates :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let U := localBaseSet d
  ∀ (a : Completion.Surface d) (e : Bool) (p : Circle × Completion.PositiveTime),
    endSurface d e p ∈ U a →
    let s := endSurface d e p
    let u := nativeTransition d a e p 0 0
    let v := nativeTransition d a e p 1 0
    ∀ w : Model 2,
      let z := (endNormalFrame d e p).symm (normalVector d a s w)
      let y := normalCoordinates d a s (endNormalFrame d e p w)
      z 0 = u * w 0 - v * w 1 ∧ z 1 = v * w 0 + u * w 1 ∧
      y 0 = u * w 0 + v * w 1 ∧ y 1 = -v * w 0 + u * w 1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro a e p hp w
  let s := endSurface d e p
  let L := endNormalFrame d e p
  let A := nativeTransition d a e p
  have hA := (nativeTransition_spec d a e).2 p hp
  have hxa : ∀ v : Model 2, L.symm.toContinuousLinearMap (L.toContinuousLinearMap v) = v :=
    fun v => L.symm_apply_apply v
  have hby := (normalCoordinates_spec d a s hp).2.1
  have hc : ∀ j : Fin 2,
      normalVector d a s (EuclideanSpace.basisFun (Fin 2) ℝ j) =
        ∑ i : Fin 2, A i j • L.toContinuousLinearMap (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
    intro j
    rw [normalVectorColumn]
    exact hA.2.2.1 j
  exact changeCoordinates L.toContinuousLinearMap (normalVector d a s)
    L.symm.toContinuousLinearMap (normalCoordinates d a s) hxa hby A hc
    hA.2.2.2.1 hA.2.2.2.2 w

set_option maxHeartbeats 650000 in
theorem angularCoordinates :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let _Q := CompletedNormalFiber d
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let U := localBaseSet d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  (∀ (a : Completion.Surface d) (e : Bool) (p : Circle × Completion.PositiveTime),
    endSurface d e p ∈ U a →
    let u := fun z => nativeTransition d a e z 0 0
    let v := fun z => nativeTransition d a e z 1 0
    ∀ X : TangentSpace Completion.surfaceEndModel p,
      α a (endSurface d e p) (mfderiv Completion.surfaceEndModel (𝓡 2) (endSurface d e) p X) =
        u p * mvfderiv Completion.surfaceEndModel v p X -
        v p * mvfderiv Completion.surfaceEndModel u p X) ∧
  (∀ (a b p : Completion.Surface d), p ∈ U a ∩ U b →
    let u := frameTransition d a b p 0 0
    let v := frameTransition d a b p 1 0
    ∀ w : Model 2,
      let z := normalCoordinates d a p (normalVector d b p w)
      let y := normalCoordinates d b p (normalVector d a p w)
      z 0 = u * w 0 - v * w 1 ∧ z 1 = v * w 0 + u * w 1 ∧
      y 0 = u * w 0 + v * w 1 ∧ y 1 = -v * w 0 + u * w 1) ∧
  ∀ (a : Completion.Surface d) (e : Bool) (p : Circle × Completion.PositiveTime),
    endSurface d e p ∈ U a →
    let s := endSurface d e p
    let u := nativeTransition d a e p 0 0
    let v := nativeTransition d a e p 1 0
    ∀ w : Model 2,
      let z := (endNormalFrame d e p).symm (normalVector d a s w)
      let y := normalCoordinates d a s (endNormalFrame d e p w)
      z 0 = u * w 0 - v * w 1 ∧ z 1 = v * w 0 + u * w 1 ∧
      y 0 = u * w 0 + v * w 1 ∧ y 1 = -v * w 0 + u * w 1 := by
  intro K d
  exact ⟨angularDerivative d, overlap d, endCoordinates d⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let _Q := CompletedNormalFiber d
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let U := localBaseSet d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  (∀ (a : Completion.Surface d) (e : Bool) (p : Circle × Completion.PositiveTime),
    endSurface d e p ∈ U a →
    let u := fun z => nativeTransition d a e z 0 0
    let v := fun z => nativeTransition d a e z 1 0
    ∀ X : TangentSpace Completion.surfaceEndModel p,
      α a (endSurface d e p) (mfderiv Completion.surfaceEndModel (𝓡 2) (endSurface d e) p X) =
        u p * mvfderiv Completion.surfaceEndModel v p X -
        v p * mvfderiv Completion.surfaceEndModel u p X) ∧
  (∀ (a b p : Completion.Surface d), p ∈ U a ∩ U b →
    let u := frameTransition d a b p 0 0
    let v := frameTransition d a b p 1 0
    ∀ w : Model 2,
      let z := normalCoordinates d a p (normalVector d b p w)
      let y := normalCoordinates d b p (normalVector d a p w)
      z 0 = u * w 0 - v * w 1 ∧ z 1 = v * w 0 + u * w 1 ∧
      y 0 = u * w 0 + v * w 1 ∧ y 1 = -v * w 0 + u * w 1) ∧
  ∀ (a : Completion.Surface d) (e : Bool) (p : Circle × Completion.PositiveTime),
    endSurface d e p ∈ U a →
    let s := endSurface d e p
    let u := nativeTransition d a e p 0 0
    let v := nativeTransition d a e p 1 0
    ∀ w : Model 2,
      let z := (endNormalFrame d e p).symm (normalVector d a s w)
      let y := normalCoordinates d a s (endNormalFrame d e p w)
      z 0 = u * w 0 - v * w 1 ∧ z 1 = v * w 0 + u * w 1 ∧
      y 0 = u * w 0 + v * w 1 ∧ y 1 = -v * w 0 + u * w 1 := angularCoordinates

end KnotHolonomy.ProofExecution20261113.OriginalAngularCoordinatesRotateOnOverlapsAndEnds
