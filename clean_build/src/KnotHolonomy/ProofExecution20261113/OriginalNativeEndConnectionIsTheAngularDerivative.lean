import KnotHolonomy.ProofExecution20261113.CompletionMetricCompatibleNormalConnection
import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame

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

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeEndConnectionIsTheAngularDerivative

-- Components of a section in the native trivialization. This identity is
-- global on the open end, so differentiation will need no extension.
set_option maxHeartbeats 650000 in
private theorem nativeComponent :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (a : Completion.Surface d) (e : Bool) (p : Circle × Completion.PositiveTime)
      (i j : Fin 2),
    (endNormalFrame d e p).symm (orientedNormalFrame d a j (endSurface d e p)) i =
      nativeTransition d a e p i j := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro a e p i j
  simp [nativeTransition, relativeInnerCLM_apply, relativeInner_end, endFiberInner,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

-- Express the first column as a sum of scalar functions times constant
-- vectors. In particular the model on the target here is the vector model.
set_option maxHeartbeats 650000 in
private theorem firstColumn :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (a : Completion.Surface d) (e : Bool),
    let f := fun z => (endNormalFrame d e z).symm
      (orientedNormalFrame d a 0 (endSurface d e z))
    let u := fun z => nativeTransition d a e z 0 0
    let v := fun z => nativeTransition d a e z 1 0
    let B := EuclideanSpace.basisFun (Fin 2) ℝ
    f = fun z => u z • B 0 + v z • B 1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro a e
  funext z
  ext i
  rw [nativeComponent d a e z i 0]
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

-- Read the second column at the point. The use of the oriented
-- transition theorem here is what fixes the sign of the connection.
set_option maxHeartbeats 650000 in
private theorem secondColumn :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (a : Completion.Surface d) (e : Bool) (p : Circle × Completion.PositiveTime),
    endSurface d e p ∈ localBaseSet d a →
    let g := (endNormalFrame d e p).symm (orientedNormalFrame d a 1 (endSurface d e p))
    g 0 = -(nativeTransition d a e p 1 0) ∧ g 1 = nativeTransition d a e p 0 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro a e p hp
  let A := nativeTransition d a e p
  have hA : A = !![A 0 0, -(A 1 0); A 1 0, A 0 0] :=
    ((nativeTransition_spec d a e).2 p hp).2.2.2.1
  rw [nativeComponent d a e p 0 1, nativeComponent d a e p 1 1]
  exact ⟨congrArg (fun T : Matrix (Fin 2) (Fin 2) ℝ => T 0 1) hA,
    congrArg (fun T : Matrix (Fin 2) (Fin 2) ℝ => T 1 1) hA⟩

-- The two smooth entries of the first column are differentiable on
-- the actual preimage of the chart. We do not need a larger chart.
set_option maxHeartbeats 650000 in
private theorem entryDifferentiable :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (a : Completion.Surface d) (e : Bool) (p : Circle × Completion.PositiveTime),
    endSurface d e p ∈ localBaseSet d a →
    ∀ i : Fin 2, MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ, ℝ)
      (fun z => nativeTransition d a e z i 0) p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro a e p hp i
  have ho : IsOpen ((endSurface d e) ⁻¹' localBaseSet d a) :=
    (localBaseSet_isOpen d a).preimage (endSurface_smooth d e).continuous
  have hm : p ∈ (endSurface d e) ⁻¹' localBaseSet d a := hp
  have hs := ((nativeTransition_spec d a e).1 i 0).contMDiffAt (ho.mem_nhds hm)
  exact hs.mdifferentiableAt (by simp)

-- A fixed vector in the Euclidean model has zero derivative. Use
-- mvfderiv so that sums and products take values in the same space.
private theorem derivativeInBasis
    (u v : Circle × Completion.PositiveTime → ℝ)
    (p : Circle × Completion.PositiveTime)
    (hu : MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ, ℝ) u p)
    (hv : MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ, ℝ) v p)
    (b c : Model 2) (X : TangentSpace Completion.surfaceEndModel p) :
    mvfderiv Completion.surfaceEndModel (fun z => u z • b + v z • c) p X =
      mvfderiv Completion.surfaceEndModel u p X • b +
      mvfderiv Completion.surfaceEndModel v p X • c := by
  have hb : MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ, Model 2)
      (fun _ : Circle × Completion.PositiveTime => b) p := mdifferentiableAt_const
  have hc : MDifferentiableAt Completion.surfaceEndModel 𝓘(ℝ, Model 2)
      (fun _ : Circle × Completion.PositiveTime => c) p := mdifferentiableAt_const
  change mvfderiv Completion.surfaceEndModel
    (u • (fun _ : Circle × Completion.PositiveTime => b) +
      v • (fun _ : Circle × Completion.PositiveTime => c)) p X = _
  rw [mvfderiv_add (hu.smul hb) (hv.smul hc), mvfderiv_smul hu hb,
    mvfderiv_smul hv hc, mvfderiv_const, mvfderiv_const]
  simp only [smul_zero, zero_add, add_apply,
    ContinuousLinearMap.smulRight_apply]

private theorem innerInBasis (g : Model 2) (u v du dv : ℝ)
    (h₀ : g 0 = -v) (h₁ : g 1 = u) :
    inner ℝ g (du • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      dv • EuclideanSpace.basisFun (Fin 2) ℝ 1) = u * dv - v * du := by
  have h (w : Model 2) : inner ℝ g w = w 0 * g 0 + w 1 * g 1 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  rw [h, h₀, h₁]
  simp [EuclideanSpace.basisFun_apply]
  ring

-- Differentiate in the native frame before pairing with the second
-- column. The point and tangent vector remain those of the open end.
set_option maxHeartbeats 650000 in
private theorem pairFirstDerivative :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (a : Completion.Surface d) (e : Bool) (p : Circle × Completion.PositiveTime),
    endSurface d e p ∈ localBaseSet d a →
    let f := fun z => (endNormalFrame d e z).symm
      (orientedNormalFrame d a 0 (endSurface d e z))
    let g := (endNormalFrame d e p).symm (orientedNormalFrame d a 1 (endSurface d e p))
    let u := fun z => nativeTransition d a e z 0 0
    let v := fun z => nativeTransition d a e z 1 0
    ∀ X : TangentSpace Completion.surfaceEndModel p,
      inner ℝ g (mvfderiv Completion.surfaceEndModel f p X) =
        u p * mvfderiv Completion.surfaceEndModel v p X -
        v p * mvfderiv Completion.surfaceEndModel u p X := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro a e p hp X
  have hu := entryDifferentiable d a e p hp 0
  have hv := entryDifferentiable d a e p hp 1
  have hg := secondColumn d a e p hp
  rw [firstColumn d a e, derivativeInBasis _ _ p hu hv]
  exact innerInBasis _ _ _ _ _ hg.1 hg.2

-- The correction of the relative connection vanishes at every point of
-- each end. Apply the relative formula to the actual frame section.
set_option maxHeartbeats 650000 in
private theorem connectionOnEnd :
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
  ∀ (a : Completion.Surface d) (e : Bool) (p : Circle × Completion.PositiveTime),
    endSurface d e p ∈ U a →
    let f := fun z => (endNormalFrame d e z).symm (F a 0 (endSurface d e z))
    ∀ X : TangentSpace Completion.surfaceEndModel p,
      D (F a 0) (endSurface d e p)
        (mfderiv Completion.surfaceEndModel (𝓡 2) (endSurface d e) p X) =
        endNormalFrame d e p (mvfderiv Completion.surfaceEndModel f p X) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro a e p hp X
  have hs := ((orientedNormalFrame_spec d a).1 0).contMDiffAt
    ((localBaseSet_isOpen d a).mem_nhds hp)
  rw [metricNormalConnection_end d e p (orientedNormalFrame d a 0)]
  exact CompletionRelativeNormalConnection.relativeNormalConnection_end_formula
    d e p (orientedNormalFrame d a 0) (hs.mdifferentiableAt (by simp)) X

-- Evaluation of the relative metric on one vector supplied by the
-- native frame. No change of metric is made on the other argument.
set_option maxHeartbeats 650000 in
private theorem nativePair :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (e : Bool) (p : Circle × Completion.PositiveTime)
      (q : CompletedNormalFiber d (endSurface d e p)) (y : Model 2),
    relativeInnerCLM d (endSurface d e p) q (endNormalFrame d e p y) =
      inner ℝ ((endNormalFrame d e p).symm q) y := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro e p q y
  rw [relativeInnerCLM_apply, relativeInner_end]
  exact congrArg (inner ℝ ((endNormalFrame d e p).symm q))
    ((endNormalFrame d e p).symm_apply_apply y)

set_option maxHeartbeats 650000 in
theorem angularDerivative :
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
  ∀ (a : Completion.Surface d) (e : Bool) (p : Circle × Completion.PositiveTime),
    endSurface d e p ∈ U a →
    let u := fun z => nativeTransition d a e z 0 0
    let v := fun z => nativeTransition d a e z 1 0
    ∀ X : TangentSpace Completion.surfaceEndModel p,
      α a (endSurface d e p) (mfderiv Completion.surfaceEndModel (𝓡 2) (endSurface d e) p X) =
        u p * mvfderiv Completion.surfaceEndModel v p X -
        v p * mvfderiv Completion.surfaceEndModel u p X := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro a e p hp X
  rw [ContinuousLinearMap.comp_apply, connectionOnEnd d a e p hp X, nativePair]
  exact pairFirstDerivative d a e p hp X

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
  ∀ (a : Completion.Surface d) (e : Bool) (p : Circle × Completion.PositiveTime),
    endSurface d e p ∈ U a →
    let u := fun z => nativeTransition d a e z 0 0
    let v := fun z => nativeTransition d a e z 1 0
    ∀ X : TangentSpace Completion.surfaceEndModel p,
      α a (endSurface d e p) (mfderiv Completion.surfaceEndModel (𝓡 2) (endSurface d e) p X) =
        u p * mvfderiv Completion.surfaceEndModel v p X -
        v p * mvfderiv Completion.surfaceEndModel u p X := angularDerivative

end KnotHolonomy.ProofExecution20261113.OriginalNativeEndConnectionIsTheAngularDerivative
