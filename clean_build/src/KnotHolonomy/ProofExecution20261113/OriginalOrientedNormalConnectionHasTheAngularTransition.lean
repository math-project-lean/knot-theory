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
open CompletionMetricCompatibleNormalConnection

namespace KnotHolonomy.ProofExecution20261113.OriginalOrientedNormalConnectionHasTheAngularTransition

-- Read a normal vector from its two scalar products. The inverse here
-- is the actual map on the completed quotient, including its topology.
set_option maxHeartbeats 650000 in
private theorem coordinatesDetermine :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let Q := CompletedNormalFiber d
  ∀ (a p : Completion.Surface d), p ∈ localBaseSet d a →
    ∀ q r : Q p,
      (∀ i : Fin 2, relativeInnerCLM d p (orientedNormalFrame d a i p) q =
        relativeInnerCLM d p (orientedNormalFrame d a i p) r) → q = r := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro a p hp q r h
  have hcoord : normalCoordinates d a p q = normalCoordinates d a p r := by
    simp only [normalCoordinates, add_apply,
      ContinuousLinearMap.smulRight_apply, h]
  have hinv := (normalCoordinates_spec d a p hp).2.1
  exact (hinv q).symm.trans ((congrArg (normalVector d a p) hcoord).trans (hinv r))

-- On the overlap, neither column has to be extended beyond its own
-- open base set to apply the pointwise metric identity.
set_option maxHeartbeats 650000 in
private theorem differentiatePair :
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
  ∀ (a b p : Completion.Surface d), p ∈ U a → p ∈ U b →
    ∀ (i j : Fin 2) (X : TangentSpace (𝓡 2) p),
      mvfderiv (𝓡 2) (fun z => frameTransition d a b z i j) p X =
        relativeInnerCLM d p (D (F a i) p X) (F b j p) +
        relativeInnerCLM d p (F a i p) (D (F b j) p X) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let Q := CompletedNormalFiber d
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro a b p ha hb i j X
  have hs := ((orientedNormalFrame_spec d a).1 i).contMDiffAt
    ((localBaseSet_isOpen d a).mem_nhds ha)
  have ht := ((orientedNormalFrame_spec d b).1 j).contMDiffAt
    ((localBaseSet_isOpen d b).mem_nhds hb)
  exact metricNormalConnection_compatible d p (orientedNormalFrame d a i)
    (orientedNormalFrame d b j) (hs.mdifferentiableAt (by simp))
    (ht.mdifferentiableAt (by simp)) X

-- The Gram entries are constant as germs, even when the chosen frame
-- has a discontinuity elsewhere. Differentiate before evaluating at X.
set_option maxHeartbeats 650000 in
private theorem differentiateGram :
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
  ∀ (a p : Completion.Surface d), p ∈ U a →
    ∀ (i j : Fin 2) (X : TangentSpace (𝓡 2) p),
      relativeInnerCLM d p (F a j p) (D (F a i) p X) +
        relativeInnerCLM d p (F a i p) (D (F a j) p X) = 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let Q := CompletedNormalFiber d
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro a p hp i j X
  let c : ℝ := if i = j then 1 else 0
  have hconst : (fun z => frameTransition d a a z i j) =ᶠ[𝓝 p] fun _ => c := by
    filter_upwards [(localBaseSet_isOpen d a).mem_nhds hp] with z hz
    exact ((orientedNormalFrame_spec d a).2.2 z hz).2.1 i j
  have hd : mvfderiv (𝓡 2) (fun z => frameTransition d a a z i j) p X = 0 := by
    unfold mvfderiv
    rw [hconst.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ))]
    simp only [mfderiv_const, ContinuousLinearMap.comp_apply,
      zero_apply, map_zero]
  rw [differentiatePair d a a p hp hp i j X] at hd
  have hs (q r : Q p) : relativeInnerCLM d p q r = relativeInnerCLM d p r q := by
    rw [relativeInnerCLM_apply, relativeInnerCLM_apply, relativeInner_symmetric d p q r]
  rw [hs (metricNormalConnection d (orientedNormalFrame d a i) p X)] at hd
  exact hd

-- In a rank-two orthonormal frame skew symmetry leaves just one
-- coefficient. We take the 10 entry, fixing the sign for the angle.
set_option maxHeartbeats 650000 in
private theorem connectionInFrame :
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
  ∀ (a p : Completion.Surface d), p ∈ U a →
      ∀ X : TangentSpace (𝓡 2) p,
        D (F a 0) p X = α a p X • F a 1 p ∧
        D (F a 1) p X = -(α a p X) • F a 0 p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let Q := CompletedNormalFiber d
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro a p hp X
  let F := orientedNormalFrame d a
  let L := fun i : Fin 2 => relativeInnerCLM d p (F i p)
  let Y := fun i : Fin 2 => metricNormalConnection d (F i) p X
  let t := L 1 (Y 0)
  have hg (i j : Fin 2) : L i (F j p) = if i = j then 1 else 0 :=
    ((orientedNormalFrame_spec d a).2.2 p hp).2.1 i j
  have hk (i j : Fin 2) : L j (Y i) + L i (Y j) = 0 :=
    differentiateGram d a p hp i j X
  have hz (i : Fin 2) : L i (Y i) = 0 := by
    linarith only [hk i i]
  have h01 : L 0 (Y 1) = -t := by
    exact eq_neg_of_add_eq_zero_left (hk 1 0)
  change Y 0 = t • F 1 p ∧ Y 1 = -t • F 0 p
  constructor
  · apply coordinatesDetermine d a p hp
    intro i
    change L i (Y 0) = L i (t • F 1 p)
    rw [map_smul, hg, smul_eq_mul]
    fin_cases i <;> simp [hz, t]
  · apply coordinatesDetermine d a p hp
    intro i
    change L i (Y 1) = L i (-t • F 0 p)
    rw [map_smul, hg, smul_eq_mul]
    fin_cases i <;> simp [hz, h01]

-- The two differentiated entries are scalar identities. Keep the
-- circle relation explicit to recover the coefficient without division.
set_option maxHeartbeats 650000 in
private theorem circleCalculation (u v A B du dv : ℝ)
    (hs : u ^ 2 + v ^ 2 = 1)
    (hu : du = A * v + B * (-v))
    (hv : dv = (-A) * u + B * u) :
    du = (A - B) * v ∧ dv = (B - A) * u ∧
      B = A + u * dv - v * du := by
  rw [hu, hv]
  refine ⟨by ring, by ring, ?_⟩
  calc
    B = A + (B - A) * (u ^ 2 + v ^ 2) := by rw [hs]; ring
    _ = _ := by ring

-- Read the two entries of column 1 from the rotation matrix. Only
-- orientation-preserving transitions have these signs.
set_option maxHeartbeats 650000 in
private theorem rotationEntries (R : Matrix (Fin 2) (Fin 2) ℝ)
    (hR : R = !![R 0 0, -(R 1 0); R 1 0, R 0 0]) :
    R 0 1 = -R 1 0 ∧ R 1 1 = R 0 0 := by
  exact ⟨congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hR,
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) hR⟩

set_option maxHeartbeats 650000 in
private theorem changeOfFrame :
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
  ∀ (a b p : Completion.Surface d), p ∈ U a ∩ U b →
    let u := fun z => frameTransition d a b z 0 0
    let v := fun z => frameTransition d a b z 1 0
    ∀ X : TangentSpace (𝓡 2) p,
      mvfderiv (𝓡 2) u p X = (α a p X - α b p X) * v p ∧
      mvfderiv (𝓡 2) v p X = (α b p X - α a p X) * u p ∧
      α b p X = α a p X + u p * mvfderiv (𝓡 2) v p X - v p * mvfderiv (𝓡 2) u p X := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let Q := CompletedNormalFiber d
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let U := localBaseSet d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  dsimp only
  intro a b p hp X
  let u := fun z => frameTransition d a b z 0 0
  let v := fun z => frameTransition d a b z 1 0
  let A := α a p X
  let B := α b p X
  let L := relativeInnerCLM d p
  have ha : D (F a 0) p X = A • F a 1 p ∧ D (F a 1) p X = -A • F a 0 p :=
    connectionInFrame d a p hp.1 X
  have hb : D (F b 0) p X = B • F b 1 p :=
    (connectionInFrame d b p hp.2 X).1
  obtain ⟨_, _, _, hR, hs⟩ := (frameTransition_spec d a b).2 p hp
  obtain ⟨h01, h11⟩ := rotationEntries (frameTransition d a b p) hR
  have hm (i : Fin 2) :
      mvfderiv (𝓡 2) (fun z => frameTransition d a b z i 0) p X =
        L (D (F a i) p X) (F b 0 p) + L (F a i p) (D (F b 0) p X) :=
    differentiatePair d a b p hp.1 hp.2 i 0 X
  apply circleCalculation (u p) (v p) A B _ _ hs
  · have hu : L (F a 0 p) (F b 1 p) = -v p := h01
    rw [hm 0, ha.1, hb]
    rw [map_smul, smul_apply, map_smul, hu]
    rfl
  · have hv : L (F a 1 p) (F b 1 p) = u p := h11
    rw [hm 1, ha.2, hb]
    rw [map_smul, smul_apply, map_smul, hv]
    rfl

set_option maxHeartbeats 650000 in
theorem oriented_normal_connection_has_the_angular_transition :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let Q := CompletedNormalFiber d
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let U := localBaseSet d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  (∀ (a p : Completion.Surface d), p ∈ U a →
      ∀ X : TangentSpace (𝓡 2) p,
        D (F a 0) p X = α a p X • F a 1 p ∧
        D (F a 1) p X = -(α a p X) • F a 0 p) ∧
  ∀ (a b p : Completion.Surface d), p ∈ U a ∩ U b →
    let u := fun z => frameTransition d a b z 0 0
    let v := fun z => frameTransition d a b z 1 0
    ∀ X : TangentSpace (𝓡 2) p,
      mvfderiv (𝓡 2) u p X = (α a p X - α b p X) * v p ∧
      mvfderiv (𝓡 2) v p X = (α b p X - α a p X) * u p ∧
      α b p X = α a p X + u p * mvfderiv (𝓡 2) v p X - v p * mvfderiv (𝓡 2) u p X := by
  intro K d
  exact ⟨connectionInFrame d, changeOfFrame d⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let Q := CompletedNormalFiber d
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let U := localBaseSet d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  (∀ (a p : Completion.Surface d), p ∈ U a →
      ∀ X : TangentSpace (𝓡 2) p,
        D (F a 0) p X = α a p X • F a 1 p ∧
        D (F a 1) p X = -(α a p X) • F a 0 p) ∧
  ∀ (a b p : Completion.Surface d), p ∈ U a ∩ U b →
    let u := fun z => frameTransition d a b z 0 0
    let v := fun z => frameTransition d a b z 1 0
    ∀ X : TangentSpace (𝓡 2) p,
      mvfderiv (𝓡 2) u p X = (α a p X - α b p X) * v p ∧
      mvfderiv (𝓡 2) v p X = (α b p X - α a p X) * u p ∧
      α b p X = α a p X + u p * mvfderiv (𝓡 2) v p X - v p * mvfderiv (𝓡 2) u p X := oriented_normal_connection_has_the_angular_transition

end KnotHolonomy.ProofExecution20261113.OriginalOrientedNormalConnectionHasTheAngularTransition
