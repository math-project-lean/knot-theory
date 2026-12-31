import KnotHolonomy.ProofExecution20261113.OriginalEndMatrixPreservesBothTheBracketAndTheRealThreeRowPairing
import KnotHolonomy.ProofExecution20261113.OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
open private endMatrix from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
open OriginalEndMatrixPreservesBothTheBracketAndTheRealThreeRowPairing

namespace KnotHolonomy.ProofExecution20261113.OriginalRealEndMatrixPairingIsTheNativeCubicTransgression

universe u

private theorem trace_sub (A B : Fin 3 → Matrix2) :
    traceRows (fun i => A i - B i) = traceRows A - traceRows B := by
  apply WithLp.ofLp_injective 2
  funext j
  change (Real.sqrt 2)⁻¹ • (A j.1 - B j.1) j.2.1 j.2.2 =
    (Real.sqrt 2)⁻¹ • A j.1 j.2.1 j.2.2 - (Real.sqrt 2)⁻¹ • B j.1 j.2.1 j.2.2
  rw [Matrix.sub_apply, smul_sub]

private theorem trace_scale (r : ℝ) (A : Fin 3 → Matrix2) :
    traceRows (fun i => r • A i) = r • traceRows A := by
  apply WithLp.ofLp_injective 2
  funext j
  exact smul_comm (Real.sqrt 2)⁻¹ r (A j.1 j.2.1 j.2.2)

theorem the_true_commutator_and_the_three_actual_curvature_rows_give_the_exact_cubic_end_value :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI : ∀ q : ASDGeometry.Complement G, InnerProductSpace ℂ (E.Fiber q) := fun q => E.hermitianFiber q
    letI : ∀ q : ASDGeometry.Complement G, FiniteDimensional ℂ (E.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : ASDGeometry.Complement G, CompleteSpace (E.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace E q
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
      let q := ASDGeometry.endPoint G side p hp
      let M := endMatrix E side p hp
      ∀ (u : ASDAdjoint.CovariantTensor E 1) (H : ASDClosedGraph.TwoForm E)
        (v : Fin 3 → TangentSpace (𝓡 4) q)
        (Z : SmoothConnection (ASDGeometry.endKnot (K := K) side)) (y : EndBase K side),
      let k := ASDGeometry.endKnot (K := K) side
      let cone := patchedConeFrame k (ν : ℝ) 1 y
      let B := S.boundary side
      (∀ i : Fin 3, M (u q ![v i]) = Z.val y (cone i) - B.val y (cone i)) →
      (∀ i j : Fin 3, M (H q ![v i,v j]) =
        complementCurvature k Z.val y (cone i) (cone j)) →
      originalWeakNativeRankTransgression S u 0 H 0 q v =
        (-2 / (8 * Real.pi ^ 2)) * inner ℝ (formRows ν Z y - formRows ν B y)
          (spatialRows ν Z y - (1/3 : ℝ) • quadraticRows ν Z B y) := by
  intro K disk ν omega S G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ : ∀ q : ASDGeometry.Complement G, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => E.hermitianFiber q
  let _ : ∀ q : ASDGeometry.Complement G, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  let _ : ∀ q : ASDGeometry.Complement G, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  intro side p hp q M u H v Z y k cone B hu hH
  obtain ⟨hbr, hpair⟩ :=
    the_original_unitary_end_matrix_reads_commutators_and_the_actual_real_triple_pairing
      S side p hp
  let δ : Fin 3 → ASDAdjoint.Fiber E q := fun i => u q ![v i] - 0
  let W : Fin 3 → ASDAdjoint.Fiber E q := fun i =>
    H q ![v (coneHodgeFirst i),v (coneHodgeSecond i)] + 0 -
      (1/3 : ℝ) • originalAdjointCommutator (E.Fiber q)
        (δ (coneHodgeFirst i)) (δ (coneHodgeSecond i))
  let z := fun i => Z.val y (cone i)
  let b := fun i => B.val y (cone i)
  let d := fun i => z i - b i
  let R := fun i => complementCurvature k Z.val y (cone (coneHodgeFirst i)) (cone (coneHodgeSecond i))
  let Q := fun i => d (coneHodgeFirst i) * d (coneHodgeSecond i) -
    d (coneHodgeSecond i) * d (coneHodgeFirst i)
  have hd (i : Fin 3) : M (δ i) = d i := by
    unfold δ
    rw [sub_zero]
    exact hu i
  have hw (i : Fin 3) : M (W i) = R i - (1/3 : ℝ) • Q i := by
    unfold W
    rw [add_zero, map_sub, map_smul, hH, hbr, hd, hd]
  have hδ : traceRows (fun i => M (δ i)) = formRows ν Z y - formRows ν B y := by
    rw [funext hd]
    exact trace_sub z b
  have hW : traceRows (fun i => M (W i)) =
      spatialRows ν Z y - (1/3 : ℝ) • quadraticRows ν Z B y := by
    rw [funext hw, trace_sub R (fun i => (1/3 : ℝ) • Q i), trace_scale]
    rfl
  have he : inner ℝ (formRows ν Z y - formRows ν B y)
      (spatialRows ν Z y - (1/3 : ℝ) • quadraticRows ν Z B y) =
      ∑ i, inner ℝ (δ i) (W i) := by
    rw [← hδ, ← hW]
    exact hpair δ W
  rw [he, Fin.sum_univ_three]
  rfl

end KnotHolonomy.ProofExecution20261113.OriginalRealEndMatrixPairingIsTheNativeCubicTransgression
