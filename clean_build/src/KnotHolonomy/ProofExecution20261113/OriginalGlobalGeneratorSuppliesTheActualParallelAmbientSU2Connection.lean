import KnotHolonomy.ProofExecution20261113.OriginalGlobalGeneratorSuppliesTheActualAmbientDiagonalConnection
import KnotHolonomy.ProofExecution20261113.OriginalAmbientDiagonalPrescriptionPreservesTheActualSU2Reduction
import Mathlib.Geometry.Manifold.Algebra.SMul

noncomputable section
open Set Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalGlobalGeneratorSuppliesTheActualParallelAmbientSU2Connection

universe u

theorem global_generator_supplies_the_actual_parallel_ambient_su2_connection :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let C := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      (E.outer (⟨q, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let H := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      E.outer.symmL ℂ q (J (C q v))
    ∀ (U : TopologicalSpace.Opens (Completion.Ambient d))
      (hU : Set.range (Completion.surfaceMap d) ⊆ (U : Set _)),
    let R := TrivialNormalReduction.trivialNormalReduction.{u} G U hU
    ∀ (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (X : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => b p (X p)) q) →
    ∃ A : ASDReference.AmbientConnection E,
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ ∧
    (∀ σ q v, A σ q v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q v +
      b q v • H q (σ q)) ∧
    ASDReference.AmbientSU2Condition E A ∧ ASDReference.ParallelReduction E R A ∧
    (∀ σ (q : R.neighborhood) v,
      A σ q.val v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val v +
        b q.val v • ASDReference.residueAction E R q (σ q.val)) ∧
    (∀ σ q v, C q (A σ q v) = mvfderiv (𝓡 4) (fun p => C p (σ p)) q v +
      b q v • J (C q (σ q))) := by
  intro K d G E C J H U hU _R b hb
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.scalarTower
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  have hgen := OriginalTrivialNormalResidueHasItsActualGlobalGenerator.trivial_normal_residue_has_its_actual_global_generator.{u} G U hU
  have hCH : ∀ q v, C q (H q v) = J (C q v) := hgen.2.2.2.1
  have hbase (q : Completion.Ambient d) : q ∈ E.outer.baseSet := by
    have hu : E.outer.baseSet = Set.univ :=
      (TrivialFramedSU2Bundle.trivialFramedBundle_spec.{u} G).2.1
    rw [hu]
    exact Set.mem_univ q
  have hC (q : Completion.Ambient d) (v w : E.AmbientFiber q) (r : ℝ) :
      C q (v + r • w) = C q v + r • C q w := by
    have hc (y : E.AmbientFiber q) : C q y = E.outer.continuousLinearMapAt ℝ q y :=
      (Trivialization.continuousLinearMapAt_apply_of_mem ℝ E.outer (hbase q) y).symm
    rw [hc, map_add, map_smul, hc, hc]
  let B : ASDReference.AmbientConnection E :=
    TrivialAmbientFramedReference.ambientFlatReference.{u} G
  have hB (σ : ∀ p, E.AmbientFiber p) (q : Completion.Ambient d)
      (v : TangentSpace (𝓡 4) q) :
      C q (B σ q v) = mvfderiv (𝓡 4) (fun p => C p (σ p)) q v :=
    (TrivialAmbientFramedReference.ambientFlatReference_spec.{u} G).2 σ q v

  obtain ⟨A, hs, hA⟩ := OriginalGlobalGeneratorSuppliesTheActualAmbientDiagonalConnection.global_generator_supplies_the_actual_ambient_diagonal_connection.{u} G U hU b hb
  obtain ⟨hsu, hpar, hres⟩ := OriginalAmbientDiagonalPrescriptionPreservesTheActualSU2Reduction.ambient_diagonal_prescription_preserves_the_actual_su2_reduction.{u} G U hU b A hA
  refine ⟨A, hs, hA, hsu, hpar, hres, ?_⟩
  intro σ q v
  rw [hA]
  change C q (B σ q v + b q v • H q (σ q)) = _
  rw [hC, hB, hCH]

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let C := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      (E.outer (⟨q, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let H := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      E.outer.symmL ℂ q (J (C q v))
    ∀ (U : TopologicalSpace.Opens (Completion.Ambient d))
      (hU : Set.range (Completion.surfaceMap d) ⊆ (U : Set _)),
    let R := TrivialNormalReduction.trivialNormalReduction.{u} G U hU
    ∀ (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (X : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => b p (X p)) q) →
    ∃ A : ASDReference.AmbientConnection E,
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ ∧
    (∀ σ q v, A σ q v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q v +
      b q v • H q (σ q)) ∧
    ASDReference.AmbientSU2Condition E A ∧ ASDReference.ParallelReduction E R A ∧
    (∀ σ (q : R.neighborhood) v,
      A σ q.val v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val v +
        b q.val v • ASDReference.residueAction E R q (σ q.val)) ∧
    (∀ σ q v, C q (A σ q v) = mvfderiv (𝓡 4) (fun p => C p (σ p)) q v +
      b q v • J (C q (σ q))) := global_generator_supplies_the_actual_parallel_ambient_su2_connection.{u}

end KnotHolonomy.ProofExecution20261113.OriginalGlobalGeneratorSuppliesTheActualParallelAmbientSU2Connection
