import KnotHolonomy.ProofExecution20261113.OriginalTheGenuineDiagonalReferenceKeepsItsFirstCoordinate
import KnotHolonomy.ProofExecution20261113.OriginalTheDiagonalReferenceKeepsItsEndEquationsAndCurvatureIntegral

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open ASDGeometry
open OriginalTheGenuineDiagonalReferenceKeepsItsFirstCoordinate
open OriginalTheDiagonalReferenceKeepsItsEndEquationsAndCurvatureIntegral

namespace KnotHolonomy.ProofExecution20261113.OriginalTheNativeDiagonalSourceHasBothItsFirstColumnAndItsActualReduction

universe u

theorem the_native_diagonal_source_has_both_its_first_column_and_its_actual_reduction :
∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (T : Set (Completion.Ambient d)) (hT : IsOpen T)
      (hsurf : Set.range (Completion.surfaceMap d) ⊆ T),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨T, hT⟩
    let red := TrivialNormalReduction.trivialNormalReduction.{u} G U hsurf
    ∀ (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (omega : ℝ) (bd : ASDReference.BoundaryConnections (K := K))
      (ηe bEnd : ∀ e : Bool, ∀ y : KnotHolonomy.Family.KnotComplement.Complement
        (endKnot (K := K) e), TangentSpace (𝓡 3) y →L[ℝ] ℝ)
      (Abar : ASDReference.AmbientConnection E)
      (A : ASDConfiguration.SmoothSU2Connection E),
    DiagonalReferenceWithIntegral.{u} d T hT hsurf η b omega bd ηe bEnd Abar A →
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let p₀ := fun (q : Completion.Ambient d) (w : E.AmbientFiber q) =>
      E.outer.symmL ℂ q
        (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0)
    (E.outer.baseSet = Set.univ ∧
      E.inner = E.outer ∧
      (∀ q (v w : SU2Model),
        Inner.inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) = Inner.inner ℂ v w) ∧
      (∀ q (v w : SU2Model), E.bundle.determinant q
        ![E.outer.symmL ℂ q v, E.outer.symmL ℂ q w] = v 0 * w 1 - v 1 * w 0) ∧
      ∀ (q : red.neighborhood) (w : E.AmbientFiber q.val),
        p₀ q.val w = red.projection q w) ∧
    ∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ASDConfiguration.SmoothSection E (fun p => p₀ p.val (s p)) ∧
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        A.val.val (fun p => p₀ p.val (s p)) q v = p₀ q.val (A.val.val s q v) := by
  intro K d G T hT hsurf E U red η b omega bd ηe bEnd Abar A href p₀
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
  constructor
  · obtain ⟨_hFib, hBase, hInner, hUnitary, hDet⟩ :=
      TrivialFramedSU2Bundle.trivialFramedBundle_spec.{u} G
    refine ⟨hBase, hInner, hUnitary, hDet, ?_⟩
    intro q w
    have hq : q.val ∈ E.outer.baseSet := by
      rw [hBase]
      exact Set.mem_univ _
    let z := (E.outer (⟨q.val, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    have hz : E.outer.symmL ℂ q.val z = w := by
      unfold z
      rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ E.outer hq]
      exact E.outer.symmL_continuousLinearMapAt hq w
    have hproj : red.projection q (E.outer.symmL ℂ q.val z) = p₀ q.val w :=
      (TrivialNormalReduction.trivialNormalReduction_spec.{u} G U hsurf).1.2 q z
    rw [hz] at hproj
    exact hproj.symm
  · let a := fun q : ASDGeometry.Complement G =>
      (b q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - omega • η q
    exact the_genuine_diagonal_reference_keeps_its_first_coordinate.{u} G A a
      href.2.2.2.2.2.1

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (T : Set (Completion.Ambient d)) (hT : IsOpen T)
      (hsurf : Set.range (Completion.surfaceMap d) ⊆ T),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    let U : TopologicalSpace.Opens (Completion.Ambient d) := ⟨T, hT⟩
    let red := TrivialNormalReduction.trivialNormalReduction.{u} G U hsurf
    ∀ (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (omega : ℝ) (bd : ASDReference.BoundaryConnections (K := K))
      (ηe bEnd : ∀ e : Bool, ∀ y : KnotHolonomy.Family.KnotComplement.Complement
        (endKnot (K := K) e), TangentSpace (𝓡 3) y →L[ℝ] ℝ)
      (Abar : ASDReference.AmbientConnection E)
      (A : ASDConfiguration.SmoothSU2Connection E),
    DiagonalReferenceWithIntegral.{u} d T hT hsurf η b omega bd ηe bEnd Abar A →
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let p₀ := fun (q : Completion.Ambient d) (w : E.AmbientFiber q) =>
      E.outer.symmL ℂ q
        (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0)
    (E.outer.baseSet = Set.univ ∧
      E.inner = E.outer ∧
      (∀ q (v w : SU2Model),
        Inner.inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) = Inner.inner ℂ v w) ∧
      (∀ q (v w : SU2Model), E.bundle.determinant q
        ![E.outer.symmL ℂ q v, E.outer.symmL ℂ q w] = v 0 * w 1 - v 1 * w 0) ∧
      ∀ (q : red.neighborhood) (w : E.AmbientFiber q.val),
        p₀ q.val w = red.projection q w) ∧
    ∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ASDConfiguration.SmoothSection E (fun p => p₀ p.val (s p)) ∧
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        A.val.val (fun p => p₀ p.val (s p)) q v = p₀ q.val (A.val.val s q v) := the_native_diagonal_source_has_both_its_first_column_and_its_actual_reduction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheNativeDiagonalSourceHasBothItsFirstColumnAndItsActualReduction
