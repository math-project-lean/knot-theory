import KnotHolonomy.ProofExecution20261113.OriginalGlobalGeneratorSuppliesTheActualParallelAmbientSU2Connection
import KnotHolonomy.ProofExecution20261113.OriginalAmbientDiagonalDerivativeHasItsActualScalarCurvature
import KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers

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

namespace KnotHolonomy.ProofExecution20261113.OriginalAmbientDiagonalConnectionHasItsActualCurvatureAction

universe u

theorem ambient_diagonal_connection_has_its_actual_curvature_action :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
      (F := SU2Model) (E := E.AmbientFiber)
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
      b q v • J (C q (σ q))) ∧
    (∀ (σ : ∀ p, E.AmbientFiber p)
      (X Y : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) (q : Completion.Ambient d),
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q →
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.AmbientFiber)) q →
      ASDCharacteristicNumbers.ambientCurvatureAction E A X Y σ q =
        (mvfderiv (𝓡 4) (fun p => b p (Y p)) q (X q) -
         mvfderiv (𝓡 4) (fun p => b p (X p)) q (Y q) -
         b q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) • H q (σ q)) := by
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
  let _ := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  obtain ⟨A, hs, hA, hsu, hpar, hres, hcoord⟩ :=
    OriginalGlobalGeneratorSuppliesTheActualParallelAmbientSU2Connection.global_generator_supplies_the_actual_parallel_ambient_su2_connection.{u} G U hU b hb
  refine ⟨A, hs, hA, hsu, hpar, hres, hcoord, ?_⟩
  intro σ X Y q hX hY hσ
  have hbase : q ∈ E.outer.baseSet := by
    have hu : E.outer.baseSet = Set.univ :=
      (TrivialFramedSU2Bundle.trivialFramedBundle_spec.{u} G).2.1
    rw [hu]
    exact Set.mem_univ q
  let P : SU2Model →L[ℂ] SU2Model :=
    (EuclideanSpace.proj 0).smulRight (EuclideanSpace.basisFun (Fin 2) ℂ 0)
  let L : SU2Model →L[ℂ] SU2Model :=
    Complex.I • ((2 : ℂ) • P - ContinuousLinearMap.id ℂ SU2Model)
  let f := fun p => C p (σ p)
  have hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ f q :=
    (E.outer.contMDiffAt_section_iff (IB := 𝓡 4) hbase).mp hσ
  have hcurv :=
    OriginalAmbientDiagonalDerivativeHasItsActualScalarCurvature.ambient_diagonal_derivative_has_its_actual_scalar_curvature
      (Completion.Ambient d) (L.restrictScalars ℝ) b X Y q f hX hY hf (hb X q hX) (hb Y q hY)
  let a := mvfderiv (𝓡 4) (fun p => b p (Y p)) q (X q) -
    mvfderiv (𝓡 4) (fun p => b p (X p)) q (Y q) -
    b q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
  have hC (v : E.AmbientFiber q) : E.outer.continuousLinearMapAt ℂ q v = C q v :=
    Trivialization.continuousLinearMapAt_apply_of_mem ℂ E.outer hbase v
  have he : E.outer.continuousLinearMapAt ℂ q
      (ASDCharacteristicNumbers.ambientCurvatureAction E A X Y σ q) = a • J (f q) := by
    change E.outer.continuousLinearMapAt ℂ q
      (A (fun p => A σ p (Y p)) q (X q) -
       A (fun p => A σ p (X p)) q (Y q) -
       A σ q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) = _
    rw [map_sub, map_sub, hC, hC, hC]
    let Co := fun (τ : ∀ p, E.AmbientFiber p) (p : Completion.Ambient d) => C p (τ p)
    let D := fun (g : Completion.Ambient d → SU2Model)
        (V : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) (p : Completion.Ambient d) =>
      mvfderiv (𝓡 4) g p (V p) + b p (V p) • J (g p)
    have step (τ : ∀ p, E.AmbientFiber p)
        (V : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) :
        Co (fun y => A τ y (V y)) = D (Co τ) V := by
      funext y
      exact hcoord τ y (V y)
    have hNested (V W : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) :
        C q (A (fun y => A σ y (W y)) q (V q)) = D (D f W) V q := by
      exact (congrFun (step (fun y => A σ y (W y)) V) q).trans
        (congrArg (fun g => D g V q) (step σ W))
    have hBracket : C q (A σ q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) =
        D f (_root_.VectorField.mlieBracket (𝓡 4) X Y) q :=
      congrFun (step σ (_root_.VectorField.mlieBracket (𝓡 4) X Y)) q
    exact (congrArg₂ (fun x y : SU2Model => x - y)
      (congrArg₂ (fun x y : SU2Model => x - y) (hNested X Y) (hNested Y X)) hBracket).trans hcurv
  have he' := congrArg (E.outer.symmL ℂ q) he
  rw [E.outer.symmL_continuousLinearMapAt hbase, ContinuousLinearMap.map_smul_of_tower] at he'
  exact he'

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
      (F := SU2Model) (E := E.AmbientFiber)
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
      b q v • J (C q (σ q))) ∧
    (∀ (σ : ∀ p, E.AmbientFiber p)
      (X Y : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) (q : Completion.Ambient d),
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q →
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q →
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.AmbientFiber)) q →
      ASDCharacteristicNumbers.ambientCurvatureAction E A X Y σ q =
        (mvfderiv (𝓡 4) (fun p => b p (Y p)) q (X q) -
         mvfderiv (𝓡 4) (fun p => b p (X p)) q (Y q) -
         b q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) • H q (σ q)) := ambient_diagonal_connection_has_its_actual_curvature_action.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAmbientDiagonalConnectionHasItsActualCurvatureAction
