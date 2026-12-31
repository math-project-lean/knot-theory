import KnotHolonomy.ProofExecution20261113.OriginalTheEndReadingIsOntoInTheSameUnitaryFrameAndEveryActualDirection
import KnotHolonomy.ProofExecution20261113.OriginalOneSheetOfThePhysicalGaugeHasAnActualFiberActionInEveryCompatibleReadingAndTheSameAtomFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 132000
set_option maxHeartbeats 1000000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
open Set Function Bundle Manifold
open scoped Manifold BigOperators ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDSectors CobordismPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalTheEndReadingIsOntoInTheSameUnitaryFrameAndEveryActualDirection
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open private realize_at_one_observation from
  KnotHolonomy.ProofExecution20261113.OriginalOneSheetOfThePhysicalGaugeHasAnActualFiberActionInEveryCompatibleReadingAndTheSameAtomFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalTheEndRowsActInEveryCompatibleReadingOnTheOriginalFiber

universe u

private theorem identity_in_a_reading
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (F : W ≃ₗᵢ[ℂ] SU2Model) (f : W ≃L[ℂ] W)
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (A : Matrix2) (hread : ∀ s, op A (F s) = F (f s)) (hA : A = 1) :
    f = ContinuousLinearEquiv.refl ℂ W := by
  apply ContinuousLinearEquiv.ext
  funext s
  apply F.injective
  calc
    F (f s) = op A (F s) := (hread s).symm
    _ = F s := by rw [hA]; exact congrArg (fun T : SU2Model →L[ℂ] SU2Model => T (F s)) (map_one op)

private theorem inverse_in_a_reading
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (F : W ≃ₗᵢ[ℂ] SU2Model) (f : W ≃L[ℂ] W)
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (A : Matrix2) (hA : A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hread : ∀ s, op A (F s) = F (f s)) (s : W) :
    op (star A) (F s) = F (f.symm s) := by
  have left : star A * A = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hA).1
  have hpre : op A (F (f.symm s)) = F s :=
    (hread (f.symm s)).trans (congrArg F (f.apply_symm_apply s))
  calc
    op (star A) (F s) = op (star A) (op A (F (f.symm s))) :=
      congrArg (op (star A)) hpre.symm
    _ = (op (star A) * op A) (F (f.symm s)) := rfl
    _ = op (star A * A) (F (f.symm s)) := by rw [map_mul]
    _ = F (f.symm s) := by rw [left]; exact congrArg (fun T : SU2Model →L[ℂ] SU2Model => T (F (f.symm s))) (map_one op)

theorem the_end_rows_act_in_every_compatible_reading_on_the_original_fiber :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let _h := fun p : P => actualCompletedHeight disk p.val
    let U := fun e => nativeEndRegion G e
    let R' := fun e => originalActualAdjointEndCoefficientLinear E e
    S.GeometryConditions →
    let Fits := fun (e : Bool) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (δ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (R' e p (δ p)) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (δ p) v)
    ∀ (e : Bool) (V : ℕ → P → Matrix2),
      (∀ i, ∀ p ∈ U e, V i p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    ∃ f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
      (∀ i p v w, E.Hermitian p (f i p v) (f i p w) = E.Hermitian p v w) ∧
      (∀ i p v w, E.Determinant p (f i p v) (f i p w) = E.Determinant p v w) ∧
      (∀ i, ∀ p ∉ U e, f i p = ContinuousLinearEquiv.refl ℂ _) ∧
      (∀ i, ∀ p ∈ U e, ∀ F, Fits e p F → ∀ s, op (V i p) (F s) = F (f i p s)) ∧
      (∀ i, ∀ p ∈ U e, V i p = 1 → f i p = ContinuousLinearEquiv.refl ℂ _) ∧
      (∀ i, ∀ p ∈ U e, ∀ F, Fits e p F → ∀ s,
        op (star (V i p)) (F s) = F ((f i p).symm s)) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel P
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro op _h U R' hG Fits e V hV
  classical
  have observation (p : P) (hp : p ∈ U e) :
      Function.Surjective (fun δ : ASDAdjoint.Section E => R' e p (δ p)) ∧
      ∃ F, Fits e p F := by
    obtain ⟨z, ht, hz⟩ := hp
    have hoff : ASDGeometry.openEndMap (d := disk) e z ∉
        Set.range (Completion.surfaceMap disk) := by
      rw [hz]
      exact p.property
    have heq : ASDGeometry.endPoint G e z hoff = p := Subtype.ext hz
    have ho := (the_end_reading_is_onto_in_the_same_unitary_frame_and_every_actual_direction
      S hG e z ht hoff).2
    obtain ⟨F, _, hF⟩ := ho.2
    rw [← heq]
    exact ⟨ho.1, F, hF⟩
  have pointwise (p : P) :
      ∃ f : ℕ → E.Fiber p ≃L[ℂ] E.Fiber p,
        (∀ i v w, E.Hermitian p (f i v) (f i w) = E.Hermitian p v w) ∧
        (∀ i v w, E.Determinant p (f i v) (f i w) = E.Determinant p v w) ∧
        (p ∉ U e → ∀ i, f i = ContinuousLinearEquiv.refl ℂ _) ∧
        (p ∈ U e → ∀ F, Fits e p F → ∀ i s, op (V i p) (F s) = F (f i s)) := by
    by_cases hp : p ∈ U e
    · let rows : ℕ → SU2 := fun i => ⟨V i p, hV i p hp⟩
      obtain ⟨onto, frame⟩ := observation p hp
      obtain ⟨f, hHerm, hDet, hRead⟩ :=
        realize_at_one_observation S p (fun δ => R' e p (δ p)) rows onto frame
      exact ⟨f, hHerm, hDet, fun hn => (hn hp).elim, fun _ => hRead⟩
    · exact ⟨fun _ => ContinuousLinearEquiv.refl ℂ _, fun _ _ _ => rfl,
        fun _ _ _ => rfl, fun _ _ => rfl, fun hmem => (hp hmem).elim⟩
  let f := fun (i : ℕ) (p : P) => Classical.choose (pointwise p) i
  have spec := fun p => Classical.choose_spec (pointwise p)
  have readRow : ∀ i, ∀ p ∈ U e, ∀ F, Fits e p F → ∀ s,
      op (V i p) (F s) = F (f i p s) :=
    fun i p hp F hF => (spec p).2.2.2 hp F hF i
  refine ⟨f, fun i p => (spec p).1 i, fun i p => (spec p).2.1 i,
    fun i p hp => (spec p).2.2.1 hp i, readRow, ?_, ?_⟩
  · intro i p hp hone
    obtain ⟨F, hF⟩ := (observation p hp).2
    exact identity_in_a_reading F (f i p) op (V i p) (readRow i p hp F hF) hone
  · intro i p hp F hF
    exact inverse_in_a_reading F (f i p) op (V i p) (hV i p hp) (readRow i p hp F hF)

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let _h := fun p : P => actualCompletedHeight disk p.val
    let U := fun e => nativeEndRegion G e
    let R' := fun e => originalActualAdjointEndCoefficientLinear E e
    S.GeometryConditions →
    let Fits := fun (e : Bool) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (δ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (R' e p (δ p)) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (δ p) v)
    ∀ (e : Bool) (V : ℕ → P → Matrix2),
      (∀ i, ∀ p ∈ U e, V i p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    ∃ f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
      (∀ i p v w, E.Hermitian p (f i p v) (f i p w) = E.Hermitian p v w) ∧
      (∀ i p v w, E.Determinant p (f i p v) (f i p w) = E.Determinant p v w) ∧
      (∀ i, ∀ p ∉ U e, f i p = ContinuousLinearEquiv.refl ℂ _) ∧
      (∀ i, ∀ p ∈ U e, ∀ F, Fits e p F → ∀ s, op (V i p) (F s) = F (f i p s)) ∧
      (∀ i, ∀ p ∈ U e, V i p = 1 → f i p = ContinuousLinearEquiv.refl ℂ _) ∧
      (∀ i, ∀ p ∈ U e, ∀ F, Fits e p F → ∀ s,
        op (star (V i p)) (F s) = F ((f i p).symm s)) := the_end_rows_act_in_every_compatible_reading_on_the_original_fiber.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheEndRowsActInEveryCompatibleReadingOnTheOriginalFiber
