import KnotHolonomy.ProofExecution20261113.OriginalSmoothTransportOfAllSectionsActsOnEveryContinuousSpecialUnitaryReading
import KnotHolonomy.ProofExecution20261113.OriginalWeightedGaugeNormalizesByTheActualDeterminantOnItsOwnFiber
import KnotHolonomy.ProofExecution20261113.OriginalTheActualPhysicalGaugeHasItsNormalizedSpecialUnitaryReadingOnEveryAtom
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open OriginalSmoothTransportOfAllSectionsActsOnEveryContinuousSpecialUnitaryReading
open OriginalTheActualPhysicalGaugeHasItsNormalizedSpecialUnitaryReadingOnEveryAtom
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open private transport_special_unitary_action top_forms_in_the_original_fiber from
  KnotHolonomy.ProofExecution20261113.OriginalWeightedGaugeNormalizesByTheActualDeterminantOnItsOwnFiber
set_option maxHeartbeats 331000000
set_option maxRecDepth 118000
set_option synthInstance.maxHeartbeats 3900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSheetOfThePhysicalGaugeHasAnActualFiberActionInEveryCompatibleReadingAndTheSameAtomFrame

universe u

private theorem realize_one_special_unitary_matrix
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A : W ≃ₗᵢ[ℂ] SU2Model) (U : SU2) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∃ f : W ≃L[ℂ] W,
      (∀ x, op (U : Matrix2) (A x) = A (f x)) ∧
      (∀ x y, inner ℂ (f x) (f y) = inner ℂ x y) ∧
      ∀ F : W [⋀^Fin 2]→ₗ[ℂ] ℂ, ∀ x y, F ![f x, f y] = F ![x, y] := by
  intro op
  let R : SU2Model ≃ₗᵢ[ℂ] SU2Model :=
    OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.unitaryFrame U
  let e : W ≃ₗᵢ[ℂ] W := (A.trans R).trans A.symm
  let f : W ≃L[ℂ] W := e.toContinuousLinearEquiv
  have action (x : W) : op (U : Matrix2) (A x) = A (f x) := by
    change R (A x) = A (A.symm (R (A x)))
    exact (A.apply_symm_apply _).symm
  let T : W →L[ℂ] W := f.toContinuousLinearMap
  obtain ⟨det_one, _, preserves_inner⟩ :=
    transport_special_unitary_action A T (U : Matrix2) U.property action
  refine ⟨f, action, preserves_inner, ?_⟩
  intro F x y
  exact top_forms_in_the_original_fiber A T det_one F x y

private theorem change_of_reading_for_fixed_observations.{v}
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {Γ : Type v} (a : Γ → V) (Z : Γ → (W →L[ℂ] W))
    (onto : Function.Surjective a)
    (A B : W ≃ₗᵢ[ℂ] SU2Model)
    (ha : ∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A x) = A (Z γ x))
    (hb : ∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (B x) = B (Z γ x))
    (U : SU2) (f : W ≃L[ℂ] W) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∀ x, op (U : Matrix2) (A x) = A (f x)) →
      ∀ x, op (U : Matrix2) (B x) = B (f x) := by
  intro op hA
  let σ : E4 → V ≃ₗᵢ[ℝ] V := fun _ => LinearIsometryEquiv.refl ℝ V
  have smooth : ContDiffOn ℝ ∞
      (fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap)
      (Set.univ : Set E4) := by
    let c : V →L[ℝ] V := (σ 0).toContinuousLinearEquiv.toContinuousLinearMap
    change ContDiffOn ℝ ∞ (fun _ : E4 => c) Set.univ
    exact contDiffOn_const
  obtain ⟨T, _, transport⟩ :=
    one_smooth_matrix_transport_for_all_fibers_agrees_with_every_reading_of_every_actual_special_unitary_action.{u,v}
      Set.univ σ isOpen_univ smooth
  have identity : ∀ γ, a γ = σ 0 (a γ) := fun _ => rfl
  -- The first comparison determines the value of this same T on U.
  have diagonal := transport 0 (Set.mem_univ _) A A a a Z onto identity ha ha
    (U : Matrix2) U.property
  have same_action : ∀ x, op (T 0 (U : Matrix2)) (A x) = A (f x) :=
    (diagonal.2 f).mp hA
  have fixed : T 0 (U : Matrix2) = (U : Matrix2) := by
    apply op.injective
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := A.surjective y
    exact (same_action x).trans (hA x).symm
  have mixed := transport 0 (Set.mem_univ _) A B a a Z onto identity ha hb
    (U : Matrix2) U.property
  have hB : ∀ x, op (T 0 (U : Matrix2)) (B x) = B (f x) :=
    (mixed.2 f).mp hA
  rw [fixed] at hB
  exact hB

private theorem realize_at_one_observation
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (p : P S)
    (a : ASDAdjoint.Section S.bundle → V) (U : ℕ → SU2) :
    let E := S.bundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let compatible := fun (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    Function.Surjective a → (∃ A, compatible A) →
    ∃ f : ℕ → E.Fiber p ≃L[ℂ] E.Fiber p,
      (∀ n v w, E.Hermitian p (f n v) (f n w) = E.Hermitian p v w) ∧
      (∀ n v w, E.Determinant p (f n v) (f n w) = E.Determinant p v w) ∧
      ∀ B, compatible B → ∀ n v, op (U n : Matrix2) (B v) = B (f n v) := by
  intro E op compatible onto exists_frame
  obtain ⟨A, hA⟩ := exists_frame
  let Z : ASDAdjoint.Section E → (E.Fiber p →L[ℂ] E.Fiber p) :=
    fun γ => ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p)
  have exists_action (n : ℕ) :
      ∃ f : E.Fiber p ≃L[ℂ] E.Fiber p,
        (∀ x, op (U n : Matrix2) (A x) = A (f x)) ∧
        (∀ x y, inner ℂ (f x) (f y) = inner ℂ x y) ∧
        ∀ F : E.Fiber p [⋀^Fin 2]→ₗ[ℂ] ℂ, ∀ x y, F ![f x, f y] = F ![x, y] :=
    realize_one_special_unitary_matrix A (U n)
  let f := fun n => Classical.choose (exists_action n)
  have spec := fun n => Classical.choose_spec (exists_action n)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro n v w
    change inner ℂ (f n v) (f n w) = inner ℂ v w
    exact (spec n).2.1 v w
  · intro n v w
    let := S.completion.ambientCharts
    let := S.completion.ambientManifold
    let F : E.Fiber p [⋀^Fin 2]→ₗ[ℂ] ℂ :=
      (E.bundle.determinant p.val).toAlternatingMap
    change F ![f n v, f n w] = F ![v, w]
    exact (spec n).2.2 F v w
  · intro B hB n
    exact change_of_reading_for_fixed_observations a Z onto A B hA hB
      (U n) (f n) (spec n).1

private theorem realize_on_a_fiber_of_the_sheet
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (p : P S)
    (W : Set E4) (q : E4 → Completion.Ambient disk)
    (obs : E4 → ASDAdjoint.Section S.bundle → V)
    (u₀ : ℕ → E4 → SU2) :
    let E := S.bundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let frame := fun (z : E4) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs z γ) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    InjOn q W →
    (∀ z ∈ W, q z = p.val → Function.Surjective (obs z) ∧ ∃ A, frame z A) →
    ∃ f : ℕ → E.Fiber p ≃L[ℂ] E.Fiber p,
      (∀ n v w, E.Hermitian p (f n v) (f n w) = E.Hermitian p v w) ∧
      (∀ n v w, E.Determinant p (f n v) (f n w) = E.Determinant p v w) ∧
      ∀ z ∈ W, q z = p.val → ∀ A, frame z A →
        ∀ n v, op (u₀ n z : Matrix2) (A v) = A (f n v) := by
  intro E op frame inj supply
  by_cases active : ∃ z ∈ W, q z = p.val
  · obtain ⟨z, hz, hq⟩ := active
    obtain ⟨onto, exists_frame⟩ := supply z hz hq
    obtain ⟨f, hH, hD, read⟩ :=
      realize_at_one_observation S p (obs z) (fun n => u₀ n z) onto exists_frame
    refine ⟨f, hH, hD, ?_⟩
    intro y hy hqy
    have same : y = z := inj hy hz (hqy.trans hq.symm)
    subst y
    exact read
  · let f : ℕ → E.Fiber p ≃L[ℂ] E.Fiber p :=
      fun _ => ContinuousLinearEquiv.refl ℂ (E.Fiber p)
    refine ⟨f, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
    intro z hz hq
    exact (active ⟨z, hz, hq⟩).elim

theorem the_actual_gauge_on_an_injective_sheet_acts_in_all_its_unitary_frames_and_in_the_fixed_atom_normalization :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S),
    let E := S.bundle
    let R := restrictedFrame E X.frameChart
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ (W : Set E4) (q : E4 → Completion.Ambient disk)
      (obs : E4 → ASDAdjoint.Section E → V),
    let frame := fun (z : E4) (p : P S) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs z γ) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    InjOn q W →
    (∀ z ∈ W, ∀ p : P S, q z = p.val →
      Function.Surjective (obs z) ∧ ∃ A, frame z p A) →
    ∀ u₀ : ℕ → E4 → SU2,
    ∃ (f : ℕ → ∀ p : P S, E.Fiber p ≃L[ℂ] E.Fiber p) (g : ℕ → P S → SU2),
      (∀ n p v w, E.Hermitian p (f n p v) (f n p w) = E.Hermitian p v w) ∧
      (∀ n p v w, E.Determinant p (f n p v) (f n p w) = E.Determinant p v w) ∧
      (∀ n z, z ∈ W → ∀ p : P S, q z = p.val → ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
        frame z p A → ∀ v, op (u₀ n z : Matrix2) (A v) = A (f n p v)) ∧
      (∀ n p w, op (g n p : Matrix2) (R p w) = R p (f n p w)) ∧
      ∀ z ∈ W, ∀ p : P S, q z = p.val → ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
        frame z p A →
        let D := op.symm ((A.symm.trans (R p)).toContinuousLinearEquiv.toContinuousLinearMap)
        D * star D = 1 ∧ star D * D = 1 ∧
          ∀ n, (g n p : Matrix2) = D * (u₀ n z : Matrix2) * star D := by
  intro Knot disk ν omega S X E R op W q obs frame inj supply u₀
  have fiberwise (p : P S) :
      ∃ F : ℕ → E.Fiber p ≃L[ℂ] E.Fiber p,
        (∀ n v w, E.Hermitian p (F n v) (F n w) = E.Hermitian p v w) ∧
        (∀ n v w, E.Determinant p (F n v) (F n w) = E.Determinant p v w) ∧
        ∀ z ∈ W, q z = p.val → ∀ A, frame z p A →
          ∀ n v, op (u₀ n z : Matrix2) (A v) = A (F n v) :=
    realize_on_a_fiber_of_the_sheet S p W q obs u₀ inj
      (fun z hz hq => supply z hz p hq)
  let f : ℕ → ∀ p : P S, E.Fiber p ≃L[ℂ] E.Fiber p :=
    fun n p => Classical.choose (fiberwise p) n
  have hH (n : ℕ) (p : P S) (v w : E.Fiber p) :
      E.Hermitian p (f n p v) (f n p w) = E.Hermitian p v w :=
    (Classical.choose_spec (fiberwise p)).1 n v w
  have hD (n : ℕ) (p : P S) (v w : E.Fiber p) :
      E.Determinant p (f n p v) (f n p w) = E.Determinant p v w :=
    (Classical.choose_spec (fiberwise p)).2.1 n v w
  have read (n : ℕ) (z : E4) (hz : z ∈ W) (p : P S) (hq : q z = p.val)
      (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (ha : frame z p A) :
      ∀ v, op (u₀ n z : Matrix2) (A v) = A (f n p v) :=
    (Classical.choose_spec (fiberwise p)).2.2 z hz hq A ha n
  obtain ⟨g, normalized, comparison⟩ :=
    each_actual_fiber_action_has_one_normalized_special_unitary_reading_and_the_same_fixed_frame_changes
      S X f hH hD
  refine ⟨f, g, hH, hD, read, normalized, ?_⟩
  intro z hz p hq A ha D
  have change_frame := comparison p A
  refine ⟨change_frame.1, change_frame.2.1, ?_⟩
  intro n
  exact (change_frame.2.2.2 n (u₀ n z : Matrix2) (read n z hz p hq A ha)).2

end KnotHolonomy.ProofExecution20261113.OriginalOneSheetOfThePhysicalGaugeHasAnActualFiberActionInEveryCompatibleReadingAndTheSameAtomFrame
