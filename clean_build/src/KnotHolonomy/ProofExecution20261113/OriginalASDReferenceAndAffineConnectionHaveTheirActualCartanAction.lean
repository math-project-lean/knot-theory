import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientHasOneCountableOrbifoldPartition
import KnotHolonomy.ProofExecution20261113.OriginalGaugeCurvatureAndASDGraph

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
universe u

set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1500000

open private originalFiberSmooth smoothOriginalSection_surjective_at frameSet frameSet_open frameSet_self
  actualFrame gamma gamma_basis gammaForm original_connection_frame_formula gamma_evaluation_smoothOn gamma_skew
  originalConnection_contMDiffOn_of_global frameForward_smoothAt frameColumn frameColumn_smoothOn globalize_original_section
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped Bundle

section GeometricTests
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : M → Type*} [∀ q, AddCommGroup (E q)] [∀ q, Module ℝ (E q)]
  [TopologicalSpace (TotalSpace F E)] [∀ q, TopologicalSpace (E q)]
  [∀ q, IsTopologicalAddGroup (E q)] [∀ q, ContinuousSMul ℝ (E q)]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E (𝓡 4)]

omit [∀ q, IsTopologicalAddGroup (E q)] [∀ q, ContinuousSMul ℝ (E q)]
  [ContMDiffVectorBundle ∞ F E (𝓡 4)] in
/-- A local smooth section admits a genuine global smooth extension of its germ. -/
private theorem globalize_section_germ (U : Set M) (hU : IsOpen U) (s : ∀ x, E x)
    (hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ (fun x => (⟨x, s x⟩ : TotalSpace F E)) U)
    (q : M) (hq : q ∈ U) :
    ∃ σ : ∀ x, E x, ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, σ x⟩ : TotalSpace F E)) ∧ (∀ᶠ x in 𝓝 q, σ x = s x) := by
  obtain ⟨χ, -, hχ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp (hU.mem_nhds hq)
  let σ : ∀ x, E x := fun x => χ x • s x
  refine ⟨σ, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport χ
    · have hsAt := (hs x (hχ hx)).contMDiffAt (hU.mem_nhds (hχ hx))
      simpa [σ] using χ.contMDiffAt.smul_section hsAt
    · have hzero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        exact notMem_support.mp (fun h => hy (subset_closure h))
      apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := F)
        (E := E) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp [σ, hy, Bundle.zeroSection]
  · filter_upwards [χ.eventuallyEq_one] with x hx
    have hχx : χ x = (1 : ℝ) := hx
    simp [σ, hχx]


omit [∀ q, IsTopologicalAddGroup (E q)] [∀ q, ContinuousSMul ℝ (E q)] in
/-- A smooth test can take any prescribed value in a genuine bundle fiber. -/
private theorem smooth_test_through (q : M) (w : E q) :
    ∃ σ : ∀ x, E x,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ (fun x => (⟨x, σ x⟩ : TotalSpace F E)) ∧
      σ q = w := by
  let e := trivializationAt F E q
  have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt F E q
  let v := e.continuousLinearMapAt ℝ q w
  let ψ : ∀ x, E x := fun x => e.symmL ℝ x v
  have hψ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, ψ x⟩ : TotalSpace F E)) e.baseSet := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply (e.contMDiffAt_section_iff (IB := 𝓡 4) hx).mpr
    apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    change (e ⟨y, e.symmL ℝ y v⟩).2 = v
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy]
    exact e.continuousLinearMapAt_symmL hy v
  obtain ⟨σ, hσ, hGerm⟩ := globalize_section_germ e.baseSet e.open_baseSet ψ hψ q hq
  refine ⟨σ, hσ, hGerm.self_of_nhds.trans ?_⟩
  exact e.symmL_continuousLinearMapAt hq w
end GeometricTests

set_option linter.style.haveILetI false in
/-- Equality on genuine smooth tests determines the two-form pointwise. -/
private theorem curvature_unique
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (A : E.NativeConnection) :
    ∀ (B B' : ASDClosedGraph.TwoForm E), ASDClosedGraph.CurvatureRepresents E A B →
      ASDClosedGraph.CurvatureRepresents E A B' → B = B' := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro B B' hB hB'
  funext q
  apply ContinuousAlternatingMap.ext
  intro v
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro s
  obtain ⟨X, hX, hXq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (v 0)
  obtain ⟨Y, hY, hYq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (v 1)
  obtain ⟨σ, hσ, hσq⟩ := smoothOriginalSection_surjective_at E q s
  have h := (hB X Y σ hX hY hσ q).symm.trans (hB' X Y σ hX hY hσ q)
  have hv : ![v 0, v 1] = v := by
    funext i
    fin_cases i <;> rfl
  simpa only [hXq, hYq, hσq, hv, ASDAdjoint.AdjointFiber.toEnd,
    ASDAdjoint.FrobeniusEnd.toEnd] using h

section LinearCartan
variable {P U : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

private def coordinateConnection
    (A : P → P →L[ℝ] U →L[ℝ] U) (X : P → P) (s : P → U) (x : P) : U :=
  fderiv ℝ s x (X x) + A x (X x) (s x)

private def coordinateCurvature
    (A : P → P →L[ℝ] U →L[ℝ] U) (x v w : P) : U →L[ℝ] U :=
  (fderiv ℝ A x v) w - (fderiv ℝ A x w) v +
    (A x v).comp (A x w) - (A x w).comp (A x v)

private theorem derivative_coordinateConnection
    (A : P → P →L[ℝ] U →L[ℝ] U) (X : P → P) (s : P → U) (x v : P)
    (hA : DifferentiableAt ℝ A x) (hX : DifferentiableAt ℝ X x) (hs : ContDiffAt ℝ ∞ s x) :
    fderiv ℝ (coordinateConnection A X s) x v =
      (fderiv ℝ s x) (fderiv ℝ X x v) + (fderiv ℝ (fderiv ℝ s) x v) (X x) +
      (A x (X x)) (fderiv ℝ s x v) +
      (A x (fderiv ℝ X x v)) (s x) + ((fderiv ℝ A x v) (X x)) (s x) := by
  have hds : DifferentiableAt ℝ (fderiv ℝ s) x :=
    (hs.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hs' : DifferentiableAt ℝ s x := hs.differentiableAt (by simp)
  unfold coordinateConnection
  rw [fderiv_fun_add (hds.clm_apply hX) ((hA.clm_apply hX).clm_apply hs')]
  rw [fderiv_clm_apply hds hX, fderiv_clm_apply (hA.clm_apply hX) hs',
    fderiv_clm_apply hA hX]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  abel

/-- The commutator cancels derivatives of the test fields and of the test section. -/
private theorem coordinate_cartan
    (A : P → P →L[ℝ] U →L[ℝ] U) (X Y : P → P) (s : P → U) (x : P)
    (hA : DifferentiableAt ℝ A x) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (hs : ContDiffAt ℝ ∞ s x) :
    coordinateConnection A X (coordinateConnection A Y s) x -
      coordinateConnection A Y (coordinateConnection A X s) x -
      coordinateConnection A (_root_.VectorField.lieBracket ℝ X Y) s x =
    coordinateCurvature A x (X x) (Y x) (s x) := by
  have hsymmetric := (hs.isSymmSndFDerivAt (by simp)).eq (X x) (Y x)
  unfold coordinateCurvature
  change
    fderiv ℝ (coordinateConnection A Y s) x (X x) +
        (A x (X x)) (coordinateConnection A Y s x) -
      (fderiv ℝ (coordinateConnection A X s) x (Y x) +
        (A x (Y x)) (coordinateConnection A X s x)) -
      coordinateConnection A (_root_.VectorField.lieBracket ℝ X Y) s x = _
  rw [derivative_coordinateConnection A Y s x (X x) hA hY hs,
    derivative_coordinateConnection A X s x (Y x) hA hX hs, hsymmetric]
  simp only [coordinateConnection, _root_.VectorField.lieBracket, map_add, map_sub,
    ContinuousLinearMap.comp_apply, sub_apply, add_apply]
  abel

set_option backward.isDefEq.respectTransparency true in
set_option synthInstance.maxHeartbeats 175000 in
/-- The fixed reference splitting uses the same sign and quadratic term as the Cartan formula. -/
private theorem coordinate_curvature_add
    (A a : P → P →L[ℝ] U →L[ℝ] U) (x v w : P)
    (hA : DifferentiableAt ℝ A x) (ha : DifferentiableAt ℝ a x) :
    coordinateCurvature (fun y => A y + a y) x v w = coordinateCurvature A x v w +
      ((fderiv ℝ a x v) w + (A x v).comp (a x w) - (a x w).comp (A x v) -
       ((fderiv ℝ a x w) v + (A x w).comp (a x v) - (a x v).comp (A x w))) +
      (a x v).comp (a x w) - (a x w).comp (a x v) := by
  unfold coordinateCurvature
  have hder := fderiv_fun_add (𝕜 := ℝ) (f := A) (g := a) hA ha
  rw [hder]
  apply ContinuousLinearMap.ext
  intro s
  simp only [add_apply, sub_apply,
    ContinuousLinearMap.comp_apply, map_add]
  abel
end LinearCartan

section AlternateCartan
variable {P U : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

private theorem two_slots_equal_of_repeated {Q : Type*} (v : Fin 2 → Q) {i j : Fin 2}
    (h : v i = v j) (hne : i ≠ j) : v 0 = v 1 := by
  fin_cases i <;> fin_cases j
  · exact (hne rfl).elim
  · exact h
  · exact h.symm
  · exact (hne rfl).elim

/-- Bundle-independent conversion of an alternating bilinear operator into the genuine two-form. -/
private def alternating₂ (B : P →L[ℝ] P →L[ℝ] U) (hB : ∀ v, B v v = 0) :
    P [⋀^Fin 2]→L[ℝ] U := by
  let curry := (continuousMultilinearCurryFin1 ℝ P U).symm.toContinuousLinearEquiv
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => P) U :=
    ContinuousLinearMap.uncurryLeft (Ei := fun _ : Fin 2 => P) (curry.toContinuousLinearMap.comp B)
  refine ⟨T, ?_⟩
  intro v i j hij hne
  have hv := two_slots_equal_of_repeated v hij hne
  change T v = 0
  simp [T, ContinuousLinearMap.uncurryLeft_apply, curry, continuousMultilinearCurryFin1_symm_apply,
    Fin.tail, hv, hB]

private theorem alternating₂_apply (B : P →L[ℝ] P →L[ℝ] U) (hB : ∀ v, B v v = 0)
    (v : Fin 2 → P) : alternating₂ B hB v = B (v 0) (v 1) := by
  simp [alternating₂, ContinuousLinearMap.uncurryLeft_apply,
    continuousMultilinearCurryFin1_symm_apply, Fin.tail]

/-- Both linear and nonlinear terms in the common coordinate formula are bilinear in the vectors. -/
private def bilinearCurvature [FiniteDimensional ℝ P]
    (A : P → P →L[ℝ] U →L[ℝ] U) (x : P) : P →L[ℝ] P →L[ℝ] U →L[ℝ] U := by
  let B (v : P) : P →L[ℝ] U →L[ℝ] U :=
    LinearMap.toContinuousLinearMap
      { toFun := coordinateCurvature A x v
        map_add' := by
          intro w₁ w₂
          ext s
          simp only [coordinateCurvature, map_add, add_apply, sub_apply, ContinuousLinearMap.comp_apply]
          abel
        map_smul' := by
          intro r w
          ext s
          simp only [coordinateCurvature, map_smul, RingHom.id_apply, smul_apply, ContinuousLinearMap.comp_apply,
            add_apply, sub_apply, smul_add, smul_sub] }
  exact LinearMap.toContinuousLinearMap
    { toFun := B
      map_add' := by
        intro v₁ v₂
        ext w s
        change coordinateCurvature A x (v₁ + v₂) w s =
          coordinateCurvature A x v₁ w s + coordinateCurvature A x v₂ w s
        simp only [coordinateCurvature, map_add, add_apply, sub_apply, ContinuousLinearMap.comp_apply]
        abel
      map_smul' := by
        intro r v
        ext w s
        change coordinateCurvature A x (r • v) w s = r • coordinateCurvature A x v w s
        simp only [coordinateCurvature, map_smul, smul_apply, ContinuousLinearMap.comp_apply,
          add_apply, sub_apply, smul_add, smul_sub] }

private theorem bilinearCurvature_apply [FiniteDimensional ℝ P]
    (A : P → P →L[ℝ] U →L[ℝ] U) (x v w : P) :
    bilinearCurvature A x v w = coordinateCurvature A x v w := rfl

private theorem logarithmic_trace_is_closed
    (k : P → ℂ) (τ : P → P →L[ℝ] ℂ) (x v w : P)
    (hk : ContDiffAt ℝ ∞ k x) (hk₀ : k x ≠ 0) (hτ : DifferentiableAt ℝ τ x)
    (hcompat : ∀ᶠ y in 𝓝 x, ∀ z, fderiv ℝ k y z = k y * τ y z) :
    fderiv ℝ τ x v w = fderiv ℝ τ x w v := by
  have hdk : DifferentiableAt ℝ (fderiv ℝ k) x :=
    (hk.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hk' : DifferentiableAt ℝ k x := hk.differentiableAt (by simp)
  have hDer (a b : P) :
      (fderiv ℝ (fderiv ℝ k) x a) b =
        k x * (τ x a * τ x b) + k x * (fderiv ℝ τ x a) b := by
    have hEq : (fun y => fderiv ℝ k y b) =ᶠ[𝓝 x] (fun y => k y * τ y b) := by
      filter_upwards [hcompat] with y hy
      exact hy b
    have h := congrArg (fun L : P →L[ℝ] ℂ => L a) (hEq.fderiv_eq (𝕜 := ℝ))
    rw [fderiv_clm_apply hdk (differentiableAt_const b),
      fderiv_fun_mul' hk' (hτ.clm_apply (differentiableAt_const b)),
      fderiv_clm_apply hτ (differentiableAt_const b)] at h
    have hb' : fderiv ℝ (fun _ : P => b) x = 0 := fderiv_const_apply b
    simp only [hb', ContinuousLinearMap.flip_apply, add_apply, zero_add, comp_zero,
      smul_apply, smul_eq_mul, op_smul_eq_mul] at h
    change ((fderiv ℝ (fderiv ℝ k) x a) b) =
      k x * (fderiv ℝ τ x a) b + (fderiv ℝ k x a) * τ x b at h
    rw [hcompat.self_of_nhds a] at h
    calc
      _ = _ := h
      _ = _ := by ring
  have h := (hk.isSymmSndFDerivAt (by simp)).eq v w
  rw [hDer v w, hDer w v, mul_comm (τ x w) (τ x v)] at h
  exact (mul_left_cancel₀ hk₀) (add_left_cancel h)

end AlternateCartan

section ComplexCartan
set_option synthInstance.maxHeartbeats 220000
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private def modelTrace : (SU2Model →L[ℂ] SU2Model) →L[ℝ] ℂ :=
  ((LinearMap.trace ℂ SU2Model).comp (ContinuousLinearMap.coeLM ℂ)).restrictScalars ℝ
    |>.toContinuousLinearMap

private def modelStar : (SU2Model →L[ℂ] SU2Model) →L[ℝ] (SU2Model →L[ℂ] SU2Model) :=
  LinearMap.toContinuousLinearMap
    { toFun := ContinuousLinearMap.adjoint
      map_add' := fun a b => ContinuousLinearMap.adjoint.map_add a b
      map_smul' := by
        intro r a
        change (r • a).adjoint = r • a.adjoint
        have hr : starRingEnd ℂ ((algebraMap ℝ ℂ) r) = (algebraMap ℝ ℂ) r := Complex.conj_ofReal r
        simpa only [hr, IsScalarTower.algebraMap_smul] using
          (ContinuousLinearMap.adjoint.map_smulₛₗ ((algebraMap ℝ ℂ) r) a) }

private def complexCartanCoefficient
    (A : P → P →L[ℝ] (SU2Model →L[ℂ] SU2Model)) (x v w : P) : (SU2Model →L[ℂ] SU2Model) :=
  (fderiv ℝ A x v) w - (fderiv ℝ A x w) v + A x v * A x w - A x w * A x v

private theorem derivative_of_evaluated_linear_coefficient
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    (L : Q →L[ℝ] R) (A : P → P →L[ℝ] Q) (x v w : P)
    (hA : DifferentiableAt ℝ A x) :
    fderiv ℝ (fun z => L (A z w)) x v = L ((fderiv ℝ A x v) w) := by
  have h₁ := (hA.hasFDerivAt.clm_apply (hasFDerivAt_const w x))
  have h₂ := (L.hasFDerivAt.comp x h₁).fderiv
  have h := congrArg (fun T : P →L[ℝ] R => T v) h₂
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, add_apply, zero_apply, map_zero, zero_add,
      ContinuousLinearMap.flip_apply] using h

private theorem fderiv_postcompose_linear
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) (f : P → V) (x : P) (h : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => L (f y)) x = L.comp (fderiv ℝ f x) := by
  simpa only [Function.comp_def] using (L.hasFDerivAt.comp x h.hasFDerivAt).fderiv

private theorem restrict_complex_cartan_coefficient
    (A : P → P →L[ℝ] (SU2Model →L[ℂ] SU2Model)) (x v w : P) (hA : DifferentiableAt ℝ A x) :
    (complexCartanCoefficient A x v w).restrictScalars ℝ =
      coordinateCurvature
        (fun z => (ContinuousLinearMap.restrictScalarsL ℂ SU2Model SU2Model ℝ ℝ).comp (A z))
        x v w := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ SU2Model SU2Model ℝ ℝ
  have hD (r t : P) : fderiv ℝ (fun z => R.comp (A z)) x r t = R ((fderiv ℝ A x r) t) := by
    let L : (P →L[ℝ] (SU2Model →L[ℂ] SU2Model)) →L[ℝ] (P →L[ℝ] SU2Model →L[ℝ] SU2Model) :=
      ContinuousLinearMap.compL ℝ P (SU2Model →L[ℂ] SU2Model) (SU2Model →L[ℝ] SU2Model) R
    have h := fderiv_postcompose_linear
      (V := P →L[ℝ] SU2Model →L[ℂ] SU2Model) (W := P →L[ℝ] SU2Model →L[ℝ] SU2Model)
      L A x hA
    change fderiv ℝ (fun z => R.comp (A z)) x = L.comp (fderiv ℝ A x) at h
    rw [h]
    rfl
  apply ContinuousLinearMap.ext
  intro s
  change complexCartanCoefficient A x v w s =
    coordinateCurvature (fun z => R.comp (A z)) x v w s
  unfold coordinateCurvature complexCartanCoefficient
  rw [hD v w, hD w v]
  rfl

private theorem complex_cartan_skew
    (A : P → P →L[ℝ] (SU2Model →L[ℂ] SU2Model)) (x v w : P) (hA : DifferentiableAt ℝ A x)
    (hSkew : ∀ᶠ z in 𝓝 x, ∀ r, star (A z r) = - A z r) :
    star (complexCartanCoefficient A x v w) = - complexCartanCoefficient A x v w := by
  have hDS (r t : P) : star ((fderiv ℝ A x r) t) = - (fderiv ℝ A x r) t := by
    have hEq : (fun z => modelStar (A z t)) =ᶠ[𝓝 x] (fun z => -A z t) := by
      filter_upwards [hSkew] with z hz
      change ((A z) t).adjoint = _
      exact hz t
    have h := congrArg (fun L : P →L[ℝ] (SU2Model →L[ℂ] SU2Model) => L r) (hEq.fderiv_eq (𝕜 := ℝ))
    rw [fderiv_fun_neg,
      derivative_of_evaluated_linear_coefficient modelStar A x r t hA,
      fderiv_clm_apply hA (differentiableAt_const t)] at h
    simp only [neg_apply, fderiv_const_apply, ContinuousLinearMap.comp_zero,
      zero_add, ContinuousLinearMap.flip_apply] at h
    change (((fderiv ℝ A x r) t)).adjoint = _ at h
    exact h
  change (complexCartanCoefficient A x v w).adjoint = _
  have hDv := hDS v w
  have hDw := hDS w v
  change (((fderiv ℝ A x v) w)).adjoint = _ at hDv
  change (((fderiv ℝ A x w) v)).adjoint = _ at hDw
  have hSv := hSkew.self_of_nhds v
  have hSw := hSkew.self_of_nhds w
  change (A x v).adjoint = _ at hSv
  change (A x w).adjoint = _ at hSw
  change ((((fderiv ℝ A x v) w) - ((fderiv ℝ A x w) v) +
      (A x v).comp (A x w) - (A x w).comp (A x v))).adjoint =
    -(((fderiv ℝ A x v) w) - ((fderiv ℝ A x w) v) +
      (A x v).comp (A x w) - (A x w).comp (A x v))
  simp only [map_sub, map_add, ContinuousLinearMap.adjoint_comp, hDv, hDw, hSv, hSw,
    ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, neg_neg]
  abel

private theorem complex_cartan_trace_zero
    (A : P → P →L[ℝ] (SU2Model →L[ℂ] SU2Model)) (x v w : P) (hA : DifferentiableAt ℝ A x)
    (k : P → ℂ) (hk : ContDiffAt ℝ ∞ k x) (hk₀ : k x ≠ 0)
    (hcompat : ∀ᶠ z in 𝓝 x, ∀ r, fderiv ℝ k z r = k z * modelTrace (A z r)) :
    modelTrace (complexCartanCoefficient A x v w) = 0 := by
  let τ : P → P →L[ℝ] ℂ := fun z => modelTrace.comp (A z)
  let L : (P →L[ℝ] (SU2Model →L[ℂ] SU2Model)) →L[ℝ] P →L[ℝ] ℂ :=
    ContinuousLinearMap.compL ℝ P (SU2Model →L[ℂ] SU2Model) ℂ modelTrace
  have hτ : DifferentiableAt ℝ τ x := by
    change DifferentiableAt ℝ (L ∘ A) x
    exact (L.differentiableAt (x := A x)).comp x hA
  have hD (r t : P) : (fderiv ℝ τ x r) t = modelTrace ((fderiv ℝ A x r) t) := by
    have h := fderiv_postcompose_linear L A x hA
    change fderiv ℝ τ x = L.comp (fderiv ℝ A x) at h
    rw [h]
    rfl
  have hClosed := logarithmic_trace_is_closed k τ x v w hk hk₀ hτ hcompat
  rw [hD v w, hD w v] at hClosed
  have hComm : modelTrace (A x v * A x w) = modelTrace (A x w * A x v) := by
    change LinearMap.trace ℂ SU2Model ((A x v).toLinearMap.comp (A x w).toLinearMap) =
      LinearMap.trace ℂ SU2Model ((A x w).toLinearMap.comp (A x v).toLinearMap)
    exact LinearMap.trace_comp_comm' _ _
  simp only [complexCartanCoefficient, map_sub, map_add, hClosed, sub_self, zero_add, hComm]

end ComplexCartan

section LocalCartanTransport
variable {P V M : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace P M]

/-- Pullback preserves the first-order directional derivative along the actual reciprocal tangent. -/
private theorem directional_in_local_coordinates
    (φ : P → M) (x : P) (hφ : MDifferentiableAt 𝓘(ℝ, P) 𝓘(ℝ, P) φ x)
    (hi : (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P) φ x).IsInvertible)
    (f : M → V) (hf : MDifferentiableAt 𝓘(ℝ, P) 𝓘(ℝ, V) f (φ x))
    (w : TangentSpace 𝓘(ℝ, P) (φ x)) :
    fderiv ℝ (f ∘ φ) x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x) ((mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P) φ x).inverse w)) =
      mvfderiv 𝓘(ℝ, P) f (φ x) w := by
  let u := (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P) φ x).inverse w
  have hC := mvfderiv_comp_apply x hf hφ u
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] at hC
  have hel : w = (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P) φ x)
      ((mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P) φ x).inverse w) :=
    hi.inverse_apply_eq.mp rfl
  exact hC.trans (congrArg (mvfderiv 𝓘(ℝ, P) f (φ x)) hel.symm)

/-- The local calculation only uses the germs supplied by the original connection. -/
private theorem coordinate_cartan_of_germs
    (A : P → P →L[ℝ] V →L[ℝ] V) (X Y Z : P → P)
    (s sX sY : P → V) (x : P)
    (hA : DifferentiableAt ℝ A x) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (hs : ContDiffAt ℝ ∞ s x)
    (hSX : sX =ᶠ[𝓝 x] coordinateConnection A X s)
    (hSY : sY =ᶠ[𝓝 x] coordinateConnection A Y s)
    (hZ : Z x = _root_.VectorField.lieBracket ℝ X Y x) :
    coordinateConnection A X sY x - coordinateConnection A Y sX x -
      coordinateConnection A Z s x =
    coordinateCurvature A x (X x) (Y x) (s x) := by
  have hXval : coordinateConnection A Y sX x = coordinateConnection A Y (coordinateConnection A X s) x := by
    unfold coordinateConnection
    rw [hSX.fderiv_eq, hSX.self_of_nhds]
    rfl
  have hYval : coordinateConnection A X sY x = coordinateConnection A X (coordinateConnection A Y s) x := by
    unfold coordinateConnection
    rw [hSY.fderiv_eq, hSY.self_of_nhds]
    rfl
  have hZval : coordinateConnection A Z s x =
      coordinateConnection A (_root_.VectorField.lieBracket ℝ X Y) s x := by
    unfold coordinateConnection
    rw [hZ]
  rw [hXval, hYval, hZval]
  exact coordinate_cartan A X Y s x hA hX hY hs

end LocalCartanTransport

section ReferenceChart
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

private def referenceFrameCoefficient (A : ASDConfiguration.SmoothSU2Connection E)
    (a : ASDGeometry.Complement G) (φ : Model 4 → ASDGeometry.Complement G) :
    Model 4 → Model 4 →L[ℝ] ASDAdjoint.EndModel := by
  letI := G.ambientCharts
  exact fun z => (gammaForm E A a (φ z)).comp (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z)

private def referenceFrameRealCoefficient (A : ASDConfiguration.SmoothSU2Connection E)
    (a : ASDGeometry.Complement G) (φ : Model 4 → ASDGeometry.Complement G) :
    Model 4 → Model 4 →L[ℝ] SU2Model →L[ℝ] SU2Model :=
  fun z => (ContinuousLinearMap.restrictScalarsL ℂ SU2Model SU2Model ℝ ℝ).comp
    (referenceFrameCoefficient E A a φ z)

private def frameRead (a : ASDGeometry.Complement G) (φ : Model 4 → ASDGeometry.Complement G)
    (s : ASDAdjoint.OriginalSection E) : Model 4 → SU2Model :=
  fun z => actualFrame E a (φ z) (s (φ z))

set_option linter.style.haveILetI false in
private theorem reference_native_connection_in_frame (A : ASDConfiguration.SmoothSU2Connection E)
    (a : ASDGeometry.Complement G) (φ : Model 4 → ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (z : Model 4) (_ : φ z ∈ frameSet E a),
      MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) φ z →
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z).IsInvertible →
      ∀ (X : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E),
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun q => (⟨q,s q⟩ : TotalSpace SU2Model E.Fiber)) (frameSet E a) →
        actualFrame E a (φ z) (A.val.val s (φ z) (X (φ z))) =
          coordinateConnection (referenceFrameRealCoefficient E A a φ)
            (_root_.VectorField.mpullback 𝓘(ℝ, Model 4) (𝓡 4) φ X)
            (frameRead E a φ s) z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro z hz hφ hinv X s hs
  have hsAt := (hs (φ z) hz).contMDiffAt ((frameSet_open E a).mem_nhds hz)
  have hFrame := frameForward_smoothAt E a (φ z) hz s ∞ le_rfl hsAt
  have hFrameDiff := hFrame.mdifferentiableAt (by simp)
  rw [original_connection_frame_formula E A a (φ z) hz s hs]
  unfold coordinateConnection
  have hD := directional_in_local_coordinates φ z hφ hinv
    (fun q => actualFrame E a q (s q)) hFrameDiff (X (φ z))
  rw [show fderiv ℝ (frameRead E a φ s) z
      ((_root_.VectorField.mpullback 𝓘(ℝ, Model 4) (𝓡 4) φ X) z) = _ from hD]
  congr 1
  have hV : (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z)
      ((mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z).inverse (X (φ z))) = X (φ z) :=
    (hinv.inverse_apply_eq.mp rfl).symm
  change _ = gamma E A a (φ z)
    ((mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z)
      ((mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z).inverse (X (φ z))))
    (actualFrame E a (φ z) (s (φ z)))
  rw [hV]


set_option linter.style.haveILetI false in
private theorem reference_frame_coefficients_smooth
    (A : ASDConfiguration.SmoothSU2Connection E)
    (a : ASDGeometry.Complement G) (φ : Model 4 → ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (U : Set (Model 4)), IsOpen U →
      ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ φ U →
      MapsTo φ U (frameSet E a) →
      ContDiffOn ℝ ∞ (referenceFrameCoefficient E A a φ) U := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro U hU hφ hInto x hx
  apply ContDiffAt.contDiffWithinAt
  rw [← contMDiffAt_iff_contDiffAt]
  apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
  intro v
  let I := 𝓘(ℝ, Model 4)
  let vfield : Model 4 → TangentBundle I (Model 4) := fun z => ⟨z, v⟩
  have hv : ContMDiffAt I I.tangent ∞ vfield x :=
    (contMDiffAt_vectorSpace_iff_contDiffAt).mpr contDiffAt_const
  let L := tangentMapWithin I (𝓡 4) φ U
  have hL := hφ.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  have hAtL := (hL (vfield x) hx).contMDiffAt
    ((hU.preimage (FiberBundle.continuous_proj (Model 4) (TangentSpace I))).mem_nhds hx)
  have hComp := hAtL.comp x hv
  have hmem : (L (vfield x)).proj ∈ frameSet E a := hInto hx
  have hGamma := ((gamma_evaluation_smoothOn E A a) (L (vfield x)) hmem).contMDiffAt
    (((frameSet_open E a).preimage
      (FiberBundle.continuous_proj (Model 4) (TangentSpace (𝓡 4)))).mem_nhds hmem)
  apply (hGamma.comp x hComp).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hx] with z hz
  change gamma E A a (φ z) ((mfderiv I (𝓡 4) φ z) v) =
    gamma E A a (φ z) ((mfderivWithin I (𝓡 4) φ U z) v)
  rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hz)]

set_option linter.style.haveILetI false in
private theorem reference_native_cartan_in_frame
    (A : ASDConfiguration.SmoothSU2Connection E)
    (a : ASDGeometry.Complement G) (φ : Model 4 → ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (U : Set (Model 4)), IsOpen U →
      ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ φ U →
      MapsTo φ U (frameSet E a) →
      (∀ z ∈ U, (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z).IsInvertible) →
      ∀ (z : Model 4), z ∈ U →
      ∀ (X Y : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E),
        ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
        ASDAdjoint.SmoothOriginalSection E s →
        actualFrame E a (φ z) (ASDClosedGraph.nativeCurvatureAction E A.val.val X Y s (φ z)) =
          coordinateCurvature (referenceFrameRealCoefficient E A a φ) z
            (_root_.VectorField.mpullback 𝓘(ℝ, Model 4) (𝓡 4) φ X z)
            (_root_.VectorField.mpullback 𝓘(ℝ, Model 4) (𝓡 4) φ Y z)
            (frameRead E a φ s z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
  intro U hU hφ hInto hInv z hz X Y s hX hY hs
  let I := 𝓘(ℝ, Model 4)
  let U₀ := frameSet E a
  have hU₀ : IsOpen U₀ := frameSet_open E a
  let Γ := referenceFrameRealCoefficient E A a φ
  let xfield := _root_.VectorField.mpullback I (𝓡 4) φ X
  let yfield := _root_.VectorField.mpullback I (𝓡 4) φ Y
  let zfield := _root_.VectorField.mpullback I (𝓡 4) φ (_root_.VectorField.mlieBracket (𝓡 4) X Y)
  let dX : ASDAdjoint.OriginalSection E := fun q => A.val.val s q (X q)
  let dY : ASDAdjoint.OriginalSection E := fun q => A.val.val s q (Y q)
  have hsOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun q => (⟨q, s q⟩ : TotalSpace SU2Model E.Fiber)) U₀ := hs.contMDiffOn
  have hD (V : ASDConfiguration.VectorField (G := G)) (hV : ASDConfiguration.SmoothVectorField V) :
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun q => (⟨q, A.val.val s q (V q)⟩ : TotalSpace SU2Model E.Fiber)) U₀ := by
    have hA := originalConnection_contMDiffOn_of_global E A.val.val A.val.property U₀ hU₀
    have hAs := hA.contMDiff (σ := s) (by simpa using hsOn)
    intro q hq
    exact (((hAs q hq).contMDiffAt (hU₀.mem_nhds hq)).clm_bundle_apply (hV q)).contMDiffWithinAt
  have hAt (t : Model 4) (ht : t ∈ U) : ContMDiffAt I (𝓡 4) ∞ φ t :=
    (hφ t ht).contMDiffAt (hU.mem_nhds ht)
  have hf (t : Model 4) (ht : t ∈ U) := reference_native_connection_in_frame E A a φ t
    (hInto ht) ((hAt t ht).mdifferentiableAt (by simp)) (hInv t ht)
  have hFX : frameRead E a φ dX =ᶠ[𝓝 z] coordinateConnection Γ xfield (frameRead E a φ s) := by
    filter_upwards [hU.mem_nhds hz] with t ht
    exact hf t ht X s hsOn
  have hFY : frameRead E a φ dY =ᶠ[𝓝 z] coordinateConnection Γ yfield (frameRead E a φ s) := by
    filter_upwards [hU.mem_nhds hz] with t ht
    exact hf t ht Y s hsOn
  have hZ : zfield z = _root_.VectorField.lieBracket ℝ xfield yfield z := by
    letI : IsManifold (𝓡 4) (minSmoothness ℝ 2) (ASDGeometry.Complement G) :=
      IsManifold.of_le (by simp : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω))
    have hb := _root_.VectorField.mpullback_mlieBracket (I := I) (I' := 𝓡 4)
      ((hX (φ z)).mdifferentiableAt (by simp)) ((hY (φ z)).mdifferentiableAt (by simp))
      (hAt z hz) (by simp)
    have he : _root_.VectorField.mlieBracket I xfield yfield z =
        _root_.VectorField.lieBracket ℝ xfield yfield z := by
      change _root_.VectorField.mlieBracketWithin 𝓘(ℝ, Model 4) xfield yfield univ z = _
      rw [_root_.VectorField.mlieBracketWithin_eq_lieBracketWithin, _root_.VectorField.lieBracketWithin_univ]
    exact hb.trans he
  have hxfield : DifferentiableAt ℝ xfield z := by
    have hfX := (hX (φ z)).mpullback_vectorField_preimage (hAt z hz) (hInv z hz) (m := ∞) (by simp)
    exact ((contMDiffAt_vectorSpace_iff_contDiffAt).mp hfX).differentiableAt (by simp)
  have hyfield : DifferentiableAt ℝ yfield z := by
    have hfY := (hY (φ z)).mpullback_vectorField_preimage (hAt z hz) (hInv z hz) (m := ∞) (by simp)
    exact ((contMDiffAt_vectorSpace_iff_contDiffAt).mp hfY).differentiableAt (by simp)
  have hSFrame : ContDiffAt ℝ ∞ (frameRead E a φ s) z := by
    have hc := (frameForward_smoothAt E a (φ z) (hInto hz) s ∞ le_rfl (hs (φ z))).comp z (hAt z hz)
    exact (contMDiffAt_iff_contDiffAt).mp hc
  have hC := ((reference_frame_coefficients_smooth E A a φ U hU hφ hInto) z hz).contDiffAt
    (hU.mem_nhds hz)
  have hΓ : DifferentiableAt ℝ Γ z := by
    have hsmooth : ContDiffAt ℝ ∞ Γ z := by
      rw [← contMDiffAt_iff_contDiffAt]
      apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
      intro v
      exact ((ContinuousLinearMap.restrictScalarsL ℂ SU2Model SU2Model ℝ ℝ).contDiff.comp_contDiffAt z
        (hC.clm_apply (contDiffAt_const (c := v)))).contMDiffAt
    exact hsmooth.differentiableAt (by simp)
  unfold ASDClosedGraph.nativeCurvatureAction
  simp only [map_sub]
  rw [show actualFrame E a (φ z) (A.val.val dY (φ z) (X (φ z))) = _ from hf z hz X dY (hD Y hY),
      show actualFrame E a (φ z) (A.val.val dX (φ z) (Y (φ z))) = _ from hf z hz Y dX (hD X hX),
      hf z hz (_root_.VectorField.mlieBracket (𝓡 4) X Y) s hsOn]
  exact coordinate_cartan_of_germs Γ xfield yfield zfield (frameRead E a φ s)
    (frameRead E a φ dX) (frameRead E a φ dY) z hΓ hxfield hyfield hSFrame hFX hFY hZ


end ReferenceChart

section DeterminantCompatibility

/-- The infinitesimal action on the determinant of the fixed two-column frame is the trace. -/
private theorem model_determinant_action
    (D : SU2Model [⋀^Fin 2]→L[ℂ] ℂ) (A : ASDAdjoint.EndModel) :
    let e := EuclideanSpace.basisFun (Fin 2) ℂ
    D ![A (e 0), e 1] + D ![e 0, A (e 1)] = modelTrace A * D ![e 0, e 1] := by
  intro e
  have hdecomp (x : SU2Model) : x = e.toBasis.repr x 0 • e 0 + e.toBasis.repr x 1 • e 1 := by
    simpa only [Fin.sum_univ_two, OrthonormalBasis.coe_toBasis] using (e.toBasis.sum_repr x).symm
  let L := D.toContinuousMultilinearMap.toContinuousLinearMap ![e 0,e 1] 0
  let R := D.toContinuousMultilinearMap.toContinuousLinearMap ![e 0,e 1] 1
  have hL (x : SU2Model) : L x = D ![x,e 1] := by
    change D (Function.update ![e 0,e 1] 0 x) = _
    congr 1
    funext i
    fin_cases i <;> simp [Function.update]
  have hR (x : SU2Model) : R x = D ![e 0,x] := by
    change D (Function.update ![e 0,e 1] 1 x) = _
    congr 1
    funext i
    fin_cases i <;> simp [Function.update]
  have hdiag (i : Fin 2) : D ![e i,e i] = 0 :=
    D.map_eq_zero_of_eq _ (i := 0) (j := 1) (by rfl) (by decide)
  have h₀ : D ![A (e 0),e 1] = e.toBasis.repr (A (e 0)) 0 * D ![e 0,e 1] := by
    calc
      _ = L (A (e 0)) := (hL _).symm
      _ = L (e.toBasis.repr (A (e 0)) 0 • e 0 + e.toBasis.repr (A (e 0)) 1 • e 1) :=
        congrArg L (hdecomp (A (e 0)))
      _ = _ := by
        rw [map_add, map_smul, map_smul, hL, hL, hdiag 1]
        simp
  have h₁ : D ![e 0,A (e 1)] = e.toBasis.repr (A (e 1)) 1 * D ![e 0,e 1] := by
    calc
      _ = R (A (e 1)) := (hR _).symm
      _ = R (e.toBasis.repr (A (e 1)) 0 • e 0 + e.toBasis.repr (A (e 1)) 1 • e 1) :=
        congrArg R (hdecomp (A (e 1)))
      _ = _ := by
        rw [map_add, map_smul, map_smul, hR, hR, hdiag 0]
        simp
  have ht : modelTrace A = e.toBasis.repr (A (e 0)) 0 + e.toBasis.repr (A (e 1)) 1 := by
    change LinearMap.trace ℂ SU2Model A.toLinearMap = _
    rw [LinearMap.trace_eq_sum_inner _ e, Fin.sum_univ_two]
    change inner ℂ (e 0) (A (e 0)) + inner ℂ (e 1) (A (e 1)) =
      e.repr (A (e 0)) 0 + e.repr (A (e 1)) 1
    simp only [OrthonormalBasis.repr_apply_apply]
  rw [h₀, h₁, ht, add_mul]

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

private def frameDeterminant (a q : ASDGeometry.Complement G) : ℂ :=
  E.Determinant q (frameColumn E a 0 q) (frameColumn E a 1 q)

set_option linter.style.haveILetI false in
private theorem frameDeterminant_smoothOn (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (frameDeterminant E a) (frameSet E a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  intro q hq
  let W := HermitianLocalUnitaryFrame.frameDomain E a.val
  have hSpec := HermitianLocalUnitaryFrame.localUnitaryFrame_spec E a.val
  have hW : IsOpen W := hSpec.1
  let s (i : Fin 2) (p : Completion.Ambient d) : E.AmbientFiber p :=
    (HermitianLocalUnitaryFrame.localUnitaryFrame E a.val p).symm (EuclideanSpace.basisFun (Fin 2) ℂ i)
  have hs (i : Fin 2) : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p => (⟨p, s i p⟩ : TotalSpace SU2Model E.AmbientFiber)) W := by
    apply hSpec.2.2.2.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
    intro p hp
    exact ⟨hp, mem_univ _⟩
  obtain ⟨s₀, hs₀, he₀⟩ := globalize_section_germ W hW (s 0) (hs 0) q.val (show q.val ∈ W from hq)
  obtain ⟨s₁, hs₁, he₁⟩ := globalize_section_germ W hW (s 1) (hs 1) q.val (show q.val ∈ W from hq)
  have hD := E.bundle.determinant_smooth s₀ s₁ hs₀ hs₁
  apply ContMDiffAt.contMDiffWithinAt
  apply ((hD.comp contMDiff_subtype_val) q).congr_of_eventuallyEq
  filter_upwards [continuous_subtype_val.continuousAt.eventually he₀,
    continuous_subtype_val.continuousAt.eventually he₁] with x hx₀ hx₁
  change E.Determinant x (frameColumn E a 0 x) (frameColumn E a 1 x) =
    E.bundle.determinant x.val ![s₀ x.val,s₁ x.val]
  rw [hx₀, hx₁]
  rfl

private theorem frameDeterminant_ne_zero (a q : ASDGeometry.Complement G) :
    frameDeterminant E a q ≠ 0 := by
  let := G.ambientCharts
  let h := actualFrame E a q
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  change E.Determinant q (h.symm (e 0)) (h.symm (e 1)) ≠ 0
  intro hZero
  have hNorm := E.bundle.determinant_normalized q.val (h.symm (e 0)) (h.symm (e 1))
  change ‖E.Determinant q (h.symm (e 0)) (h.symm (e 1))‖ ^ 2 = _ at hNorm
  rw [hZero] at hNorm
  have he0 : ‖e 0‖ = 1 := e.orthonormal.norm_eq_one 0
  have he1 : ‖e 1‖ = 1 := e.orthonormal.norm_eq_one 1
  have he01 : inner ℂ (e 0) (e 1) = 0 := e.orthonormal.2 (by decide)
  rw [h.symm.norm_map, h.symm.norm_map, he0, he1, h.symm.inner_map_map, he01] at hNorm
  norm_num at hNorm


set_option linter.style.haveILetI false in
private theorem frame_determinant_connection_law
    (A : ASDConfiguration.SmoothSU2Connection E) (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : ASDGeometry.Complement G), q ∈ frameSet E a → ∀ v : TangentSpace (𝓡 4) q,
      mvfderiv (𝓡 4) (frameDeterminant E a) q v =
        frameDeterminant E a q * modelTrace (gamma E A a q v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q hq v
  let c (i : Fin 2) := frameColumn E a i
  let W := frameSet E a
  have hW := frameSet_open E a
  obtain ⟨s, hs, hse⟩ := globalize_original_section E W hW (c 0) (frameColumn_smoothOn E a 0) q hq
  obtain ⟨t, ht, hte⟩ := globalize_original_section E W hW (c 1) (frameColumn_smoothOn E a 1) q hq
  have hD (i : Fin 2) (r : ASDAdjoint.OriginalSection E)
      (hr : ASDAdjoint.SmoothOriginalSection E r) (he : ∀ᶠ x in 𝓝 q, r x = c i x) :
      A.val.val r q = A.val.val (c i) q :=
    A.val.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hr q).mdifferentiableAt (by simp))
      (((frameColumn_smoothOn E a i q hq).contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt (by simp))
      Filter.univ_mem he
  have hEq : (fun x => E.Determinant x (s x) (t x)) =ᶠ[𝓝 q] frameDeterminant E a := by
    filter_upwards [hse, hte] with x hx hy
    change E.Determinant x (s x) (t x) = E.Determinant x (c 0 x) (c 1 x)
    rw [hx, hy]
  have hDer : mvfderiv (𝓡 4) (fun x => E.Determinant x (s x) (t x)) q =
      mvfderiv (𝓡 4) (frameDeterminant E a) q := by
    exact KnotHolonomy.Dots.Development.FlatCorrespondence.mvfderiv_eq_of_eventuallyEq (𝓡 4) hEq
  rw [← hDer, A.property.2.2 s t hs ht, hD 0 s hs hse, hD 1 t ht hte,
    hse.self_of_nhds, hte.self_of_nhds]
  let U := actualFrame E a q
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  let D := (E.bundle.determinant q.val).compContinuousLinearMap
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h₀ (i : Fin 2) : U.symm (gamma E A a q v (e i)) = A.val.val (c i) q v := by
    rw [gamma_basis]
    exact U.symm_apply_apply _
  have ht := model_determinant_action D (gamma E A a q v)
  change D ![(gamma E A a q v) (e 0), e 1] + D ![e 0, (gamma E A a q v) (e 1)] =
    modelTrace (gamma E A a q v) * D ![e 0, e 1] at ht
  have hFormula (x y : SU2Model) : D ![x,y] = E.Determinant q (U.symm x) (U.symm y) := by
    unfold D FramedSU2Bundle.Determinant
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [hFormula, hFormula, hFormula, h₀ 0, h₀ 1, mul_comm] at ht
  exact ht

end DeterminantCompatibility

section ActualReferenceTwoForm

private abbrev ModelRealEnd := SU2Model →L[ℝ] SU2Model

private def modelAdjointRecover : ModelRealEnd →L[ℝ] ASDAdjoint.AdjointModel :=
  (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model).toLinearMap.leftInverse.toContinuousLinearMap

private theorem modelAdjointRecover_realEnd
    (a : ASDAdjoint.AdjointModel) :
    modelAdjointRecover (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model a) = a := by
  apply LinearMap.leftInverse_apply_of_inj
  apply LinearMap.ker_eq_bot.mpr
  intro b c h
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro s
  exact DFunLike.congr_fun h s

private def modelFrameTwoForm (A : Model 4 → Model 4 →L[ℝ] ModelRealEnd) (z : Model 4) :
    Model 4 [⋀^Fin 2]→L[ℝ] ASDAdjoint.AdjointModel := by
  let L := (ContinuousLinearMap.compL ℝ (Model 4) ModelRealEnd ASDAdjoint.AdjointModel modelAdjointRecover).comp
    (bilinearCurvature A z)
  apply alternating₂ L
  intro v
  change modelAdjointRecover (coordinateCurvature A z v v) = 0
  simp [coordinateCurvature]

private theorem modelFrameTwoForm_apply (A : Model 4 → Model 4 →L[ℝ] ModelRealEnd)
    (z v w : Model 4) :
    modelFrameTwoForm A z ![v,w] = modelAdjointRecover (coordinateCurvature A z v w) := by
  unfold modelFrameTwoForm
  rw [alternating₂_apply]
  rfl

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

set_option linter.style.haveILetI false in
private def frameReferenceTwoForm (A : ASDConfiguration.SmoothSU2Connection E)
    (a : ASDGeometry.Complement G) (φ : Model 4 → ASDGeometry.Complement G) (z : Model 4) :
    letI := G.ambientCharts
    TangentSpace (𝓡 4) (φ z) [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E (φ z) := by
  letI := G.ambientCharts
  let Q := modelFrameTwoForm (referenceFrameRealCoefficient E A a φ) z
  let W := AdjointUnitaryConjugation.adjointConjugation E (φ z) (actualFrame E a (φ z))
  let D := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap.comp
    (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z).inverse
  exact W.symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
    (Q.compContinuousLinearMap D)

set_option linter.style.haveILetI false in
private theorem frameComplexCartan_is_adjoint (A : ASDConfiguration.SmoothSU2Connection E)
    (a : ASDGeometry.Complement G) (φ : Model 4 → ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (U : Set (Model 4)), IsOpen U →
      ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ φ U → MapsTo φ U (frameSet E a) →
      ∀ (z : Model 4), z ∈ U → ∀ v w : Model 4,
        complexCartanCoefficient (referenceFrameCoefficient E A a φ) z v w ∈
          ASDAdjoint.adjointSubmodule SU2Model := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro U hU hφ hInto z hz v w
  let T := referenceFrameCoefficient E A a φ
  let k := frameDeterminant E a ∘ φ
  have hT : DifferentiableAt ℝ T z :=
    (((reference_frame_coefficients_smooth E A a φ U hU hφ hInto) z hz).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  have hAt (t : Model 4) (ht : t ∈ U) : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ φ t :=
    (hφ t ht).contMDiffAt (hU.mem_nhds ht)
  have hSkew : ∀ᶠ t in 𝓝 z, ∀ r, star (T t r) = - T t r := by
    filter_upwards [hU.mem_nhds hz] with t ht
    intro r
    change (gamma E A a (φ t) (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ t r)).adjoint = _
    exact gamma_skew E A a (φ t) (hInto ht) _
  have hDetAt (t : Model 4) (ht : t ∈ U) : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (frameDeterminant E a) (φ t) :=
    ((frameDeterminant_smoothOn E a) (φ t) (hInto ht)).contMDiffAt
      ((frameSet_open E a).mem_nhds (hInto ht))
  have hK : ContDiffAt ℝ ∞ k z :=
    (contMDiffAt_iff_contDiffAt).mp ((hDetAt z hz).comp z (hAt z hz))
  have hCompat : ∀ᶠ t in 𝓝 z, ∀ r, fderiv ℝ k t r = k t * modelTrace (T t r) := by
    filter_upwards [hU.mem_nhds hz] with t ht
    intro r
    have h := mvfderiv_comp_apply t ((hDetAt t ht).mdifferentiableAt (by simp))
      ((hAt t ht).mdifferentiableAt (by simp)) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm r)
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] at h
    have hr : ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t) : _ →L[ℝ] Model 4)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm r) = r :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).apply_symm_apply r
    rw [hr] at h
    rw [show fderiv ℝ k t r = _ from h]
    exact frame_determinant_connection_law E A a (φ t) (hInto ht) _
  have h1 := complex_cartan_skew T z v w hT hSkew
  have h2 := complex_cartan_trace_zero T z v w hT k hK (frameDeterminant_ne_zero E a (φ z)) hCompat
  exact ⟨h1, h2⟩

set_option linter.style.haveILetI false in
private theorem frameReferenceTwoForm_represents_at
    (A : ASDConfiguration.SmoothSU2Connection E)
    (a : ASDGeometry.Complement G) (φ : Model 4 → ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (U : Set (Model 4)), IsOpen U →
      ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ φ U →
      MapsTo φ U (frameSet E a) →
      (∀ z ∈ U, (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z).IsInvertible) →
      ∀ (z : Model 4), z ∈ U →
      ∀ (X Y : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E),
        ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
        ASDAdjoint.SmoothOriginalSection E s →
        ASDClosedGraph.nativeCurvatureAction E A.val.val X Y s (φ z) =
          ASDAdjoint.AdjointFiber.toEnd _ (frameReferenceTwoForm E A a φ z ![X (φ z),Y (φ z)]) (s (φ z)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro U hU hφ hInto hInv z hz X Y s hX hY hs
  let q := φ z
  let W := actualFrame E a q
  let T := referenceFrameCoefficient E A a φ
  let F := referenceFrameRealCoefficient E A a φ
  let v := _root_.VectorField.mpullback 𝓘(ℝ, Model 4) (𝓡 4) φ X z
  let w := _root_.VectorField.mpullback 𝓘(ℝ, Model 4) (𝓡 4) φ Y z
  have hT : DifferentiableAt ℝ T z :=
    (((reference_frame_coefficients_smooth E A a φ U hU hφ hInto) z hz).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  let C : ASDAdjoint.AdjointModel :=
    ⟨complexCartanCoefficient T z v w, frameComplexCartan_is_adjoint E A a φ U hU hφ hInto z hz v w⟩
  have hC : coordinateCurvature F z v w = ASDAdjoint.AdjointFiber.realEndInclusion SU2Model C :=
    (restrict_complex_cartan_coefficient T z v w hT).symm
  have hForm : frameReferenceTwoForm E A a φ z ![X q,Y q] =
      (AdjointUnitaryConjugation.adjointConjugation E q W).symm C := by
    unfold frameReferenceTwoForm
    rw [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    change (AdjointUnitaryConjugation.adjointConjugation E q W).symm
      (modelFrameTwoForm F z ![v,w]) = _
    rw [modelFrameTwoForm_apply, hC, modelAdjointRecover_realEnd]
  rw [hForm]
  apply W.injective
  have h := reference_native_cartan_in_frame E A a φ U hU hφ hInto hInv z hz X Y s hX hY hs
  change _ = coordinateCurvature F z v w (W (s q)) at h
  rw [hC] at h
  rw [h]
  have hr := congrFun (AdjointUnitaryConjugation.adjointConjugation_symm_full_value E q W) C
  rw [hr]
  change _ = W (W.symm ((ASDAdjoint.AdjointFiber.toEnd SU2Model C) (W (s q))))
  rw [W.apply_symm_apply]
  rfl


set_option linter.style.haveILetI false in
private theorem original_reference_has_its_curvature
    (A : ASDConfiguration.SmoothSU2Connection E) :
    ∃ F : ASDClosedGraph.TwoForm E, ASDClosedGraph.CurvatureRepresents E A.val.val F := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let M := ASDGeometry.Complement G
  let Face (q : M) :=
    ∃ T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
      ∀ (X Y : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E),
        ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
        ASDAdjoint.SmoothOriginalSection E s →
        ASDClosedGraph.nativeCurvatureAction E A.val.val X Y s q =
          ASDAdjoint.AdjointFiber.toEnd _ (T ![X q,Y q]) (s q)
  have hAt : ∀ q : M, Face q := by
    intro q
    let I := 𝓘(ℝ, Model 4)
    let c := extChartAt (𝓡 4) q
    let z := c q
    let V := c.target ∩ c.symm ⁻¹' frameSet E q
    have hc : ContMDiffOn I (𝓡 4) ∞ c.symm c.target := contMDiffOn_extChartAt_symm q
    have hOpen : IsOpen c.target := isOpen_extChartAt_target q
    have hV : IsOpen V :=
      hc.continuousOn.isOpen_inter_preimage hOpen (frameSet_open E q)
    have hq : c.symm z = q := extChartAt_to_inv q
    have hz : z ∈ V := ⟨mem_extChartAt_target q, hq ▸ frameSet_self E q⟩
    have hInv (y : Model 4) (hy : y ∈ V) :
        (mfderiv I (𝓡 4) c.symm y).IsInvertible := by
      have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) (x := q) hy.1
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using h
    have hf : Face (c.symm z) := ⟨frameReferenceTwoForm E A q c.symm z,
      frameReferenceTwoForm_represents_at E A q c.symm V hV
        (hc.mono inter_subset_left) inter_subset_right hInv z hz⟩
    exact hq ▸ hf
  choose F hF using hAt
  exact ⟨F, fun X Y s hX hY hs q => hF q X Y s hX hY hs⟩



end ActualReferenceTwoForm

section AffineCurvature
open CovariantSobolev
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

set_option linter.style.haveILetI false in
private theorem actual_antisymmetric_first_jet (g : ASDGeometry.Metric G)
    (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
    (a : ASDAdjoint.CovariantTensor E 1) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    SmoothTensor ASDAdjoint.AdjointModel a →
    ∀ (X Y : ASDConfiguration.VectorField (G := G)),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ∀ q : ASDGeometry.Complement G,
        let cX := fun p => a p ![X p]
        let cY := fun p => a p ![Y p]
        jetAt ASDAdjoint.AdjointModel g D.val a 1 q ![X q,Y q] -
            jetAt ASDAdjoint.AdjointModel g D.val a 1 q ![Y q,X q] =
          D.val cY q (X q) - D.val cX q (Y q) -
            a q ![_root_.VectorField.mlieBracket (𝓡 4) X Y q] := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro ha X Y hX hY q
  have jet_formula (V W : ASDConfiguration.VectorField (G := G))
      (hV : ASDConfiguration.SmoothVectorField V) (hW : ASDConfiguration.SmoothVectorField W) :
      jetAt ASDAdjoint.AdjointModel g D.val a 1 q ![V q,W q] =
        D.val (fun p => a p ![W p]) q (V q) - a q ![leviCivitaFormula g W V q] := by
    have h₁ := congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D.val a ha q)
      ![V q,W q]
    have hSmoothAt (i : Fin 2) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun p => (⟨p, (![V,W] i) p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
      fin_cases i
      · exact (hV q).mdifferentiableAt (by simp)
      · exact (hW q).mdifferentiableAt (by simp)
    have h₂ := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g D.val a ha q
      ![V,W] hSmoothAt
    have heval : (fun i : Fin 2 => (![V,W] i) q) = ![V q,W q] := by
      funext i
      fin_cases i <;> rfl
    rw [heval, h₁] at h₂
    rw [← h₂]
    simp only [covariantStep, Fin.sum_univ_one]
    have hTail : (fun i : Fin 1 => (![V,W] i.succ)) = fun _ => W := by
      funext i
      fin_cases i
      rfl
    rw [hTail]
    have hUpdate (W₀ : ASDConfiguration.VectorField (G := G)) :
        Function.update (fun _ : Fin 1 => W) 0 W₀ = ![W₀] := by
      funext i
      fin_cases i
      simp
    rw [hUpdate]
    have hv (x : ASDGeometry.Complement G) (u : TangentSpace (𝓡 4) x) :
        (![u] : Fin 1 → TangentSpace (𝓡 4) x) = fun _ => u := by
      funext i
      fin_cases i
      rfl
    have hOne (Z : ASDConfiguration.VectorField (G := G)) :
        (![Z] : Fin 1 → ASDConfiguration.VectorField (G := G)) = fun _ => Z := by
      funext i
      fin_cases i
      rfl
    simp only [hOne, hv, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [jet_formula X Y hX hY, jet_formula Y X hY hX]
  have hs := LeviCivitaKoszul.torsion_free g q X Y
    ((hX q).mdifferentiableAt (by simp)) ((hY q).mdifferentiableAt (by simp))
  rw [← hs]
  have happly (v : TangentSpace (𝓡 4) q) :
      (a q).toContinuousLinearMap (fun _ => 0) 0 v = a q ![v] := by
    change a q (Function.update (fun _ => 0) 0 v) = _
    congr 1
    funext i
    fin_cases i
    simp
  have hsub (v w : TangentSpace (𝓡 4) q) : a q ![v - w] = a q ![v] - a q ![w] := by
    calc
      _ = (a q).toContinuousLinearMap (fun _ => 0) 0 (v-w) := (happly _).symm
      _ = _ := by rw [map_sub, happly, happly]
  rw [hsub]
  abel

set_option linter.style.haveILetI false in
private theorem actual_affine_cartan_action
    (g : ASDGeometry.Metric G) (A : ASDConfiguration.SmoothSU2Connection E)
    (D : ASDAdjoint.NativeAdjointConnection E J A.val.val) (a : ASDAdjoint.CovariantTensor E 1) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    SmoothTensor ASDAdjoint.AdjointModel a →
    ∀ (X Y : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ASDAdjoint.SmoothOriginalSection E s → ∀ q : ASDGeometry.Complement G,
      let tX := a q ![X q]
      let tY := a q ![Y q]
      let dt := jetAt ASDAdjoint.AdjointModel g D.val a 1 q ![X q,Y q] -
        jetAt ASDAdjoint.AdjointModel g D.val a 1 q ![Y q,X q]
      ASDClosedGraph.nativeCurvatureAction E (ASDAdjoint.addToConnection E A.val.val a) X Y s q =
        ASDClosedGraph.nativeCurvatureAction E A.val.val X Y s q +
          ASDAdjoint.AdjointFiber.toEnd _ dt (s q) +
          ASDAdjoint.AdjointFiber.toEnd _ tX (ASDAdjoint.AdjointFiber.toEnd _ tY (s q)) -
          ASDAdjoint.AdjointFiber.toEnd _ tY (ASDAdjoint.AdjointFiber.toEnd _ tX (s q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := originalFiberSmooth E
  intro ha X Y s hX hY hs q
  let pA := A.val.val
  let T (Z : ASDConfiguration.VectorField (G := G)) : ASDAdjoint.Section E :=
    fun p => a p (fun _ => Z p)
  let W (Z : ASDConfiguration.VectorField (G := G)) : ASDAdjoint.OriginalSection E :=
    fun p => ASDAdjoint.AdjointFiber.toEnd _ (T Z p) (s p)
  let S (Z : ASDConfiguration.VectorField (G := G)) : ASDAdjoint.OriginalSection E :=
    fun p => pA s p (Z p)
  have hT (Z : ASDConfiguration.VectorField (G := G)) (hZ : ASDConfiguration.SmoothVectorField Z) :
      ASDAdjoint.SmoothSection E J (T Z) := by
    have h := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J a ha univ isOpen_univ
      (fun _ => Z) (fun _ => hZ.contMDiffOn)
    rw [contMDiffOn_univ] at h
    intro p
    exact h p
  have hW (Z : ASDConfiguration.VectorField (G := G)) (hZ : ASDConfiguration.SmoothVectorField Z) :
      ASDAdjoint.SmoothOriginalSection E (W Z) := by
    have h := J.inclusion_smooth.comp (hT Z hZ)
    intro p
    exact (h p).clm_bundle_apply (hs p)
  have hS (Z : ASDConfiguration.VectorField (G := G)) (hZ : ASDConfiguration.SmoothVectorField Z) :
      ASDAdjoint.SmoothOriginalSection E (S Z) := by
    have h := A.val.property.contMDiff.contMDiff (σ := s) (by simpa using hs.contMDiffOn)
    intro p
    exact ((h p (mem_univ p)).contMDiffAt Filter.univ_mem).clm_bundle_apply (hZ p)
  have hInner (Z : ASDConfiguration.VectorField (G := G)) :
      (fun p => ASDAdjoint.addToConnection E pA a s p (Z p)) = S Z + W Z := by
    funext p
    exact ASDAdjoint.addToConnection_apply E pA a s p (Z p)
  have hD (Z Q : ASDConfiguration.VectorField (G := G)) (hZ : ASDConfiguration.SmoothVectorField Z) :
      pA (W Z) q (Q q) = ASDAdjoint.AdjointFiber.toEnd _ (D.val (T Z) q (Q q)) (s q) +
        ASDAdjoint.AdjointFiber.toEnd _ (T Z q) (pA s q (Q q)) := by
    apply eq_add_of_sub_eq
    exact (D.property.2 (T Z) s (hT Z hZ) hs q (Q q)).symm
  have hOuter (Z Q : ASDConfiguration.VectorField (G := G)) (hZ : ASDConfiguration.SmoothVectorField Z) :
      ASDAdjoint.addToConnection E pA a (fun p => ASDAdjoint.addToConnection E pA a s p (Z p)) q (Q q) =
        pA (S Z) q (Q q) + ASDAdjoint.AdjointFiber.toEnd _ (D.val (T Z) q (Q q)) (s q) +
        ASDAdjoint.AdjointFiber.toEnd _ (T Z q) (S Q q) +
        ASDAdjoint.AdjointFiber.toEnd _ (T Q q) (S Z q) +
        ASDAdjoint.AdjointFiber.toEnd _ (T Q q) (W Z q) := by
    rw [hInner, ASDAdjoint.addToConnection_apply,
      pA.isCovariantDerivativeOnUniv.add (((hS Z hZ) q).mdifferentiableAt (by simp))
        (((hW Z hZ) q).mdifferentiableAt (by simp)) (mem_univ q)]
    simp only [add_apply, Pi.add_apply, map_add]
    rw [hD Z Q hZ]
    change pA (S Z) q (Q q) + (_ + ASDAdjoint.AdjointFiber.toEnd _ (T Z q) (S Q q)) +
      (ASDAdjoint.AdjointFiber.toEnd _ (T Q q) (S Z q) + ASDAdjoint.AdjointFiber.toEnd _ (T Q q) (W Z q)) = _
    abel
  unfold ASDClosedGraph.nativeCurvatureAction
  rw [hOuter Y X hY, hOuter X Y hX, ASDAdjoint.addToConnection_apply]
  rw [actual_antisymmetric_first_jet E J g pA D a ha X Y hX hY q]
  have hv (v : TangentSpace (𝓡 4) q) : (![v] : Fin 1 → TangentSpace (𝓡 4) q) = fun _ => v := by
    funext i
    fin_cases i
    rfl
  simp only [hv]
  let L := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
  let w := _root_.VectorField.mlieBracket (𝓡 4) X Y q
  change
    (pA (S Y) q (X q) + L (D.val (T Y) q (X q)) (s q) + L (T Y q) (S X q) +
      L (T X q) (S Y q) + L (T X q) (W Y q)) -
    (pA (S X) q (Y q) + L (D.val (T X) q (Y q)) (s q) + L (T X q) (S Y q) +
      L (T Y q) (S X q) + L (T Y q) (W X q)) - (pA s q w + L (a q (fun _ => w)) (s q)) =
    (pA (S Y) q (X q) - pA (S X) q (Y q) - pA s q w) +
      L (D.val (T Y) q (X q) - D.val (T X) q (Y q) - a q (fun _ => w)) (s q) +
      L (T X q) (W Y q) - L (T Y q) (W X q)
  simp only [map_sub, sub_apply]
  abel

end AffineCurvature

set_option linter.style.haveILetI false in
theorem the_same_original_reference_curvature_and_affine_connection_have_their_literal_cartan_action :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  ∃ Fref : ASDClosedGraph.TwoForm E,
    ASDClosedGraph.CurvatureRepresents E A Fref ∧
    (∀ F' : ASDClosedGraph.TwoForm E, ASDClosedGraph.CurvatureRepresents E A F' → F' = Fref) ∧
    ∀ (a : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
      ∀ (X Y : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E),
        ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
        ASDAdjoint.SmoothOriginalSection E s → ∀ q : ASDGeometry.Complement G,
        let tX := a q ![X q];
        let tY := a q ![Y q];
        let dt := CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val a 1 q ![X q,Y q] -
          CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val a 1 q ![Y q,X q];
        ASDClosedGraph.nativeCurvatureAction E (ASDAdjoint.addToConnection E A a) X Y s q =
          ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![X q,Y q]) (s q) +
            ASDAdjoint.AdjointFiber.toEnd _ dt (s q) +
            ASDAdjoint.AdjointFiber.toEnd _ tX (ASDAdjoint.AdjointFiber.toEnd _ tY (s q)) -
            ASDAdjoint.AdjointFiber.toEnd _ tY (ASDAdjoint.AdjointFiber.toEnd _ tX (s q)) := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨Fref, hFref⟩ := original_reference_has_its_curvature S.bundle S.reference
  refine ⟨Fref, hFref, ?_, ?_⟩
  · intro F' hF'
    exact curvature_unique S.bundle S.reference.val.val F' Fref hF' hFref
  · intro a ha X Y s hX hY hs q
    have h := actual_affine_cartan_action S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint a ha X Y s hX hY hs q
    rw [hFref X Y s hX hY hs q] at h
    exact h

end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
