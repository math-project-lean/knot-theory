import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredWeakFirstJetsExtendAcrossTheActualDeletedAxis
import KnotHolonomy.ProofExecution20261113.OriginalASDActualAngularGraphHasBoundedArclengthH1TimeProfiles

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.Dots.Development.SingularAnalysis.SpatialHessian

namespace KnotHolonomy.ProofExecution20261113.OriginalASDArclengthSpaceTimeHasItsActualAmbientFourCoordinates

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1267:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8622aaf8cc27_B1267_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev TimeSpatial := WithLp 2 (ℝ × Spatial)
private abbrev Ambient4 := Model 4
private abbrev index4 : Fin 1 ⊕ Fin 3 ≃ Fin 4 := finSumFinEquiv

private def productBasis : OrthonormalBasis (Fin 1 ⊕ Fin 3) ℝ TimeSpatial :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).prod (EuclideanSpace.basisFun (Fin 3) ℝ)

private def actualCoordinates : TimeSpatial ≃ₗᵢ[ℝ] Ambient4 :=
  productBasis.repr.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ index4)

private theorem actualCoordinates_index (z : TimeSpatial) (i : Fin 1 ⊕ Fin 3) :
    (actualCoordinates z).ofLp (index4 i) = (productBasis.repr z).ofLp i := by
  simp only [actualCoordinates, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', Equiv.coe_fn_mk,
    Equiv.symm_apply_apply]

private theorem actualCoordinates_time (z : TimeSpatial) :
    (actualCoordinates z).ofLp 0 = z.ofLp.1 := by
  have h := actualCoordinates_index z (Sum.inl (0 : Fin 1))
  change (actualCoordinates z).ofLp 0 = (productBasis.repr z) (Sum.inl 0) at h
  have hTimeBasis : productBasis (Sum.inl 0) = WithLp.toLp 2 ((1 : ℝ),(0 : Spatial)) := by
    exact (OrthonormalBasis.prod_apply (OrthonormalBasis.singleton (Fin 1) ℝ)
      (EuclideanSpace.basisFun (Fin 3) ℝ) (Sum.inl (0 : Fin 1))).trans (by
        simp only [Sum.elim_inl, Function.comp_apply, OrthonormalBasis.singleton_apply,
          LinearMap.inl_apply])
  rw [h, OrthonormalBasis.repr_apply_apply, hTimeBasis, WithLp.prod_inner_apply]
  simp

private theorem actualCoordinates_space (z : TimeSpatial) (j : Fin 3) :
    (actualCoordinates z).ofLp j.succ = z.ofLp.2.ofLp j := by
  have he : index4 (Sum.inr j) = j.succ := by
    apply Fin.ext
    change 1 + j.val = j.val + 1
    omega
  rw [← he, actualCoordinates_index]
  change (productBasis.repr z) (Sum.inr j) = _
  have hSpaceBasis : productBasis (Sum.inr j) =
      WithLp.toLp 2 ((0 : ℝ),EuclideanSpace.basisFun (Fin 3) ℝ j) := by
    exact OrthonormalBasis.prod_apply (OrthonormalBasis.singleton (Fin 1) ℝ)
      (EuclideanSpace.basisFun (Fin 3) ℝ) (Sum.inr j)
  rw [OrthonormalBasis.repr_apply_apply, hSpaceBasis, WithLp.prod_inner_apply]
  simpa using ((EuclideanSpace.basisFun (Fin 3) ℝ).repr_apply_apply z.ofLp.2 j).symm

private abbrev lineDirection : Fin 4 → TimeSpatial :=
  Fin.cases (WithLp.toLp 2 (1,(0 : Spatial)))
    (fun j => WithLp.toLp 2 ((0 : ℝ),EuclideanSpace.single j (1 : ℝ)))

private abbrev ambientDirection (i : Fin 4) : Ambient4 := EuclideanSpace.single i (1 : ℝ)

private theorem actualCoordinates_direction (i : Fin 4) :
    actualCoordinates (lineDirection i) = ambientDirection i := by
  apply PiLp.ext
  intro k
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun k => ?_) k
    · simp [lineDirection, ambientDirection, actualCoordinates_time]
    · simp [lineDirection, ambientDirection, actualCoordinates_space]
  · refine Fin.cases ?_ (fun k => ?_) k
    · simp [lineDirection, ambientDirection, actualCoordinates_time]
    · simp [lineDirection, ambientDirection, actualCoordinates_space]

private theorem normal_projection_values (x : Ambient4) :
    ASDGeometry.normalProjection x = (WithLp.toLp 2 ![x.ofLp 2,x.ofLp 3] : Model 2) := by
  have h (i : Fin 4) : inner ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i) x = x.ofLp i :=
    ((EuclideanSpace.basisFun (Fin 4) ℝ).repr_apply_apply x i).symm
  simp only [ASDGeometry.normalProjection, add_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, h]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

run_cmd recordBoundary "SAME_TIME_LONGITUDE_NORMAL_COORDINATES"

private theorem test_pullback {X Y F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (E : X ≃ₗᵢ[ℝ] Y) (U : Set X) (v : Y → F) :
    (ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ E '' U) ↔
      (ContDiff ℝ ∞ (v ∘ E) ∧ HasCompactSupport (v ∘ E) ∧ tsupport (v ∘ E) ⊆ U) := by
  constructor
  · rintro ⟨hs,hc,ht⟩
    refine ⟨hs.comp E.toContinuousLinearEquiv.contDiff,hc.comp_homeomorph E.toHomeomorph,?_⟩
    have hT : tsupport (v ∘ E) = E ⁻¹' tsupport v :=
      tsupport_comp_eq_preimage v E.toHomeomorph
    rw [hT]
    intro x hx
    obtain ⟨y,hy,hEq⟩ := ht hx
    exact E.injective hEq ▸ hy
  · rintro ⟨hs,hc,ht⟩
    have he : (v ∘ E) ∘ E.symm = v := by ext y; simp
    rw [← he]
    refine ⟨hs.comp E.symm.toContinuousLinearEquiv.contDiff,
      hc.comp_homeomorph E.symm.toHomeomorph,?_⟩
    have hT : tsupport ((v ∘ E) ∘ E.symm) = E.symm ⁻¹' tsupport (v ∘ E) :=
      tsupport_comp_eq_preimage (v ∘ E) E.symm.toHomeomorph
    rw [hT]
    intro y hy
    exact ⟨E.symm y,ht hy,E.apply_symm_apply y⟩

private theorem derivative_pullback {X Y F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (E : X ≃ₗᵢ[ℝ] Y) {v : Y → F}
    (hv : ContDiff ℝ ∞ v) (x d : X) :
    fderiv ℝ (v ∘ E) x d = fderiv ℝ v (E x) (E d) := by
  have hf := (hv.differentiable (by simp) (E x)).hasFDerivAt
  have hE := E.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := x)
  exact congrArg (fun D : X →L[ℝ] F => D d) (hf.comp x hE).fderiv

run_cmd recordBoundary "SAME_TOPOLOGICAL_SUPPORT_AND_DIRECTIONAL_CHAIN_RULE"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_actual_arclength_time_product_is_the_same_ambient_weak_jet_chart :
let V := Model 4;
let Z := WithLp 2 (ℝ × Spatial);
let raw : Z → ℝ × Spatial := WithLp.ofLp;
let tz := (volume : Measure ℝ).prod (volume : Measure Spatial);
let mz := (volume : Measure Z);
let mv := (volume : Measure V);
let das := fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ);
let dZ : Fin 4 → Z := Fin.cases (WithLp.toLp 2 (1, (0 : Spatial)))
  (fun j => WithLp.toLp 2 ((0 : ℝ), das j));
let dV := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
let AX : Set V := {x | ASDGeometry.normalProjection x = 0};
MeasurePreserving raw mz tz ∧
∃ E : Z ≃ₗᵢ[ℝ] V,
  (∀ z : Z, (E z).ofLp 0 = (raw z).1 ∧
    ∀ j : Fin 3, (E z).ofLp j.succ = (raw z).2.ofLp j) ∧
  (∀ i : Fin 4, E (dZ i) = dV i) ∧
  (∀ z : Z, ASDGeometry.normalProjection (E z) =
    (WithLp.toLp 2 ![(raw z).2.ofLp 1,(raw z).2.ofLp 2] : Model 2)) ∧
  MeasurePreserving E mz mv ∧
  mz (E ⁻¹' AX) = 0 ∧
  ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F],
    ∀ (U : Set Z), IsOpen U →
      let W := E '' U;
      let m := mz.restrict U;
      let n := mv.restrict W;
      let SourceTest := fun v : Z → F =>
        ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U;
      let DestTest := fun v : V → F =>
        ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W;
      IsOpen W ∧ MeasurePreserving E m n ∧
      (∀ (v : V → F), DestTest v ↔ SourceTest (v ∘ E)) ∧
      (∀ (v : V → F), DestTest v → ∀ (i : Fin 4) (z : Z),
        fderiv ℝ (v ∘ E) z (dZ i) = fderiv ℝ v (E z) (dV i)) ∧
      ∀ (u : Z → F) (du : Fin 4 → Z → F),
        MemLp u 2 m → (∀ i, MemLp (du i) 2 m) →
        let v := u ∘ E.symm;
        let dv := fun i => du i ∘ E.symm;
        MemLp v 2 n ∧ (∀ i, MemLp (dv i) 2 n) ∧
        ((∀ (i : Fin 4) (ψ : Z → F), SourceTest ψ →
          (∫ z : Z, inner ℝ (du i z) (ψ z) ∂m) =
            -(∫ z : Z, inner ℝ (u z) (fderiv ℝ ψ z (dZ i)) ∂m)) ↔
        (∀ (i : Fin 4) (ψ : V → F), DestTest ψ →
          (∫ x : V, inner ℝ (dv i x) (ψ x) ∂n) =
            -(∫ x : V, inner ℝ (v x) (fderiv ℝ ψ x (dV i)) ∂n))) := by
  intro V Z raw tz mz mv das dZ dV AX
  have hRaw : MeasurePreserving raw mz tz := WithLp.volume_preserving_ofLp ℝ Spatial
  let E : Z ≃ₗᵢ[ℝ] V := actualCoordinates
  have hCoordinate (z : Z) :
      (E z).ofLp 0 = (raw z).1 ∧ ∀ j : Fin 3, (E z).ofLp j.succ = (raw z).2.ofLp j :=
    ⟨actualCoordinates_time z,actualCoordinates_space z⟩
  have hDir (i : Fin 4) : E (dZ i) = dV i := actualCoordinates_direction i
  have hNormal (z : Z) : ASDGeometry.normalProjection (E z) =
      (WithLp.toLp 2 ![(raw z).2.ofLp 1,(raw z).2.ofLp 2] : Model 2) := by
    have h2 : (E z).ofLp (2 : Fin 4) = (raw z).2.ofLp 1 := (hCoordinate z).2 1
    have h3 : (E z).ofLp (3 : Fin 4) = (raw z).2.ofLp 2 := (hCoordinate z).2 2
    rw [normal_projection_values, h2, h3]
  have hPres : MeasurePreserving E mz mv := E.measurePreserving
  have hAX : MeasurableSet AX :=
    (isClosed_eq ASDGeometry.normalProjection.continuous continuous_const).measurableSet
  have hAxis : mv AX = 0 :=
    (OriginalASDMeasuredWeakFirstJetsExtendAcrossTheActualDeletedAxis.the_actual_deleted_axis_does_not_change_the_measured_weak_first_chart_jets.{u}).1
  have hPreAxis : mz (E ⁻¹' AX) = 0 :=
    (hPres.measure_preimage hAX.nullMeasurableSet).trans hAxis
  run_tac liftM (recordBoundary "ORIGINAL_AMBIENT_AND_PRODUCT_HAAR_AND_NULL_AXIS")
  refine ⟨hRaw,E,hCoordinate,hDir,hNormal,hPres,hPreAxis,?_⟩
  intro F iF jF kF U hU W m n SourceTest DestTest
  let em := E.toMeasurableEquiv
  have hW : IsOpen W := E.toHomeomorph.isOpenMap U hU
  have hm : MeasurePreserving E m n := hPres.restrict_image_emb em.measurableEmbedding U
  have hSymm : MeasurePreserving E.symm n m := hm.symm em
  have hTest (v : V → F) : DestTest v ↔ SourceTest (v ∘ E) := test_pullback E U v
  have hDeriv (v : V → F) (hv : DestTest v) (i : Fin 4) (z : Z) :
      fderiv ℝ (v ∘ E) z (dZ i) = fderiv ℝ v (E z) (dV i) :=
    (derivative_pullback E hv.1 z (dZ i)).trans (congrArg (fderiv ℝ v (E z)) (hDir i))
  refine ⟨hW,hm,hTest,hDeriv,?_⟩
  intro u du hu hdu v dv
  refine ⟨hu.comp_measurePreserving hSymm,fun i => (hdu i).comp_measurePreserving hSymm,?_⟩
  have hPair (i : Fin 4) (ψ : V → F) :
      (∫ z : Z, inner ℝ (du i z) ((ψ ∘ E) z) ∂m) =
       ∫ x : V, inner ℝ (dv i x) (ψ x) ∂n := by
    simpa only [dv, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using
      hm.integral_comp em.measurableEmbedding (fun x : V => inner ℝ (dv i x) (ψ x))
  have hPairD (i : Fin 4) (ψ : V → F) (hψ : DestTest ψ) :
      (∫ z : Z, inner ℝ (u z) (fderiv ℝ (ψ ∘ E) z (dZ i)) ∂m) =
       ∫ x : V, inner ℝ (v x) (fderiv ℝ ψ x (dV i)) ∂n := by
    calc
      _ = ∫ z : Z, inner ℝ (v (E z)) (fderiv ℝ ψ (E z) (dV i)) ∂m := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by
          change inner ℝ (u z) (fderiv ℝ (ψ ∘ E) z (dZ i)) =
            inner ℝ (v (E z)) (fderiv ℝ ψ (E z) (dV i))
          rw [hDeriv ψ hψ i z]
          simp only [v, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
      _ = _ := hm.integral_comp em.measurableEmbedding
        (fun x : V => inner ℝ (v x) (fderiv ℝ ψ x (dV i)))
  constructor
  · intro hs i ψ hψ
    rw [← hPair i ψ, ← hPairD i ψ hψ]
    exact hs i (ψ ∘ E) ((hTest ψ).mp hψ)
  · intro hd i ψ hψ
    let θ : V → F := ψ ∘ E.symm
    have hEq : θ ∘ E = ψ := by ext z; simp [θ]
    have hθ : DestTest θ := (hTest θ).mpr (hEq.symm ▸ hψ)
    have h := hd i θ hθ
    rw [← hPair i θ, ← hPairD i θ hθ, hEq] at h
    exact h

run_cmd recordBoundary "SAME_RESTRICTED_HAAR_AND_BIDIRECTIONAL_PAIRINGS"

end KnotHolonomy.ProofExecution20261113.OriginalASDArclengthSpaceTimeHasItsActualAmbientFourCoordinates
