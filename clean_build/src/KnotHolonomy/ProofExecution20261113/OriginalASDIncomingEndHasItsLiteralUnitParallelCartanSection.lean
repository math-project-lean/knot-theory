import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientEndAdjointGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarEndL2HasItsLiteralBoundaryColors

noncomputable section
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDIncomingEndHasItsLiteralUnitParallelCartanSection

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1132:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ebea70de465d_B1132_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Analysis.SU2AngularConnection

private theorem model_end_matrix_apply (T : ASDAdjoint.AdjointModel) (x : SU2Model) (i : Fin 2) :
    ASDAdjoint.AdjointFiber.toEnd SU2Model T x i =
      ∑ j : Fin 2, ASDAdjoint.modelMatrix T i j * x j := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let A := ASDAdjoint.AdjointFiber.toEnd SU2Model T
  let ev := PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin 2 => ℂ) i
  have hx : ∑ j : Fin 2, x j • b j = x := by
    simpa only [b,EuclideanSpace.basisFun_repr] using b.sum_repr x
  calc
    A x i = ev (A (∑ j : Fin 2, x j • b j)) :=
      congrArg (fun y => ev (A y)) hx.symm
    _ = _ := by
      rw [map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,map_smul]
      change x j * ASDAdjoint.modelMatrix T i j = _
      exact mul_comm _ _

private theorem scaled_model_matrix_apply (T : ASDAdjoint.AdjointModel) (c : ℝ) (x : SU2Model) :
    (WithLp.toLp 2 (fun i : Fin 2 => ∑ j : Fin 2, (c • ASDAdjoint.modelMatrix T) i j * x j) :
      SU2Model) = (c : ℂ) • ASDAdjoint.AdjointFiber.toEnd SU2Model T x := by
  apply PiLp.ext
  intro i
  rw [PiLp.smul_apply,model_end_matrix_apply]
  change (∑ j : Fin 2, (c • ASDAdjoint.modelMatrix T) i j * x j) =
    (c : ℂ) * ∑ j : Fin 2, ASDAdjoint.modelMatrix T i j * x j
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change ((c : ℂ) * ASDAdjoint.modelMatrix T i j) * x j =
    (c : ℂ) * (ASDAdjoint.modelMatrix T i j * x j)
  exact mul_assoc _ _ _

run_cmd recordBoundary "LITERAL_ADJOINT_MATRIX_AND_SCALE_ACTION"

set_option linter.unusedTactic false in
theorem the_actual_incoming_framing_supplies_its_unit_parallel_cartan :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun z : cyl => ASDGeometry.openEndMap (d := disk) false z ∉ Set.range (Completion.surfaceMap disk);
  let EndK := ASDGeometry.endKnot (K := K) false;
  let color := FixedCone.referenceColor;
  let target := KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelIdentification.val.symm color;
  S.GeometryConditions →
  (∀ (p : Complement EndK) (v : TangentSpace (𝓡 3) p), ∃ c : ℝ,
    (S.boundary false).val p v = c • KnotHolonomy.Analysis.SU2AngularConnection.H) →
  ∀ region : Set P, IsOpen region →
    (∀ q, q ∈ region ↔ ∃ (z : cyl) (hz : off z),
      1 < z.2.val ∧ ASDGeometry.endPoint G false z hz = q) →
    ∃ ζ : ASDAdjoint.CovariantTensor S.bundle 0,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) region ∧
      (∀ q ∈ region, ‖ζ q 0‖ = 1 ∧
        KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient S.bundle false q (ζ q 0) = target ∧
        ∀ v : TangentSpace (𝓡 4) q,
          CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val ζ
            1 q (fun _ => v) = 0) ∧
      (∀ q ∉ region, ζ q 0 = 0) ∧
      ∀ (z : cyl) (hz : off z), 1 < z.2.val →
        let q := ASDGeometry.endPoint G false z hz;
        let beta := SU2HilbertTrace.toActual color;
        ∀ v : S.bundle.Fiber q,
          ASDReference.endCoefficient S.bundle false q (ASDAdjoint.AdjointFiber.toEnd _ (ζ q 0) v) =
            (WithLp.toLp 2 (fun i : Fin 2 => ∑ j : Fin 2,
              beta.val i j * (ASDReference.endCoefficient S.bundle false q v) j) : ASDSectors.SU2Model)

    := by
  classical
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro cyl off EndK color target hS hCartan region hOpen hRegion
  let E := S.bundle
  let L (q : P) := originalActualAdjointEndCoefficientLinear E false q
  have hInv (q : P) (hq : q ∈ region) : (L q).IsInvertible := by
    obtain ⟨z,hz,_,rfl⟩ := (hRegion q).mp hq
    exact original_actual_adjoint_end_coefficient_linear_isInvertible E false z hz
  let σ : ASDAdjoint.Section E := fun q =>
    if q ∈ region then (L q).inverse target else 0
  let ζ : ASDAdjoint.CovariantTensor E 0 := fun q =>
    ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) q) (σ q)
  have hLinearValue (q : P) (x : ASDAdjoint.Fiber E q) :
      L q x = originalActualAdjointEndCoefficient E false q x :=
    original_actual_adjoint_end_coefficient_linear_full_value E false q x
  have hReadLinear (q : P) (hq : q ∈ region) : L q (σ q) = target := by
    change L q (if q ∈ region then (L q).inverse target else 0) = target
    rw [ite_eq_left hq]
    exact (hInv q hq).self_apply_inverse target
  have hRead (q : P) (hq : q ∈ region) :
      originalActualAdjointEndCoefficient E false q (σ q) = target :=
    (hLinearValue q (σ q)).symm.trans (hReadLinear q hq)
  let modelAct := ASDAdjoint.AdjointFiber.realEndInclusion SU2Model target
  let adjAct := ASDAdjoint.AdjointFiber.toEnd SU2Model target
  have hTargetMatrix : ASDAdjoint.modelMatrix target = (SU2HilbertTrace.toActual color).val := by
    let I := KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelIdentification.val
    have h := KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelIdentification_full_value target
    change SU2HilbertTrace.toMatrix (I (I.symm color)) = ASDAdjoint.modelMatrix target at h
    rw [I.apply_symm_apply] at h
    exact h.symm
  have hMatrixH : ASDAdjoint.modelMatrix target = KnotHolonomy.Analysis.SU2AngularConnection.H := by
    have hColor : (SU2HilbertTrace.toActual color).val = KnotHolonomy.Analysis.SU2AngularConnection.H := by
      change (SU2HilbertTrace.toActual
        (SU2HilbertTrace.toActual.symm (⟨KnotHolonomy.Analysis.SU2AngularConnection.H,H_mem_su2⟩ : su2))).val =
          KnotHolonomy.Analysis.SU2AngularConnection.H
      rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hTargetMatrix.trans hColor
  run_tac liftM (recordBoundary "ACTUAL_POINTWISE_INVERSE_AND_FIXED_CARTAN_COLOR")

  have hGerm (z : cyl) (hz : off z) (ht : 1 < z.2.val) :
      let q := ASDGeometry.endPoint G false z hz
      ∃ τ : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E S.adjoint τ ∧
        (∀ᶠ p in 𝓝 q, σ p = τ p) ∧
        originalActualAdjointEndSection E false τ =ᶠ[𝓝 z] (fun _ => modelAct) := by
    intro q
    have hq : q ∈ region := (hRegion q).mpr ⟨z,hz,ht,rfl⟩
    obtain ⟨τ,hτ,hCoeff⟩ :=
      original_actual_smooth_end_coefficient_has_global_section_germ E S.adjoint false z hz
        region hOpen hq (fun _ => target) contMDiff_const.contMDiffOn
    refine ⟨τ,hτ,?_,?_⟩
    · filter_upwards [hOpen.mem_nhds hq,hCoeff] with p hp hc
      apply (hInv p hp).injective
      exact (hReadLinear p hp).trans (hc.symm.trans (hLinearValue p (τ p)).symm)
    · obtain ⟨W,F,hW,hzW,hF,hFdiff,_⟩ :=
        original_actual_end_has_same_complement_smooth_local_map G false z hz
      have hFz : F z = q := Subtype.ext (hF z hzW)
      have hFt : Tendsto F (𝓝 z) (𝓝 q) := hFz ▸ (hFdiff z hzW).continuousAt
      filter_upwards [hW.mem_nhds hzW,hFt.eventually hCoeff] with p hp hc
      have hpOff : off p := by
        change ASDGeometry.openEndMap (d := disk) false p ∉ Set.range (Completion.surfaceMap disk)
        rw [← hF p hp]
        exact (F p).property
      have he : ASDGeometry.endPoint G false p hpOff = F p := Subtype.ext (hF p hp).symm
      change originalActualAdjointEndSection E false τ p = modelAct
      rw [← original_actual_end_adjoint_coefficient_recovers_endSection E false τ p hpOff,he]
      change originalActualAdjointEndCoefficient E false (F p) (τ (F p)) = target at hc
      rw [hc]
  have hSmoothAt (q : P) (hq : q ∈ region) :
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun p => (⟨p,σ p⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q := by
    obtain ⟨z,hz,ht,rfl⟩ := (hRegion q).mp hq
    obtain ⟨τ,hτ,hστ,_⟩ := hGerm z hz ht
    exact (hτ _).congr_of_eventuallyEq (hστ.mono fun p he =>
      congrArg (fun v => (⟨p,v⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) he)
  run_tac liftM (recordBoundary "SAME_NATIVE_SECTION_AND_CONSTANT_CARTAN_GERM")

  have hParallel (z : cyl) (hz : off z) (ht : 1 < z.2.val) :
      let q := ASDGeometry.endPoint G false z hz
      ∀ v : TangentSpace (𝓡 4) q, S.nativeAdjoint.val σ q v = 0 := by
    intro q v
    have hq : q ∈ region := (hRegion q).mpr ⟨z,hz,ht,rfl⟩
    obtain ⟨τ,hτ,hστ,hEnd⟩ := hGerm z hz ht
    have hLocal : S.nativeAdjoint.val σ q = S.nativeAdjoint.val τ q :=
      S.nativeAdjoint.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        ((hSmoothAt q hq).mdifferentiableAt (by simp)) ((hτ q).mdifferentiableAt (by simp))
        univ_mem hστ
    obtain ⟨lift,hLift⟩ := original_actual_endVector_is_continuous_linear_equivalence G false z hz
    let w := lift.symm v
    have hw : ASDGeometry.endVector G false z hz w = v :=
      (hLift w).symm.trans (lift.apply_symm_apply v)
    rw [hLocal,← hw]
    let B := originalActualBoundaryEndAction G S.boundary false z hz w
    obtain ⟨c,hc⟩ := hCartan (ASDGeometry.endBoundaryPoint G false z hz)
      (ASDGeometry.endSpatialVector G false z hz w)
    have hScale (x : SU2Model) : B x = (c : ℂ) • adjAct x := by
      change (WithLp.toLp 2 (fun i : Fin 2 => ∑ j : Fin 2,
        ((S.boundary false).val (ASDGeometry.endBoundaryPoint G false z hz)
          (ASDGeometry.endSpatialVector G false z hz w)) i j * x j) : SU2Model) = _
      rw [hc,← hMatrixH]
      exact scaled_model_matrix_apply target c x
    have hComm (x : SU2Model) : B (modelAct x) = modelAct (B x) := calc
      B (modelAct x) = (c : ℂ) • adjAct (adjAct x) := hScale (adjAct x)
      _ = adjAct ((c : ℂ) • adjAct x) := (adjAct.map_smul (c : ℂ) _).symm
      _ = modelAct (B x) := congrArg (fun y => adjAct y) (hScale x).symm
    have hDend : mvfderiv Completion.ambientEndModel
        (originalActualAdjointEndSection E false τ) z = 0 := by
      rw [original_cylinder_mvfderiv_eq_of_adjoint_endomorphism_germ hEnd,mvfderiv_const]
    have hVal : originalActualAdjointEndSection E false τ z = modelAct := hEnd.eq_of_nhds
    let dσ := S.nativeAdjoint.val τ q (ASDGeometry.endVector G false z hz w)
    have hEndZero : originalActualEndomorphismCoefficient E false q dσ = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      have h := original_actual_native_adjoint_end_coefficient_formula
        E S.adjoint S.boundary S.reference hS.ends S.nativeAdjoint false τ hτ z ht hz w x
      rw [hDend,hVal] at h
      change originalActualEndomorphismCoefficient E false q dσ x =
        (0 : TangentSpace Completion.ambientEndModel z →L[ℝ] (SU2Model →L[ℝ] SU2Model)) w x +
          B (modelAct x) - modelAct (B x) at h
      simpa only [zero_apply,zero_add,hComm x,sub_self] using h
    have hZero : originalActualAdjointEndCoefficient E false q dσ = 0 := by
      unfold originalActualAdjointEndCoefficient
      rw [hEndZero]
      simp
    apply (hInv q hq).injective
    rw [hLinearValue,map_zero]
    exact hZero
  run_tac liftM (recordBoundary "ORIGINAL_NATIVE_DERIVATIVE_ZERO_ON_ALL_PHYSICAL_TANGENTS")

  refine ⟨ζ,?_,?_,?_,?_⟩
  · intro q hq
    exact (hSmoothAt q hq).contMDiffWithinAt
  · intro q hq
    obtain ⟨z,hz,ht,rfl⟩ := (hRegion q).mp hq
    let q := ASDGeometry.endPoint G false z hz
    have hq : q ∈ region := (hRegion q).mpr ⟨z,hz,ht,rfl⟩
    have hσNorm : ‖σ q‖ = 1 := by
      obtain ⟨A,hA⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value E false z hz
      have hAV : A (σ q) = target := (hA (σ q)).symm.trans (hRead q hq)
      calc
        ‖σ q‖ = ‖A (σ q)‖ := (A.norm_map _).symm
        _ = ‖target‖ := congrArg norm hAV
        _ = ‖color‖ :=
          (KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelIdentification.val.symm).norm_map _
        _ = 1 := referenceColor_norm
    refine ⟨hσNorm,hRead q hq,?_⟩
    intro v
    rw [original_adjoint_scalar_first_native_jet_value E S.adjoint S.metricData.metric
      S.nativeAdjoint.val ζ q v]
    exact hParallel z hz ht v
  · intro q hq
    change (if q ∈ region then (L q).inverse target else 0) = 0
    exact ite_eq_right hq
  · intro z hz ht q beta v
    have hq : q ∈ region := (hRegion q).mpr ⟨z,hz,ht,rfl⟩
    have hBase : q.val ∈ E.inner.baseSet := by
      let ep : UnitS3 × Completion.EndTime := (z.1,Completion.positiveTimeToEndTime z.2)
      exact E.inner_end ⟨ep,rfl⟩
    have hAct (x : SU2Model) :
        originalActualEndomorphismCoefficient E false q (σ q) x = adjAct x := by
      have h := original_actual_end_adjoint_coefficient_recovers_endSection E false σ z hz
      rw [hRead q hq] at h
      have hz' : ASDGeometry.openEndMap (d := disk) false z ∉ range (Completion.surfaceMap disk) := hz
      have hBranch : originalActualAdjointEndSection E false σ z =
          (originalActualEndomorphismCoefficient E false q (σ q)).restrictScalars ℝ := by
        unfold originalActualAdjointEndSection
        rw [dite_eq_left hz']
      rw [hBranch] at h
      exact (congrArg (fun M : SU2Model →L[ℝ] SU2Model => M x) h).symm
    let x := ASDReference.endCoefficient E false q v
    have hConj :
        originalActualEndomorphismCoefficient E false q (σ q) x =
          ASDReference.endCoefficient E false q (ASDAdjoint.AdjointFiber.toEnd _ (σ q) v) := by
      rw [original_actual_endomorphism_coefficient_full_value E false q hBase (σ q),
        original_actual_end_framing_inverse_value E false q hBase v]
    change ASDReference.endCoefficient E false q (ASDAdjoint.AdjointFiber.toEnd _ (σ q) v) = _
    rw [← hConj,hAct]
    apply PiLp.ext
    intro i
    exact (model_end_matrix_apply target x i).trans (by rw [hTargetMatrix])

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDIncomingEndHasItsLiteralUnitParallelCartanSection
