import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds

universe u

open _root_.Topology
open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1485:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5240be7a1f81_B1485_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped InnerProductSpace

section NativeScalarTransport

set_option backward.isDefEq.respectTransparency false

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]

private theorem scalar_jet_step
    (g : SmoothMetric (n := 4) M) (φ : M → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
    (k : ℕ) (q : M) (X : Fin (CovariantSobolev.tensorRank 0 k+1) → CovariantSobolev.VectorField (n := 4) (M := M))
    (hX : ∀ i, ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y,X i y⟩ : TangentBundle (𝓡 4) M)) q) :
    let tail := fun (i : Fin (CovariantSobolev.tensorRank 0 k)) => X i.succ
    let J := originalRealScalarJet g φ hφ
    J (k+1) q (fun i => X i q) =
      mvfderiv (𝓡 4) (fun y => J k y (fun i => tail i y)) q (X 0 q) -
        ∑ i : Fin (CovariantSobolev.tensorRank 0 k), J k q
          (fun l => Function.update tail i (CovariantSobolev.leviCivitaFormula g (tail i) (X 0)) l q) := by
  intro tail J
  let D := trivialNativeCovariantDerivative (M := M) (𝓡 4) ℝ
  have hSucc : J (k+1) = fun y =>
      FirstCovariantTensor.firstTensor ℝ g D (J k) (original_real_scalar_jet_smooth g φ hφ k) y :=
    OriginalRealHigherJets.smoothJetTensor_succ ℝ g D (originalRealScalarTensor φ)
      (original_real_scalar_tensor_smooth φ hφ) original_real_trivial_covariant_derivative_smooth_on k
  rw [hSucc]
  have hStep := FirstCovariantTensor.covariantStep_eq_firstTensor ℝ g D (J k)
    (original_real_scalar_jet_smooth g φ hφ k) q X hX
  simp only [CovariantSobolev.covariantStep, D, trivialNativeCovariantDerivative_apply] at hStep
  exact hStep.symm

private theorem jet_evaluation_mdifferentiable
    (g : SmoothMetric (n := 4) M) (φ : M → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
    (k : ℕ) (X : Fin (CovariantSobolev.tensorRank 0 k) → CovariantSobolev.VectorField (n := 4) (M := M))
    (hX : ∀ i, ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y,X i y⟩ : TangentBundle (𝓡 4) M)))
    (q : M) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) (fun y => originalRealScalarJet g φ hφ k y (fun i => X i y)) q := by
  let σ : M → ℝ := fun y => originalRealScalarJet g φ hφ k y (fun i => X i y)
  have hσ := OriginalRealTensorSmooth.tensorEvaluation_contMDiffOn ℝ
    (originalRealScalarJet g φ hφ k) (original_real_scalar_jet_smooth g φ hφ k)
    univ isOpen_univ X (fun i => (hX i).contMDiffOn)
  exact ((contMDiffAt_trivial_section_iff (𝓡 4) ℝ σ q).mp
    ((hσ q (mem_univ q)).contMDiffAt univ_mem)).mdifferentiableAt (by simp)

run_cmd recordBoundary "SAME_NATIVE_REAL_SCALAR_JET_STEP_AND_SMOOTH_EVALUATION"

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (Model 4) N] [IsManifold (𝓡 4) ∞ N]

private theorem scalar_jets_pullback
    (gM : SmoothMetric (n := 4) M) (gN : SmoothMetric (n := 4) N)
    (f : M → N) (U : Set M) (hU : IsOpen U)
    (hf : ∀ q ∈ U, ContMDiffAt (𝓡 4) (𝓡 4) ∞ f q)
    (hfi : ∀ q ∈ U, (mfderiv (𝓡 4) (𝓡 4) f q).IsInvertible)
    (hmetric : ∀ q ∈ U, ∀ u v : TangentSpace (𝓡 4) q, gM.tensor q u v =
      gN.tensor (f q) (mfderiv (𝓡 4) (𝓡 4) f q u) (mfderiv (𝓡 4) (𝓡 4) f q v))
    (φ : N → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
    (ψ : M → ℝ) (hψ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ)
    (hEq : EqOn ψ (φ ∘ f) U) :
    ∀ (k : ℕ) (q : M), q ∈ U →
      ∀ v : Fin (CovariantSobolev.tensorRank 0 k) → TangentSpace (𝓡 4) q,
        originalRealScalarJet gM ψ hψ k q v =
          originalRealScalarJet gN φ hφ k (f q) (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i)) := by
  classical
  let JM := originalRealScalarJet gM ψ hψ
  let JN := originalRealScalarJet gN φ hφ
  let L (q : M) := mfderiv (𝓡 4) (𝓡 4) f q
  let pull (X : CovariantSobolev.VectorField (n := 4) (M := N)) :=
    _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X
  have hPull (q : M) (hq : q ∈ U) (X : CovariantSobolev.VectorField (n := 4) (M := N)) :
      L q (pull X q) = X (f q) :=
    original_mfderiv_applied_to_pullback f q (hfi q hq) X
  intro k
  induction k with
  | zero =>
    intro q hq v
    exact hEq hq
  | succ k ih =>
    intro q hq v
    choose X hX hValue using (fun i : Fin (CovariantSobolev.tensorRank 0 k+1) =>
      original_global_smooth_vector_field_with_value (f q) (L q (v i)))
    let Xt (i : Fin (CovariantSobolev.tensorRank 0 k)) := X i.succ
    let Y (i : Fin (CovariantSobolev.tensorRank 0 k+1)) := pull (X i)
    let Yt (i : Fin (CovariantSobolev.tensorRank 0 k)) := Y i.succ
    have hYValue (i : Fin (CovariantSobolev.tensorRank 0 k+1)) : Y i q = v i := by
      obtain ⟨equiv,hequiv⟩ := hfi q hq
      have hinj : Function.Injective (L q) := by
        change Function.Injective (mfderiv (𝓡 4) (𝓡 4) f q)
        rw [← hequiv]
        exact equiv.injective
      exact hinj ((hPull q hq (X i)).trans (hValue i))
    have hY (i : Fin (CovariantSobolev.tensorRank 0 k+1)) :
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun y => (⟨y,Y i y⟩ : TangentBundle (𝓡 4) M)) q :=
      (hX i).contMDiffAt.mpullback_vectorField_preimage (hf q hq) (hfi q hq) (by simp)
    have hStepM := scalar_jet_step gM ψ hψ k q Y hY
    have hStepN := scalar_jet_step gN φ hφ k (f q) X (fun i => (hX i).contMDiffAt)
    have hLeft : JM (k+1) q (fun i => Y i q) = JM (k+1) q v :=
      congrArg (JM (k+1) q) (funext hYValue)
    have hRight : JN (k+1) (f q) (fun i => X i (f q)) = JN (k+1) (f q) (fun i => L q (v i)) :=
      congrArg (JN (k+1) (f q)) (funext hValue)
    refine hLeft.symm.trans (hStepM.trans (Eq.trans ?_ (hStepN.symm.trans hRight)))
    let σ : N → ℝ := fun y => JN k y (fun i => Xt i y)
    have hGerm : (fun y => JM k y (fun i => Yt i y)) =ᶠ[𝓝 q] σ ∘ f := by
      filter_upwards [hU.mem_nhds hq] with y hy
      have hrec := ih y hy (fun i => Yt i y)
      exact hrec.trans (congrArg (JN k (f y)) (funext (fun i => hPull y hy (Xt i))))
    have hσ := jet_evaluation_mdifferentiable gN φ hφ k Xt (fun i => (hX i.succ)) (f q)
    have hDerivative :
        mvfderiv (𝓡 4) (fun y => JM k y (fun i => Yt i y)) q (Y 0 q) =
          mvfderiv (𝓡 4) σ (f q) (X 0 (f q)) := by
      rw [original_mvfderiv_eq_of_scalar_germ hGerm]
      exact original_scalar_directional_derivative_pullback f q ((hf q hq).mdifferentiableAt (by simp))
        (hfi q hq) σ hσ (X 0)
    change mvfderiv (𝓡 4) (fun y => JM k y (fun i => Yt i y)) q (Y 0 q) -
        (∑ i, JM k q (fun l => Function.update Yt i (CovariantSobolev.leviCivitaFormula gM (Yt i) (Y 0)) l q)) =
      mvfderiv (𝓡 4) σ (f q) (X 0 (f q)) -
        (∑ i, JN k (f q) (fun l => Function.update Xt i (CovariantSobolev.leviCivitaFormula gN (Xt i) (X 0)) l (f q)))
    rw [hDerivative]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    refine (ih q hq _).trans (congrArg (JN k (f q)) ?_)
    funext l
    by_cases hl : l = i
    · subst l
      have hLC := original_native_levi_civita_pullback gM gN f U hU q hq (hf q hq) hfi hmetric
        (X 0) (Xt i) ((hX 0).contMDiffAt.mdifferentiableAt (by simp))
        ((hX i.succ).contMDiffAt.mdifferentiableAt (by simp))
      change CovariantSobolev.leviCivitaFormula gM (Yt i) (Y 0) q =
        pull (CovariantSobolev.leviCivitaFormula gN (Xt i) (X 0)) q at hLC
      rw [Function.update_self,Function.update_self,hLC,hPull q hq]
    · rw [Function.update_of_ne hl,Function.update_of_ne hl]
      exact hPull q hq (Xt l)

run_cmd recordBoundary "ALL_ORIGINAL_ORDERED_REAL_JETS_TRANSPORT_BY_THE_ACTUAL_LOCAL_METRIC_ISOMETRY"

end NativeScalarTransport

section CompactScalarBounds

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

private theorem smooth_representative_near_compact
    (U A : Set (Model 4)) (hU : IsOpen U) (hA : IsCompact A) (hAU : A ⊆ U)
    (F : Model 4 → ℝ) (hF : ContDiffOn ℝ ∞ F U) :
    ∃ F₀ : Model 4 → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F₀ ∧
      ∃ W : Set (Model 4), IsOpen W ∧ A ⊆ W ∧ W ⊆ U ∧ EqOn F₀ F W := by
  classical
  have hDisjoint : Disjoint Uᶜ A := Set.disjoint_left.mpr (fun _ hU' hA' => hU' (hAU hA'))
  obtain ⟨χ,hχZero,hχOne,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓡 4) hU.isClosed_compl hA.isClosed hDisjoint (n := ⊤)
  let F₀ : Model 4 → ℝ := fun x => χ x * F x
  have hχSmooth : ContDiff ℝ ∞ (fun x => χ x) := χ.contMDiff.contDiff
  have hF₀ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F₀ := by
    apply ContDiff.contMDiff
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact hχSmooth.contDiffAt.mul ((hF x hx).contDiffAt (hU.mem_nhds hx))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hZeroNear : ∀ᶠ y in 𝓝 x, χ y = 0 := (nhds_le_nhdsSet hx) hχZero
      filter_upwards [hZeroNear] with y hy
      change χ y * F y = 0
      rw [hy,zero_mul]
  have hEqOne : {x : Model 4 | χ x = 1} ∈ 𝓝ˢ A := hχOne
  obtain ⟨W,hW,hAW,hOne⟩ := mem_nhdsSet_iff_exists.mp hEqOne
  refine ⟨F₀,hF₀,W ∩ U,hW.inter hU,fun x hx => ⟨hAW hx,hAU hx⟩,inter_subset_right,?_⟩
  intro x hx
  change χ x * F x = F x
  rw [show χ x = 1 from hOne hx.1,one_mul]

private theorem compact_scalar_jet_bound
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (n := 4) M) (φ : M → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
    (multiplier : M → ℝ) (j : ℕ) (Q : Set M) (hQ : IsCompact Q)
    (hMultiplier : ContinuousOn (fun x => ‖multiplier x‖) Q) :
    ∃ D > (0 : ℝ), ∀ q ∈ Q, ∀ v : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) q,
      (∀ i, g.tensor q (v i) (v i) ≤ 1) → ‖multiplier q * originalRealScalarJet g φ hφ j q v‖ ≤ D := by
  obtain ⟨B,hB,hTensor⟩ := original_smooth_real_tensor_has_metric_unit_compact_bound g
    (originalRealScalarJet g φ hφ j) (original_real_scalar_jet_smooth g φ hφ j) Q hQ
  obtain ⟨A,hA⟩ := hQ.bddAbove_image hMultiplier
  let W := max A 0+1
  have hW : 0 < W := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  have hScalar (x : M) (hx : x ∈ Q) : ‖multiplier x‖ ≤ W :=
    (hA ⟨x,hx,rfl⟩).trans ((le_max_left A 0).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨W*B,mul_pos hW hB,?_⟩
  intro q hq v hv
  rw [norm_mul]
  exact mul_le_mul (hScalar q hq) (hTensor q hq v hv) (norm_nonneg _) hW.le

run_cmd recordBoundary "ACTUAL_SMOOTH_REPRESENTATIVE_NEAR_COMPACT_SOURCE_AND_METRIC_UNIT_BOUND"

set_option linter.unusedTactic false in
private theorem uniform_scalar_body_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (φ : P → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ), (∀ q, 0 < φ q) →
    (∀ s : Completion.Surface disk, ∃ F : Model 4 → ℝ,
      ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart,
        F z.val = φ (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
      ∀ z ∈ ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart, 0 < F z) →
    ∀ (T : ℝ) (j : ℕ), ∃ D > (0 : ℝ),
      ∀ q : P, q.val ∈ originalCompletionCompactBody disk T →
        ∀ v : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) q,
          (∀ i, S.metricData.metric.tensor q (v i) (v i) ≤ 1) →
          ‖(φ q)⁻¹ * originalRealScalarJet S.metricData.metric φ hφ j q v‖ ≤ D := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  intro φ hφ hPos hLift T j
  let g := S.metricData.metric
  obtain ⟨t,A,V,hSets,hCover⟩ := same_original_raw_compact_axis_has_finite_compact_source_cover S hGeom T
  have hLocal (s : Completion.Surface disk) : ∃ D > (0 : ℝ),
      ∀ q : P, q.val ∈ V s → ∀ v : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) q,
        (∀ i, g.tensor q (v i) (v i) ≤ 1) → ‖(φ q)⁻¹ * originalRealScalarJet g φ hφ j q v‖ ≤ D := by
    let C := (S.atlas.charts s).chart
    let U := ASDGeometry.uniformizingSource G ν C
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C
    obtain ⟨F,hF,hRead,hFPos⟩ := hLift s
    obtain ⟨gc,hMetric⟩ := same_original_raw_atlas_has_smooth_cover_metric S hGeom s
    have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
    have hAU : A s ⊆ U := (hSets s).2.1
    obtain ⟨F₀,hF₀,W,hW,hAW,_,hRep⟩ :=
      smooth_representative_near_compact U (A s) hU (hSets s).1 hAU F hF
    have hDenom : ContinuousOn (fun x => ‖(F x)⁻¹‖) (A s) :=
      ((hF.continuousOn.mono hAU).inv₀ (fun x hx => (hFPos x (hAU hx)).ne')).norm
    obtain ⟨D,hD,hBound⟩ :=
      compact_scalar_jet_bound gc F₀ hF₀ (fun x => (F x)⁻¹) j (A s) (hSets s).1 hDenom
    refine ⟨D,hD,?_⟩
    intro q hq
    obtain ⟨z,hz,hzq⟩ := (hSets s).2.2.2 q.val hq
    have hzOff : z ∈ Off := ⟨hAU hz,by rw [hzq]; exact q.property⟩
    let zz : Off := ⟨z,hzOff⟩
    obtain ⟨e,O,hO,hzO,hOff,_,hPoint,hSmooth,hInv,hPullMetric⟩ :=
      original_complement_cover_local_metric_data G (Nat.ne_of_gt hGeom.metric.1) C g gc hMetric zz
    let Q := O ∩ W
    have hzQ : z ∈ Q := ⟨hzO,hAW hz⟩
    have hEq : EqOn F₀ (φ ∘ e) Q := by
      intro x hx
      have hP := hPoint (⟨x,hOff hx.1⟩ : Off) hx.1
      calc
        F₀ x = F x := hRep hx.2
        _ = φ (ASDAdjoint.coverPoint ν C ⟨x,hOff hx.1⟩) := hRead ⟨x,hOff hx.1⟩
        _ = φ (e x) := congrArg φ hP.symm
    have hqPoint : e z = q := (hPoint zz hzO).trans (Subtype.ext hzq)
    have hAt : ∀ v : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) (e z),
        (∀ i, g.tensor (e z) (v i) (v i) ≤ 1) →
        ‖(φ (e z))⁻¹ * originalRealScalarJet g φ hφ j (e z) v‖ ≤ D := by
      intro v hv
      obtain ⟨L,hL⟩ := hInv z hzO
      let v₀ := fun i => L.symm (v i)
      have hV₀ (i : Fin (CovariantSobolev.tensorRank 0 j)) :
          mfderiv (𝓡 4) (𝓡 4) e z (v₀ i) = v i := by
        rw [← hL]
        exact L.apply_symm_apply (v i)
      have hUnit (i : Fin (CovariantSobolev.tensorRank 0 j)) :
          gc.tensor z (v₀ i) (v₀ i) ≤ 1 := by
        rw [hPullMetric z hzO,hV₀ i]
        exact hv i
      have hj := scalar_jets_pullback gc g e Q (hO.inter hW)
        (fun x hx => hSmooth x hx.1) (fun x hx => hInv x hx.1)
        (fun x hx => hPullMetric x hx.1) φ hφ F₀ hF₀ hEq j z hzQ v₀
      rw [show (fun i => mfderiv (𝓡 4) (𝓡 4) e z (v₀ i)) = v from funext hV₀] at hj
      have hFz : F z = φ (e z) := (hRead zz).trans (congrArg φ (hPoint zz hzO).symm)
      have hb := hBound z hz v₀ hUnit
      rw [hFz,hj] at hb
      exact hb
    rw [hqPoint] at hAt
    exact hAt
  choose bound hBound using hLocal
  run_tac liftM (recordBoundary "SAME_ALL_ORDER_SCALAR_JETS_BOUNDED_ON_EACH_ACTUAL_COMPACT_AXIS_SOURCE")
  let N := ⋃ s ∈ t, V s
  have hN : IsOpen N := isOpen_iUnion (fun s => isOpen_iUnion (fun _ => (hSets s).2.2.1))
  have hAxis (p : Completion.Surface disk) (hp : Completion.surfaceMap disk p ∈ originalCompletionCompactBody disk T) :
      Completion.surfaceMap disk p ∈ N := by
    obtain ⟨s,hst,hs⟩ := hCover p hp
    exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨hst,hs⟩⟩
  let R : Set P := Subtype.val ⁻¹' (originalCompletionCompactBody disk T \ N)
  have hR : IsCompact R := original_body_away_from_axis_neighborhood_isCompact_in_complement G T N hN hAxis
  have hInverse : Continuous (fun q : P => ‖(φ q)⁻¹‖) :=
    (hφ.continuous.inv₀ (fun q => (hPos q).ne')).norm
  obtain ⟨B,hB,hRegular⟩ := compact_scalar_jet_bound g φ hφ (fun x => (φ x)⁻¹) j R hR hInverse.continuousOn
  have hSum : 0 ≤ ∑ s ∈ t, bound s := Finset.sum_nonneg (fun s _ => (hBound s).1.le)
  refine ⟨B + ∑ s ∈ t, bound s,add_pos_of_pos_of_nonneg hB hSum,?_⟩
  intro q hq v hv
  by_cases hqN : q.val ∈ N
  · obtain ⟨s,hs⟩ := mem_iUnion.mp hqN
    obtain ⟨hst,hqs⟩ := mem_iUnion.mp hs
    have hle : bound s ≤ ∑ s ∈ t, bound s :=
      Finset.single_le_sum (fun s _ => (hBound s).1.le) hst
    exact ((hBound s).2 q hqs v hv).trans (hle.trans (le_add_of_nonneg_left hB.le))
  · exact (hRegular q ⟨hq,hqN⟩ v hv).trans (le_add_of_nonneg_right hSum)

run_cmd recordBoundary "ACTUAL_FINITE_AXIS_COVER_AND_COMPACT_REGULAR_REMAINDER_GIVE_THE_WHOLE_BODY_BOUND"

end CompactScalarBounds

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_actual_positive_weight_and_reciprocal_have_all_normalized_physical_covariant_bounds_on_the_same_compact_body :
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
  letI : MeasurableSpace P := borel P;
  S.GeometryConditions →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
    S.EndWeightConditions reducible ∧
    (∀ q : P, 0 < S.weight q) ∧
    ∃ (hw : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight)
      (hwi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => (S.weight q)⁻¹)),
      let g := S.metricData.metric;
      let J := originalRealScalarJet g S.weight hw;
      let Ji := originalRealScalarJet g (fun q : P => (S.weight q)⁻¹) hwi;
      ∀ (T : ℝ) (j : ℕ), ∃ D > (0 : ℝ),
        ∀ q : P, q.val ∈ originalCompletionCompactBody disk T →
          ∀ v : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) q,
            (∀ i, g.tensor q (v i) (v i) ≤ 1) →
            ‖(S.weight q)⁻¹ * J j q v‖ ≤ D ∧
            ‖S.weight q * Ji j q v‖ ≤ D
:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro hGeom reducible hRegular
  obtain ⟨hEnd,hw,hWeightRegion,hCover⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom reducible hRegular
  have hp (q : P) : 0 < S.weight q := (hWeightRegion q).1
  have hwi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => (S.weight q)⁻¹) :=
    hw.inv₀ (fun q => (hp q).ne')
  let charts := fun s : Completion.Surface disk => (S.atlas.charts s).chart
  let Lift (φ : P → ℝ) : Prop :=
    ∀ s : Completion.Surface disk, ∃ F : Model 4 → ℝ,
      ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource G ν (charts s)) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν (charts s), F z.val = φ (ASDAdjoint.coverPoint ν (charts s) z)) ∧
      ∀ z ∈ ASDGeometry.uniformizingSource G ν (charts s), 0 < F z
  have hLift : Lift S.weight := by
    intro s
    obtain ⟨F,hF,hRead,_,hPos,_,_⟩ := hCover s
    exact ⟨F,hF,hRead,hPos⟩
  have hLiftInverse : Lift (fun q => (S.weight q)⁻¹) := by
    intro s
    obtain ⟨F,hF,hRead,hPos⟩ := hLift s
    exact ⟨fun z => (F z)⁻¹,hF.inv (fun z hz => (hPos z hz).ne'),
      fun z => congrArg Inv.inv (hRead z),fun z hz => inv_pos.mpr (hPos z hz)⟩
  run_tac liftM (recordBoundary "SAME_POSITIVE_WEIGHT_AND_SAME_RECIPROCAL_ON_THE_ORIGINAL_COVERS")
  refine ⟨hEnd,hp,hw,hwi,?_⟩
  intro g J Ji T j
  obtain ⟨D,hD,hBound⟩ := uniform_scalar_body_bound S hGeom S.weight hw hp hLift T j
  obtain ⟨Di,hDi,hBoundi⟩ := uniform_scalar_body_bound S hGeom (fun q => (S.weight q)⁻¹) hwi
    (fun q => inv_pos.mpr (hp q)) hLiftInverse T j
  refine ⟨D+Di,add_pos hD hDi,?_⟩
  intro q hq v hv
  refine ⟨(hBound q hq v hv).trans (le_add_of_nonneg_right hDi.le),?_⟩
  simpa only [inv_inv] using (hBoundi q hq v hv).trans (le_add_of_nonneg_left hD.le)

run_cmd recordBoundary "SAME_COMPACT_BODY_SUPPORTS_ALL_NORMALIZED_WEIGHT_AND_RECIPROCAL_JETS"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds
