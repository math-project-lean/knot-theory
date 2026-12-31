import KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisWeightHasAllItsExactNormalizedCovariantJets
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientTensorTimeTransport

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open private scalar_jets_pullback scalar_jet_step from KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds

namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeightHasGlobalNormalizedPhysicalCovariantJetBounds

universe u

open _root_.Topology
open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1486:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2d396e75f0b5_B1486_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.GaugeGeometry

section ConstantScaling

set_option backward.isDefEq.respectTransparency false

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]

private theorem scalar_jet_const_mul
    (g : SmoothMetric (n := 4) M) (φ : M → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
    (a : ℝ) (hScaled : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => a * φ q)) :
    ∀ (k : ℕ) (q : M) (v : Fin (CovariantSobolev.tensorRank 0 k) → TangentSpace (𝓡 4) q),
      originalRealScalarJet g (fun q => a * φ q) hScaled k q v =
        a * originalRealScalarJet g φ hφ k q v := by
  classical
  let J := originalRealScalarJet g φ hφ
  let Jₐ := originalRealScalarJet g (fun q => a * φ q) hScaled
  intro k
  induction k with
  | zero => intro q v; rfl
  | succ k ih =>
    intro q v
    choose X hX hValue using (fun i : Fin (CovariantSobolev.tensorRank 0 k+1) =>
      original_global_smooth_vector_field_with_value q (v i))
    let Y (i : Fin (CovariantSobolev.tensorRank 0 k)) := X i.succ
    let σ : M → ℝ := fun y => J k y (fun i => Y i y)
    have hEval := OriginalRealTensorSmooth.tensorEvaluation_contMDiffOn ℝ
      (J k) (original_real_scalar_jet_smooth g φ hφ k) univ isOpen_univ Y (fun i => (hX i.succ).contMDiffOn)
    have hσ : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) σ q :=
      ((contMDiffAt_trivial_section_iff (𝓡 4) ℝ σ q).mp
        ((hEval q (mem_univ q)).contMDiffAt univ_mem)).mdifferentiableAt (by simp)
    have hEvalScaled : (fun y => Jₐ k y (fun i => Y i y)) = fun y => a * σ y :=
      funext (fun y => ih y (fun i => Y i y))
    have hDerivative :
        mvfderiv (𝓡 4) (fun y => Jₐ k y (fun i => Y i y)) q (X 0 q) =
          a * mvfderiv (𝓡 4) σ q (X 0 q) := by
      rw [hEvalScaled,original_native_scalar_differential_const_mul a σ q hσ]
      rfl
    let corrections (i : Fin (CovariantSobolev.tensorRank 0 k)) :=
      fun l => Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) (X 0)) l q
    have hCorrection :
        (∑ i, Jₐ k q (corrections i)) = a * ∑ i, J k q (corrections i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => ih q (corrections i))
    have hTuple : (fun i : Fin (CovariantSobolev.tensorRank 0 k+1) => X i q) = v :=
      funext hValue
    have hScaledStep := scalar_jet_step g (fun q => a * φ q) hScaled k q X
      (fun i => (hX i).contMDiffAt)
    have hBaseStep := scalar_jet_step g φ hφ k q X (fun i => (hX i).contMDiffAt)
    have hScaledTuple : Jₐ (k+1) q (fun i => X i q) = Jₐ (k+1) q v :=
      congrArg (Jₐ (k+1) q) hTuple
    have hPlainTuple : a * J (k+1) q (fun i => X i q) = a * J (k+1) q v :=
      congrArg (fun w => a * J (k+1) q w) hTuple
    refine hScaledTuple.symm.trans (hScaledStep.trans (Eq.trans ?_
      ((congrArg (fun r : ℝ => a * r) hBaseStep.symm).trans hPlainTuple)))
    change mvfderiv (𝓡 4) (fun y => Jₐ k y (fun i => Y i y)) q (X 0 q) -
        (∑ i, Jₐ k q (corrections i)) =
      a * (mvfderiv (𝓡 4) σ q (X 0 q) - ∑ i, J k q (corrections i))
    rw [hDerivative,hCorrection,mul_sub]

run_cmd recordBoundary "THE_ORIGINAL_REAL_COVARIANT_JET_SCALES_BY_ONE_CONSTANT_AT_EVERY_ORDER"

private theorem normalized_scalar_jet_transport
    (g : SmoothMetric (n := 4) M) (φ : M → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
    (f : M → M) (U : Set M) (hU : IsOpen U)
    (hf : ∀ q ∈ U, ContMDiffAt (𝓡 4) (𝓡 4) ∞ f q)
    (hfi : ∀ q ∈ U, (mfderiv (𝓡 4) (𝓡 4) f q).IsInvertible)
    (hMetric : ∀ q ∈ U, ∀ u v : TangentSpace (𝓡 4) q, g.tensor q u v =
      g.tensor (f q) (mfderiv (𝓡 4) (𝓡 4) f q u) (mfderiv (𝓡 4) (𝓡 4) f q v))
    (a : ℝ) (ha : a ≠ 0) (hVal : EqOn (φ ∘ f) (fun q => a * φ q) U)
    (j : ℕ) (q : M) (hq : q ∈ U) (v : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) q) :
    (φ (f q))⁻¹ * originalRealScalarJet g φ hφ j (f q) (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i)) =
      (φ q)⁻¹ * originalRealScalarJet g φ hφ j q v := by
  have hScaled : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => a * φ q) := contMDiff_const.mul hφ
  have hNat := scalar_jets_pullback g g f U hU hf hfi hMetric φ hφ
    (fun q => a * φ q) hScaled hVal.symm j q hq v
  have hJ := hNat.symm.trans (scalar_jet_const_mul g φ hφ a hScaled j q v)
  have hφq : φ (f q) = a * φ q := hVal hq
  let r := originalRealScalarJet g φ hφ j q v
  calc
    _ = (a * φ q)⁻¹ * (a*r) := by rw [hφq,hJ]
    _ = (φ q)⁻¹ * (a⁻¹ * a) * r := by rw [mul_inv_rev]; ring
    _ = _ := by rw [inv_mul_cancel₀ ha,mul_one]

run_cmd recordBoundary "THE_ACTUAL_METRIC_TIME_MAP_PRESERVES_NORMALIZED_NATIVE_SCALAR_JETS"

end ConstantScaling

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_actual_weight_and_reciprocal_have_all_global_normalized_physical_covariant_bounds :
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
    ∀ region : Bool → Set P,
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    S.EndWeightConditions reducible ∧
    (∀ q : P, 0 < S.weight q) ∧
    ∃ (hw : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight)
      (hwi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => (S.weight q)⁻¹)),
      let g := S.metricData.metric;
      let J := originalRealScalarJet g S.weight hw;
      let Ji := originalRealScalarJet g (fun q : P => (S.weight q)⁻¹) hwi;
      ∀ j : ℕ, ∃ D > (0 : ℝ),
        ∀ q : P,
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
  letI := G.ambientT2
  intro hGeom reducible hRegular region hOpen hRegion
  obtain ⟨hEnd,hPositive,hw,hwi,hBody⟩ :=
    OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds.the_actual_positive_weight_and_reciprocal_have_all_normalized_physical_covariant_bounds_on_the_same_compact_body
      S hGeom reducible hRegular
  refine ⟨hEnd,hPositive,hw,hwi,?_⟩
  intro g J Ji j
  obtain ⟨D,hD,hBound⟩ := hBody 3 j
  refine ⟨D,hD,?_⟩
  intro q v hv
  by_cases hqBody : q.val ∈ originalCompletionCompactBody disk 3
  · exact hBound q hqBody v hv
  obtain ⟨side,z,hzTime,hzPoint⟩ :=
    original_completion_outside_compact_body_on_original_open_end G 3 (by norm_num) q hqBody
  have hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk) := by
    rw [hzPoint]
    exact q.property
  let t₀ : Completion.PositiveTime := ⟨2,by change (0 : ℝ) < 2; norm_num⟩
  let z₀ : UnitS3 × Completion.PositiveTime := (z.1,t₀)
  have hz₀ : ASDGeometry.openEndMap (d := disk) side z₀ ∉ Set.range (Completion.surfaceMap disk) :=
    original_actual_end_same_spatial_point_avoids_surface G side z hz t₀
  have hTime₀ : 1 < z₀.2.val := by norm_num [z₀,t₀]
  let a := z.2.val - 2
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have hShift : originalCylinderTimeShift a ha z₀ = z := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      dsimp [originalCylinderTimeShift,originalPositiveTimeShift,z₀,t₀,a]
      ring
  let q₀ := ASDGeometry.endPoint G side z₀ hz₀
  have hq₀ : q₀ ∈ region side := (hRegion side q₀).mpr ⟨z₀,hz₀,hTime₀,rfl⟩
  have hq₀Body : q₀.val ∈ originalCompletionCompactBody disk 3 :=
    original_actual_endPoint_mem_compact_body_of_time_le G side z₀ hz₀ 3 (by norm_num [z₀,t₀])
  obtain ⟨f,hSource,_,hSmoothOn,_,hMetric,hValue,_⟩ :=
    original_actual_whole_end_has_smooth_partial_time_isometry G ν S.metricData hGeom.metric
      side (region side) (hOpen side) (hRegion side) z₀ hz₀ a ha
  have hTarget : f q₀ = q := by
    have hfValue := congrArg Subtype.val (hValue z₀ hTime₀ hz₀)
    change (f q₀).val = ASDGeometry.openEndMap (d := disk) side (originalCylinderTimeShift a ha z₀) at hfValue
    rw [hShift] at hfValue
    exact Subtype.ext (hfValue.trans hzPoint)
  have hSmooth (p : P) (hp : p ∈ region side) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f p := by
    rw [hSource] at hSmoothOn
    exact (hSmoothOn p hp).contMDiffAt ((hOpen side).mem_nhds hp)
  have hInv (p : P) (hp : p ∈ region side) : (mfderiv (𝓡 4) (𝓡 4) f p).IsInvertible :=
    original_native_metric_isometry_invertible g g p (f p) (mfderiv (𝓡 4) (𝓡 4) f p) (hMetric p hp)
  run_tac liftM (recordBoundary "ACTUAL_TIME_TWO_POINT_AND_NATIVE_END_ISOMETRY")

  let δ := if reducible side then S.delta side else 0
  have hExpTail (z' : UnitS3 × Completion.PositiveTime) (ht : 1 < z'.2.val)
      (hz' : ASDGeometry.openEndMap (d := disk) side z' ∉ Set.range (Completion.surfaceMap disk)) :
      S.weight (ASDGeometry.endPoint G side z' hz') = Real.exp (-δ * z'.2.val) := by
    have hh := hEnd.1.2.2.2 side z' ht hz'
    by_cases he : reducible side
    · simpa only [δ,ite_eq_left he] using hh
    · simpa [δ,he] using hh
  let c := Real.exp (-δ * a)
  have hc : c ≠ 0 := Real.exp_ne_zero _
  have hScaled : EqOn (S.weight ∘ f) (fun p => c * S.weight p) (region side) := by
    intro p hp
    obtain ⟨z',hz',ht,hp'⟩ := (hRegion side p).mp hp
    change S.weight (f p) = c * S.weight p
    rw [← hp',hValue z' ht hz']
    exact original_actual_end_exponential_values_under_time_translation G S.weight side δ hExpTail z' ht hz' a ha _
  have hInvScaled :
      EqOn ((fun p : P => (S.weight p)⁻¹) ∘ f) (fun p => c⁻¹ * (S.weight p)⁻¹) (region side) := by
    intro p hp
    change (S.weight (f p))⁻¹ = c⁻¹ * (S.weight p)⁻¹
    have hh : S.weight (f p) = c * S.weight p := hScaled hp
    rw [hh,mul_inv_rev,mul_comm]
  run_tac liftM (recordBoundary "SAME_NATIVE_WEIGHT_AND_RECIPROCAL_SCALE_ON_THE_ORIGINAL_END_GERM")

  have hAt : ∀ w : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) (f q₀),
      (∀ i, g.tensor (f q₀) (w i) (w i) ≤ 1) →
      ‖(S.weight (f q₀))⁻¹ * J j (f q₀) w‖ ≤ D ∧ ‖S.weight (f q₀) * Ji j (f q₀) w‖ ≤ D := by
    intro w hwUnit
    obtain ⟨L,hL⟩ := hInv q₀ hq₀
    let w₀ := fun i => L.symm (w i)
    have hVectors (i : Fin (CovariantSobolev.tensorRank 0 j)) :
        mfderiv (𝓡 4) (𝓡 4) f q₀ (w₀ i) = w i := by
      rw [← hL]
      exact L.apply_symm_apply (w i)
    have hUnit₀ (i : Fin (CovariantSobolev.tensorRank 0 j)) :
        g.tensor q₀ (w₀ i) (w₀ i) ≤ 1 := by
      rw [hMetric q₀ hq₀,hVectors i]
      exact hwUnit i
    have hJet := normalized_scalar_jet_transport g S.weight hw f (region side) (hOpen side)
      hSmooth hInv hMetric c hc hScaled j q₀ hq₀ w₀
    have hJetInverse := normalized_scalar_jet_transport g (fun p : P => (S.weight p)⁻¹) hwi f
      (region side) (hOpen side) hSmooth hInv hMetric c⁻¹ (inv_ne_zero hc) hInvScaled j q₀ hq₀ w₀
    have hTuple : (fun i => mfderiv (𝓡 4) (𝓡 4) f q₀ (w₀ i)) = w := funext hVectors
    rw [hTuple] at hJet hJetInverse
    have hJetInverse' : S.weight (f q₀) * Ji j (f q₀) w = S.weight q₀ * Ji j q₀ w₀ := by
      simpa only [inv_inv] using hJetInverse
    exact ⟨(congrArg norm hJet).trans_le (hBound q₀ hq₀Body w₀ hUnit₀).1,
      (congrArg norm hJetInverse').trans_le (hBound q₀ hq₀Body w₀ hUnit₀).2⟩
  rw [hTarget] at hAt
  exact hAt v hv

run_cmd recordBoundary "ORIGINAL_POSITIVE_WEIGHT_AND_RECIPROCAL_HAVE_GLOBAL_NORMALIZED_PHYSICAL_JETS"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDWeightHasGlobalNormalizedPhysicalCovariantJetBounds
