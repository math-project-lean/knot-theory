import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.EndGaugeClosureSequences
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactAnchorScalarCoulomb
import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay
import KnotHolonomy.ProofExecution20261113.OriginalSobolevGaugeActionAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Topology.Constructions
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientLocalSobolev
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverTensorJets
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFullAxisSobolev
import KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation


noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

universe u v

section OriginalActualEndFramingIsometry
open ASDSectors

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
theorem original_actual_end_framing_is_unitary
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)),
      ∃ U : E.Fiber (ASDGeometry.endPoint G side p hp) ≃ₗᵢ[ℂ] SU2Model,
        ∀ v, U v = ASDReference.endCoefficient E side (ASDGeometry.endPoint G side p hp) v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p hp
  let q := ASDGeometry.endPoint G side p hp
  let ep : UnitS3 × Completion.EndTime := (p.1,Completion.positiveTimeToEndTime p.2)
  let e := if side then E.outer else E.inner
  have hbase : q.val ∈ e.baseSet := by
    cases side
    · exact E.inner_end ⟨ep,rfl⟩
    · exact E.outer_end ⟨ep,rfl⟩
  letI : e.IsLinear ℂ := by cases side <;> dsimp [e] <;> infer_instance
  let L : E.Fiber q ≃L[ℂ] SU2Model := e.continuousLinearEquivAt ℂ q.val hbase
  have hinner (v w : SU2Model) : inner ℂ (L.symm v) (L.symm w) = inner ℂ v w := by
    have hv (z : SU2Model) : L.symm z = e.symmL ℂ q.val z :=
      congrFun (e.symm_continuousLinearEquivAt_eq (R := ℂ) hbase) z
    calc
      _ = inner ℂ (e.symmL ℂ q.val v) (e.symmL ℂ q.val w) :=
        congrArg₂ (fun x y : E.Fiber q => inner ℂ x y) (hv v) (hv w)
      _ = _ := by
        cases side
        · change inner ℂ (E.inner.symmL ℂ (Completion.innerEndMap disk ep) v)
            (E.inner.symmL ℂ (Completion.innerEndMap disk ep) w) = inner ℂ v w
          exact E.inner_unitary ep v w
        · change inner ℂ (E.outer.symmL ℂ (Completion.outerEnd disk ep) v)
            (E.outer.symmL ℂ (Completion.outerEnd disk ep) w) = inner ℂ v w
          exact E.outer_unitary ep v w
  let Uinv : SU2Model ≃ₗᵢ[ℂ] E.Fiber q := {
    toLinearEquiv := L.symm.toLinearEquiv
    norm_map' v := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      change ‖L.symm v‖ ^ 2 = ‖v‖ ^ 2
      rw [@norm_sq_eq_re_inner ℂ,@norm_sq_eq_re_inner ℂ]
      exact congrArg (fun z : ℂ => RCLike.re z) (hinner v v) }
  refine ⟨Uinv.symm,?_⟩
  intro v
  have hL : L v = (e ⟨q.val,v⟩).2 := rfl
  change L v = ASDReference.endCoefficient E side q v
  rw [hL]
  cases side <;> rfl

run_cmd do
  let env ← Lean.getEnv
  Lean.logInfo m!"AGY30:ACTUAL_END_ADJOINT_CONJUGATION_API_PRESENT:{env.contains `KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation.adjointConjugation}:NOT_PASS"
#print axioms original_actual_end_framing_is_unitary
run_cmd Lean.logInfo "AGY30:ORIGINAL_ACTUAL_ENDCOEFFICIENT_IS_THE_SAME_GENUINE_RANK_TWO_UNITARY_LINEAR_ISOMETRY_NOT_REFERENCE_CONNECTION_TIME_TRANSPORT_OR_END_H4_NOT_PASS"
end OriginalActualEndFramingIsometry

section OriginalActualEndTemporalReference
open ASDSectors

set_option maxHeartbeats 600000 in
theorem original_actual_end_reference_temporal_derivative
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G)
    (B : ASDReference.BoundaryConnections (K := K))
    (A : ASDConfiguration.SmoothSU2Connection E) (hA : ASDReference.EndReferenceCondition E B A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (s : ASDConfiguration.Section E), ASDConfiguration.SmoothSection E s →
    ∀ (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)) (r : ℝ),
      ASDReference.endCoefficient E side (ASDGeometry.endPoint G side p hp)
        (A.val.val s (ASDGeometry.endPoint G side p hp)
          (ASDGeometry.endVector G side p hp (0,r))) =
        mvfderiv Completion.ambientEndModel (ASDReference.endSection E side s) p (0,r) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side s hs p ht hp r
  have h := hA side s hs p ht hp (0,r)
  have hz : (WithLp.toLp 2 (fun _ : Fin 2 => (0 : ℂ)) : SU2Model) = 0 := rfl
  simpa [ASDGeometry.endSpatialVector,hz] using h

#print axioms original_actual_end_reference_temporal_derivative
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_PRODUCT_END_REFERENCE_TEMPORAL_CONNECTION_COEFFICIENT_IS_LITERAL_ENDSECTION_DERIVATIVE_SPATIAL_TERM_ZERO_NOT_FINITE_JET_TRANSPORT_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualEndTemporalReference

section OriginalActualEndFiberTransport
open ASDSectors

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
/-- The actual prescribed framing transports the original rank-two fibers
isometrically, keeping the literal original coefficient unchanged. -/
theorem original_actual_end_fiber_time_transport
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (a : ℝ) (ha : 0 ≤ a),
      let hps := original_actual_end_time_shift_preserves_complement G side p hp a ha;
      ∃ P : E.Fiber (ASDGeometry.endPoint G side p hp) ≃ₗᵢ[ℂ]
          E.Fiber (ASDGeometry.endPoint G side (originalCylinderTimeShift a ha p) hps),
        ∀ v, ASDReference.endCoefficient E side
          (ASDGeometry.endPoint G side (originalCylinderTimeShift a ha p) hps) (P v) =
            ASDReference.endCoefficient E side (ASDGeometry.endPoint G side p hp) v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p hp a ha
  let hps := original_actual_end_time_shift_preserves_complement G side p hp a ha
  obtain ⟨U,hU⟩ := original_actual_end_framing_is_unitary E side p hp
  obtain ⟨V,hV⟩ := original_actual_end_framing_is_unitary E side (originalCylinderTimeShift a ha p) hps
  refine ⟨U.trans V.symm,?_⟩
  intro v
  rw [← hV,← hU]
  exact V.apply_symm_apply (U v)

set_option maxHeartbeats 600000 in
/-- The retained spatial boundary connection, including its actual tangent
argument, is independent of time on each original end. -/
theorem original_actual_end_boundary_connection_time_invariant
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (B : ASDReference.BoundaryConnections (K := K)) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (a : ℝ) (ha : 0 ≤ a)
      (hps : ASDGeometry.openEndMap (d := disk) side (originalCylinderTimeShift a ha p) ∉
        Set.range (Completion.surfaceMap disk))
      (w : TangentSpace Completion.ambientEndModel p),
      (B side).val (ASDGeometry.endBoundaryPoint G side (originalCylinderTimeShift a ha p) hps)
        (ASDGeometry.endSpatialVector G side (originalCylinderTimeShift a ha p) hps w) =
      (B side).val (ASDGeometry.endBoundaryPoint G side p hp)
        (ASDGeometry.endSpatialVector G side p hp w) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p hp a ha hps w
  have hpoint : ASDGeometry.endBoundaryPoint G side (originalCylinderTimeShift a ha p) hps =
      ASDGeometry.endBoundaryPoint G side p hp := Subtype.ext rfl
  unfold ASDGeometry.endSpatialVector
  rw [hpoint]

#print axioms original_actual_end_fiber_time_transport
#print axioms original_actual_end_boundary_connection_time_invariant
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_RANK_TWO_FIBERS_HAVE_LITERAL_ENDCOEFFICIENT_PRESERVING_UNITARY_TIME_TRANSPORT_AND_RETAINED_BOUNDARY_CONNECTION_TIME_INVARIANCE_NOT_FINITE_JET_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualEndFiberTransport

section OriginalActualEndCoefficientSmoothness
open ASDSectors

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1600000 in
theorem original_actual_end_coefficient_of_smooth_section
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (s : ASDConfiguration.Section E), ASDConfiguration.SmoothSection E s →
    ∀ (q : ASDGeometry.Complement G), q.val ∈ (if side then E.outer else E.inner).baseSet →
      ContMDiffAt (𝓡 4) 𝓘(ℝ,SU2Model) ∞
        (fun y : ASDGeometry.Complement G => ASDReference.endCoefficient E side y (s y)) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  let inc : ContMDiffMap (𝓡 4) (𝓡 4) (ASDGeometry.Complement G) (Completion.Ambient disk) ∞ :=
    ⟨Subtype.val,contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)⟩
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) inc
  intro side s hs q hq
  let e := if side then E.outer else E.inner
  letI : MemTrivializationAtlas e := by cases side <;> dsimp [e] <;> infer_instance
  let ep := e.pullback (FramedLine.complementInclusion G)
  letI : MemTrivializationAtlas ep := ⟨e,inferInstance,rfl⟩
  have he : ASDConfiguration.sectionTotal E s q ∈ ep.source := by
    rw [ep.mem_source]
    change q.val ∈ e.baseSet
    exact hq
  have h := (ep.contMDiffAt_iff he).mp (hs q)
  convert h.2 using 1
  funext y
  cases side <;> rfl

#print axioms original_actual_end_coefficient_of_smooth_section
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_SMOOTH_SECTION_HAS_SMOOTH_LITERAL_ENDCOEFFICIENT_IN_THE_PRESCRIBED_PULLBACK_FRAMING_NOT_FINITE_JET_TRANSPORT_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualEndCoefficientSmoothness

section OriginalActualEndSectionSmoothness
open ASDSectors

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1400000 in
theorem original_actual_end_section_of_smooth_section
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (s : ASDConfiguration.Section E), ASDConfiguration.SmoothSection E s →
    ∀ (p : UnitS3 × Completion.PositiveTime),
      ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk) →
      ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,SU2Model) ∞
        (ASDReference.endSection E side s) p := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side s hs p hp
  obtain ⟨U,f,hU,hpU,hval,hf,hdf⟩ := original_actual_end_has_same_complement_smooth_local_map G side p hp
  have hpoint : f p = ASDGeometry.endPoint G side p hp := Subtype.ext (hval p hpU)
  have hbase : (f p).val ∈ (if side then E.outer else E.inner).baseSet := by
    rw [hpoint]
    let ep : UnitS3 × Completion.EndTime := (p.1,Completion.positiveTimeToEndTime p.2)
    cases side
    · exact E.inner_end ⟨ep,rfl⟩
    · exact E.outer_end ⟨ep,rfl⟩
  have hcoeff := original_actual_end_coefficient_of_smooth_section E side s hs (f p) hbase
  have hcomp := hcoeff.comp p (hf p hpU)
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hpU] with z hz
  have hpz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk) := by
    rw [← hval z hz]
    exact (f z).property
  have hzpoint : ASDGeometry.endPoint G side z hpz = f z := Subtype.ext (hval z hz).symm
  change (if h : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)
    then ASDReference.endCoefficient E side (ASDGeometry.endPoint G side z h)
      (s (ASDGeometry.endPoint G side z h)) else 0) = _
  rw [dif_pos hpz,hzpoint]
  rfl

#print axioms original_actual_end_section_of_smooth_section
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_SMOOTH_RANK_TWO_SECTION_HAS_GENUINELY_SMOOTH_LITERAL_ENDSECTION_AT_EVERY_OFF_SURFACE_END_POINT_NOT_FINITE_JET_TRANSPORT_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualEndSectionSmoothness

section OriginalActualEndReferenceTimeNaturality
open ASDSectors

set_option maxHeartbeats 400000 in
theorem original_cylinder_mvfderiv_eq_of_SU2_coefficient_germ
    {f g : UnitS3 × Completion.PositiveTime → SU2Model}
    {p : UnitS3 × Completion.PositiveTime} (he : f =ᶠ[𝓝 p] g) :
    mvfderiv Completion.ambientEndModel f p = mvfderiv Completion.ambientEndModel g p := by
  have hd := he.mfderiv_eq (I := Completion.ambientEndModel) (I' := 𝓘(ℝ,SU2Model))
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun L => L v) hd
  have hto (x v : SU2Model) : NormedSpace.fromTangentSpace (𝕜 := ℝ) x v = v := rfl
  simpa [mvfderiv,hto,tangentSpaceCast] using hv

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1800000 in
/-- This is the actual reference derivative of two original smooth sections
whose literal prescribed coefficients agree after time translation. -/
theorem original_actual_reference_derivative_time_naturality
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G)
    (B : ASDReference.BoundaryConnections (K := K))
    (A : ASDConfiguration.SmoothSU2Connection E) (hA : ASDReference.EndReferenceCondition E B A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (a : ℝ) (ha : 0 ≤ a)
      (s0 s1 : ASDConfiguration.Section E),
      ASDConfiguration.SmoothSection E s0 → ASDConfiguration.SmoothSection E s1 →
      ASDReference.endSection E side s1 ∘ originalCylinderTimeShift a ha =ᶠ[𝓝 p]
        ASDReference.endSection E side s0 →
      let hps := original_actual_end_time_shift_preserves_complement G side p hp a ha;
      ∀ w : TangentSpace Completion.ambientEndModel p,
        ASDReference.endCoefficient E side
          (ASDGeometry.endPoint G side (originalCylinderTimeShift a ha p) hps)
          (A.val.val s1 (ASDGeometry.endPoint G side (originalCylinderTimeShift a ha p) hps)
            (ASDGeometry.endVector G side (originalCylinderTimeShift a ha p) hps w)) =
        ASDReference.endCoefficient E side (ASDGeometry.endPoint G side p hp)
          (A.val.val s0 (ASDGeometry.endPoint G side p hp) (ASDGeometry.endVector G side p hp w)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p ht hp a ha s0 s1 hs0 hs1 hgerm
  dsimp only
  intro w
  let hps := original_actual_end_time_shift_preserves_complement G side p hp a ha
  have hts : 1 < (originalCylinderTimeShift a ha p).2.val :=
    lt_of_lt_of_le ht (le_add_of_nonneg_right ha)
  have hs1end := (original_actual_end_section_of_smooth_section E side s1 hs1
    (originalCylinderTimeShift a ha p) hps).mdifferentiableAt (by simp)
  have hchain := mvfderiv_comp_apply p hs1end
    ((original_cylinder_time_shift_smooth a ha).contMDiffAt.mdifferentiableAt (by simp)) w
  rw [original_cylinder_time_shift_native_derivative_is_identity] at hchain
  have hder := DFunLike.congr_fun (original_cylinder_mvfderiv_eq_of_SU2_coefficient_germ hgerm) w
  have heq : ASDReference.endSection E side s1 (originalCylinderTimeShift a ha p) =
      ASDReference.endSection E side s0 p := hgerm.eq_of_nhds
  rw [hA side s1 hs1 (originalCylinderTimeShift a ha p) hts hps w,hA side s0 hs0 p ht hp w]
  rw [← hchain,hder,
    original_actual_end_boundary_connection_time_invariant G B side p hp a ha hps w,heq]

#print axioms original_actual_reference_derivative_time_naturality
run_cmd Lean.logInfo "AGY30:ORIGINAL_REFERENCE_ACTUAL_COVARIANT_DERIVATIVE_RESPECTS_LITERAL_SMOOTH_ENDSECTION_TIME_TRANSLATION_GERMS_NOT_ALL_FINITE_ADJOINT_JETS_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualEndReferenceTimeNaturality

section OriginalActualSmoothRankTwoTestSections
open ASDSectors

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1400000 in
/-- The native induced-adjoint connection can be tested against every actual
rank-two fiber vector using a genuine globally smooth original section. -/
theorem original_global_smooth_rank_two_section_with_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (q : ASDGeometry.Complement G) (v : E.Fiber q),
      ∃ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s ∧ s q = v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  let inc : ContMDiffMap (𝓡 4) (𝓡 4) (ASDGeometry.Complement G) (Completion.Ambient disk) ∞ :=
    ⟨Subtype.val,contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)⟩
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) inc
  intro q v
  obtain ⟨U,hU,hσ⟩ := FiberBundle.exists_contMDiffOn_extend (𝓡 4) SU2Model v (k := ∞)
  have hq : q ∈ interior U := mem_interior_iff_mem_nhds.mpr hU
  obtain ⟨s,hs,hgerm⟩ := original_local_smooth_section_has_global_germ
    (F := SU2Model) (V := E.Fiber) (interior U) isOpen_interior q hq
    (FiberBundle.extend SU2Model v) (hσ.mono interior_subset)
  have he : q ∈ {y : ASDGeometry.Complement G | s y = FiberBundle.extend SU2Model v y} :=
    mem_of_mem_nhds hgerm
  exact ⟨s,hs,he.trans (FiberBundle.extend_apply_self _ _)⟩

#print axioms original_global_smooth_rank_two_section_with_value
run_cmd Lean.logInfo "AGY30:EVERY_ACTUAL_RANK_TWO_FIBER_VECTOR_HAS_A_GENUINE_GLOBAL_SMOOTH_ORIGINAL_TEST_SECTION_NOT_ADJOINT_JET_TIME_TRANSPORT_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualSmoothRankTwoTestSections

section OriginalActualConstantFramingTestSections
open ASDSectors

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1600000 in
/-- A constant in the actual prescribed end framing is realized locally by
a globally smooth original section, with the same coefficient germ. -/
theorem original_global_smooth_section_with_constant_end_coefficient_germ
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (q : ASDGeometry.Complement G),
      q.val ∈ (if side then E.outer else E.inner).baseSet → ∀ v : SU2Model,
      ∃ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s ∧
        (fun y : ASDGeometry.Complement G => ASDReference.endCoefficient E side y (s y)) =ᶠ[𝓝 q]
          (fun _ => v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  let inc : ContMDiffMap (𝓡 4) (𝓡 4) (ASDGeometry.Complement G) (Completion.Ambient disk) ∞ :=
    ⟨Subtype.val,contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)⟩
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) inc
  intro side q hq v
  let e := if side then E.outer else E.inner
  letI : MemTrivializationAtlas e := by cases side <;> dsimp [e] <;> infer_instance
  let ep := e.pullback (FramedLine.complementInclusion G)
  letI : MemTrivializationAtlas ep := ⟨e,inferInstance,rfl⟩
  have hqep : q ∈ ep.baseSet := hq
  let σ : ASDConfiguration.Section E := fun y => ep.symm y v
  have hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun y => (⟨y,σ y⟩ : TotalSpace SU2Model E.Fiber)) ep.baseSet := by
    apply ep.contMDiffOn_section_baseSet_iff.mpr
    apply contMDiffOn_const.congr
    intro y hy
    change (ep ⟨y,ep.symm y v⟩).2 = v
    exact congrArg Prod.snd (ep.apply_mk_symm hy v)
  obtain ⟨s,hs,hgerm⟩ := original_local_smooth_section_has_global_germ
    (F := SU2Model) (V := E.Fiber) ep.baseSet ep.open_baseSet q hqep σ hσ
  refine ⟨s,hs,?_⟩
  filter_upwards [hgerm,ep.open_baseSet.mem_nhds hqep] with y hsy hy
  have hcoeff : ASDReference.endCoefficient E side y (s y) = (ep ⟨y,s y⟩).2 := by
    cases side <;> rfl
  rw [hcoeff,hsy]
  dsimp only [σ]
  exact congrArg Prod.snd (ep.apply_mk_symm hy v)

#print axioms original_global_smooth_section_with_constant_end_coefficient_germ
run_cmd Lean.logInfo "AGY30:CONSTANT_IN_THE_LITERAL_PRESCRIBED_END_FRAMING_IS_REALIZED_BY_A_GENUINE_GLOBAL_SMOOTH_ORIGINAL_SECTION_GERM_NOT_ALL_ADJOINT_JETS_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualConstantFramingTestSections

section OriginalActualConstantCylinderTestSections
open ASDSectors

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1400000 in
theorem original_global_smooth_section_with_constant_endSection_germ
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (v : SU2Model),
      ∃ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s ∧
        ASDReference.endSection E side s =ᶠ[𝓝 p] (fun _ => v) := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p hp v
  let q := ASDGeometry.endPoint G side p hp
  have hbase : q.val ∈ (if side then E.outer else E.inner).baseSet := by
    let ep : UnitS3 × Completion.EndTime := (p.1,Completion.positiveTimeToEndTime p.2)
    cases side
    · exact E.inner_end ⟨ep,rfl⟩
    · exact E.outer_end ⟨ep,rfl⟩
  obtain ⟨s,hs,hgerm⟩ := original_global_smooth_section_with_constant_end_coefficient_germ E side q hbase v
  obtain ⟨U,f,hU,hpU,hval,hf,hdf⟩ := original_actual_end_has_same_complement_smooth_local_map G side p hp
  have hpoint : f p = q := Subtype.ext (hval p hpU)
  have hgermf : (fun y : ASDGeometry.Complement G => ASDReference.endCoefficient E side y (s y)) =ᶠ[𝓝 (f p)]
      (fun _ => v) := by simpa only [hpoint] using hgerm
  have hnear := (hf p hpU).continuousAt.tendsto.eventually hgermf
  refine ⟨s,hs,?_⟩
  filter_upwards [hnear,hU.mem_nhds hpU] with z hz hzU
  have hpz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk) := by
    rw [← hval z hzU]
    exact (f z).property
  have hzpoint : ASDGeometry.endPoint G side z hpz = f z := Subtype.ext (hval z hzU).symm
  change (if h : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)
    then ASDReference.endCoefficient E side (ASDGeometry.endPoint G side z h)
      (s (ASDGeometry.endPoint G side z h)) else 0) = v
  rw [dif_pos hpz,hzpoint]
  exact hz

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
/-- The test is an actual globally smooth original section. Its reference
derivative in the literal framing is exactly the retained boundary matrix. -/
theorem original_actual_end_reference_has_constant_coefficient_tests
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G)
    (B : ASDReference.BoundaryConnections (K := K))
    (A : ASDConfiguration.SmoothSU2Connection E) (hA : ASDReference.EndReferenceCondition E B A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (v : SU2Model),
      ∃ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s ∧
        ASDReference.endSection E side s =ᶠ[𝓝 p] (fun _ => v) ∧
        ∀ w : TangentSpace Completion.ambientEndModel p,
          ASDReference.endCoefficient E side (ASDGeometry.endPoint G side p hp)
            (A.val.val s (ASDGeometry.endPoint G side p hp) (ASDGeometry.endVector G side p hp w)) =
          WithLp.toLp 2 (fun i => ∑ j : Fin 2,
            ((B side).val (ASDGeometry.endBoundaryPoint G side p hp)
              (ASDGeometry.endSpatialVector G side p hp w)) i j * v j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p ht hp v
  obtain ⟨s,hs,hgerm⟩ := original_global_smooth_section_with_constant_endSection_germ E side p hp v
  refine ⟨s,hs,hgerm,?_⟩
  intro w
  rw [hA side s hs p ht hp w,original_cylinder_mvfderiv_eq_of_SU2_coefficient_germ hgerm]
  simp only [mvfderiv_const,ContinuousLinearMap.zero_apply,zero_add,hgerm.eq_of_nhds]

#print axioms original_global_smooth_section_with_constant_endSection_germ
#print axioms original_actual_end_reference_has_constant_coefficient_tests
run_cmd Lean.logInfo "AGY30:ACTUAL_GLOBALLY_SMOOTH_ORIGINAL_TEST_SECTIONS_HAVE_LITERAL_CONSTANT_ENDSECTION_GERMS_AND_EXACT_RETAINED_BOUNDARY_REFERENCE_DERIVATIVES_NOT_ALL_FINITE_ADJOINT_JETS_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualConstantCylinderTestSections

section OriginalActualSmoothAdjointEvaluation
open ASDSectors

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1400000 in
theorem original_actual_smooth_adjoint_evaluation_on_original_section
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (T : ASDAdjoint.Section E) (s : ASDConfiguration.Section E),
      ASDAdjoint.SmoothSection E J T → ASDConfiguration.SmoothSection E s →
      ASDConfiguration.SmoothSection E
        (fun q => ASDAdjoint.AdjointFiber.toEnd _ (T q) (s q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  let inc : ContMDiffMap (𝓡 4) (𝓡 4) (ASDGeometry.Complement G) (Completion.Ambient disk) ∞ :=
    ⟨Subtype.val,contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)⟩
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) inc
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T s hT hs
  have hTtotal : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
      (fun q => (⟨q,T q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) := hT
  have hm := J.inclusion_smooth.comp hTtotal
  have hstotal : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (ASDConfiguration.sectionTotal E s) := hs
  exact hm.clm_bundle_apply hstotal

#print axioms original_actual_smooth_adjoint_evaluation_on_original_section
run_cmd Lean.logInfo "AGY30:ORIGINAL_ADJOINT_SMOOTH_SECTION_EVALUATES_SMOOTHLY_ON_ACTUAL_ORIGINAL_RANK_TWO_TEST_SECTION_VIA_LITERAL_INCLUSION_HOM_BUNDLE_NOT_ALL_FINITE_ADJOINT_JETS_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualSmoothAdjointEvaluation

section OriginalActualEndomorphismFraming
open ASDSectors

/-- Literal conjugation of the actual physical endomorphism by the prescribed
rank-two framing. No alternative adjoint norm is introduced. -/
def originalActualEndomorphismCoefficient
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (side : Bool)
    (q : ASDGeometry.Complement G) (T : ASDAdjoint.Fiber E q) : SU2Model →L[ℂ] SU2Model := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  cases side
  · exact (E.inner.continuousLinearMapAt ℂ q.val).comp
      ((ASDAdjoint.AdjointFiber.toEnd _ T).comp (E.inner.symmL ℂ q.val))
  · exact (E.outer.continuousLinearMapAt ℂ q.val).comp
      ((ASDAdjoint.AdjointFiber.toEnd _ T).comp (E.outer.symmL ℂ q.val))

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
theorem original_actual_endomorphism_coefficient_full_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (q : ASDGeometry.Complement G),
      q.val ∈ (if side then E.outer else E.inner).baseSet →
      ∀ (T : ASDAdjoint.Fiber E q) (v : SU2Model),
        originalActualEndomorphismCoefficient E side q T v =
          ASDReference.endCoefficient E side q
            (ASDAdjoint.AdjointFiber.toEnd _ T
              (if side then E.outer.symmL ℂ q.val v else E.inner.symmL ℂ q.val v)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side q hq T v
  cases side
  · change (E.inner.continuousLinearMapAt ℂ q.val)
        (ASDAdjoint.AdjointFiber.toEnd _ T (E.inner.symmL ℂ q.val v)) = _
    exact Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ) E.inner hq _
  · change (E.outer.continuousLinearMapAt ℂ q.val)
        (ASDAdjoint.AdjointFiber.toEnd _ T (E.outer.symmL ℂ q.val v)) = _
    exact Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ) E.outer hq _

def originalActualAdjointEndSection
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (side : Bool) (T : ASDAdjoint.Section E)
    (p : UnitS3 × Completion.PositiveTime) : SU2Model →L[ℝ] SU2Model := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  exact if hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)
    then (originalActualEndomorphismCoefficient E side (ASDGeometry.endPoint G side p hp)
      (T (ASDGeometry.endPoint G side p hp))).restrictScalars ℝ else 0

#print axioms original_actual_endomorphism_coefficient_full_value
run_cmd Lean.logInfo "AGY30:LITERAL_PHYSICAL_ENDOMORPHISM_CONJUGATION_BY_PRESCRIBED_ORIGINAL_END_FRAMING_AND_OFF_SURFACE_ENDSECTION_NOT_ALTERNATIVE_NORM_OR_ALL_NATIVE_JETS_NOT_PASS"
end OriginalActualEndomorphismFraming

section OriginalActualSmoothEndomorphismFraming
open ASDSectors

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
theorem original_actual_end_framing_inverse_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (q : ASDGeometry.Complement G),
      q.val ∈ (if side then E.outer else E.inner).baseSet → ∀ w : E.Fiber q,
      (if side then E.outer.symmL ℂ q.val (ASDReference.endCoefficient E side q w)
        else E.inner.symmL ℂ q.val (ASDReference.endCoefficient E side q w)) = w := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side q hq w
  cases side
  · change E.inner.symmL ℂ q.val ((E.inner ⟨q.val,w⟩).2) = w
    rw [E.inner.symmL_apply hq]
    exact E.inner.symm_apply_apply_mk hq w
  · change E.outer.symmL ℂ q.val ((E.outer ⟨q.val,w⟩).2) = w
    rw [E.outer.symmL_apply hq]
    exact E.outer.symm_apply_apply_mk hq w

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1800000 in
theorem original_actual_adjoint_endomorphism_coefficient_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
    ∀ (q : ASDGeometry.Complement G), q.val ∈ (if side then E.outer else E.inner).baseSet →
      ContMDiffAt (𝓡 4) 𝓘(ℝ,SU2Model →L[ℝ] SU2Model) ∞
        (fun y => (originalActualEndomorphismCoefficient E side y (T y)).restrictScalars ℝ) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side T hT q hq
  apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
  intro v
  obtain ⟨s,hs,hgerm⟩ := original_global_smooth_section_with_constant_end_coefficient_germ E side q hq v
  have hTs := original_actual_smooth_adjoint_evaluation_on_original_section E J T s hT hs
  have hcoeff := original_actual_end_coefficient_of_smooth_section E side
    (fun y => ASDAdjoint.AdjointFiber.toEnd _ (T y) (s y)) hTs q hq
  apply hcoeff.congr_of_eventuallyEq
  let e := if side then E.outer else E.inner
  have hopen : IsOpen {y : ASDGeometry.Complement G | y.val ∈ e.baseSet} :=
    e.open_baseSet.preimage continuous_subtype_val
  filter_upwards [hgerm,hopen.mem_nhds hq] with y hsy hy
  have hinv := original_actual_end_framing_inverse_value E side y hy (s y)
  rw [hsy] at hinv
  change originalActualEndomorphismCoefficient E side y (T y) v = _
  rw [original_actual_endomorphism_coefficient_full_value E side y hy (T y) v,hinv]

#print axioms original_actual_adjoint_endomorphism_coefficient_smooth
run_cmd Lean.logInfo "AGY30:ACTUAL_PHYSICAL_SMOOTH_ADJOINT_SECTION_HAS_GENUINELY_SMOOTH_LITERAL_END_FRAMING_CONJUGATION_FROM_TRUE_GLOBAL_CONSTANT_COEFFICIENT_TESTS_NOT_ALL_NATIVE_JETS_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualSmoothEndomorphismFraming

section OriginalActualEndAdjointUnitaryFraming
open ASDSectors

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1600000 in
/-- Reuse the genuine already-verified B38 adjoint isometry on the actual
unitary end framing. Its full value is the literal original conjugation. -/
theorem original_actual_end_adjoint_framing_from_existing_unitary_conjugation
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)),
      ∃ V : ASDAdjoint.Fiber E (ASDGeometry.endPoint G side p hp) ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel,
        ∀ T, ASDAdjoint.AdjointFiber.toEnd SU2Model (V T) =
          originalActualEndomorphismCoefficient E side (ASDGeometry.endPoint G side p hp) T := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p hp
  let q := ASDGeometry.endPoint G side p hp
  have hbase : q.val ∈ (if side then E.outer else E.inner).baseSet := by
    let ep : UnitS3 × Completion.EndTime := (p.1,Completion.positiveTimeToEndTime p.2)
    cases side
    · exact E.inner_end ⟨ep,rfl⟩
    · exact E.outer_end ⟨ep,rfl⟩
  obtain ⟨U,hU⟩ := original_actual_end_framing_is_unitary E side p hp
  have hinv (v : SU2Model) : U.symm v =
      (if side then E.outer.symmL ℂ q.val v else E.inner.symmL ℂ q.val v) := by
    have hc : ASDReference.endCoefficient E side q (U.symm v) = v :=
      (hU (U.symm v)).symm.trans (U.apply_symm_apply v)
    have hrec := original_actual_end_framing_inverse_value E side q hbase (U.symm v)
    rw [hc] at hrec
    exact hrec.symm
  refine ⟨AdjointUnitaryConjugation.adjointConjugation E q U,?_⟩
  intro T
  rw [congrFun (AdjointUnitaryConjugation.adjointConjugation_full_value E q U) T]
  apply ContinuousLinearMap.ext
  intro v
  change U (ASDAdjoint.AdjointFiber.toEnd _ T (U.symm v)) =
    originalActualEndomorphismCoefficient E side q T v
  rw [hU,original_actual_endomorphism_coefficient_full_value E side q hbase T v,hinv]

#print axioms original_actual_end_adjoint_framing_from_existing_unitary_conjugation
run_cmd Lean.logInfo "AGY30:EXISTING_B38_ACTUAL_ADJOINT_ISOMETRY_HAS_EXACT_LITERAL_ORIGINAL_END_FRAMING_CONJUGATION_VALUE_WITH_ORIGINAL_NORMALIZED_NORM_NOT_ALL_NATIVE_JETS_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualEndAdjointUnitaryFraming

section OriginalActualSmoothAdjointEndSection
open ASDSectors

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1600000 in
theorem original_actual_adjoint_endSection_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
    ∀ (p : UnitS3 × Completion.PositiveTime),
      ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk) →
      ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,SU2Model →L[ℝ] SU2Model) ∞
        (originalActualAdjointEndSection E side T) p := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side T hT p hp
  obtain ⟨U,f,hU,hpU,hval,hf,hdf⟩ := original_actual_end_has_same_complement_smooth_local_map G side p hp
  have hpoint : f p = ASDGeometry.endPoint G side p hp := Subtype.ext (hval p hpU)
  have hbase : (f p).val ∈ (if side then E.outer else E.inner).baseSet := by
    rw [hpoint]
    let ep : UnitS3 × Completion.EndTime := (p.1,Completion.positiveTimeToEndTime p.2)
    cases side
    · exact E.inner_end ⟨ep,rfl⟩
    · exact E.outer_end ⟨ep,rfl⟩
  have hcoeff := original_actual_adjoint_endomorphism_coefficient_smooth E J side T hT (f p) hbase
  have hcomp := hcoeff.comp p (hf p hpU)
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hpU] with z hz
  have hpz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk) := by
    rw [← hval z hz]
    exact (f z).property
  have hzpoint : ASDGeometry.endPoint G side z hpz = f z := Subtype.ext (hval z hz).symm
  change (if h : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)
    then (originalActualEndomorphismCoefficient E side (ASDGeometry.endPoint G side z h)
      (T (ASDGeometry.endPoint G side z h))).restrictScalars ℝ else 0) = _
  rw [dif_pos hpz,hzpoint]
  rfl

#print axioms original_actual_adjoint_endSection_smooth
run_cmd Lean.logInfo "AGY30:SAME_ACTUAL_PHYSICAL_ADJOINT_SECTION_HAS_SMOOTH_LITERAL_ENDSECTION_AT_EVERY_OFF_SURFACE_CYLINDER_POINT_WITH_ORIGINAL_FRAMING_AND_REUSED_B38_NORM_NOT_ALL_NATIVE_JETS_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualSmoothAdjointEndSection

section OriginalActualAdjointEndEvaluationGerms
open ASDSectors

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1600000 in
theorem original_actual_adjoint_evaluation_endSection_germ
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (T : ASDAdjoint.Section E) (s : ASDConfiguration.Section E) (v : SU2Model),
      ASDReference.endSection E side s =ᶠ[𝓝 p] (fun _ => v) →
      ASDReference.endSection E side
          (fun q => ASDAdjoint.AdjointFiber.toEnd _ (T q) (s q)) =ᶠ[𝓝 p]
        (fun z => originalActualAdjointEndSection E side T z v) := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p hp T s v hgerm
  obtain ⟨U,f,hU,hpU,hval,hf,hdf⟩ := original_actual_end_has_same_complement_smooth_local_map G side p hp
  filter_upwards [hgerm,hU.mem_nhds hpU] with z hsz hzU
  have hpz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk) := by
    rw [← hval z hzU]
    exact (f z).property
  let q := ASDGeometry.endPoint G side z hpz
  have hbase : q.val ∈ (if side then E.outer else E.inner).baseSet := by
    let ep : UnitS3 × Completion.EndTime := (z.1,Completion.positiveTimeToEndTime z.2)
    cases side
    · exact E.inner_end ⟨ep,rfl⟩
    · exact E.outer_end ⟨ep,rfl⟩
  have hsv : ASDReference.endCoefficient E side q (s q) = v := by
    simpa only [ASDReference.endSection,dif_pos hpz] using hsz
  have hinv := original_actual_end_framing_inverse_value E side q hbase (s q)
  rw [hsv] at hinv
  simp only [ASDReference.endSection,originalActualAdjointEndSection,dif_pos hpz]
  change ASDReference.endCoefficient E side q (ASDAdjoint.AdjointFiber.toEnd _ (T q) (s q)) =
    originalActualEndomorphismCoefficient E side q (T q) v
  rw [original_actual_endomorphism_coefficient_full_value E side q hbase (T q) v,hinv]

set_option maxHeartbeats 600000 in
theorem original_cylinder_mvfderiv_endomorphism_apply
    (M : UnitS3 × Completion.PositiveTime → SU2Model →L[ℝ] SU2Model)
    (p : UnitS3 × Completion.PositiveTime)
    (hM : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ,SU2Model →L[ℝ] SU2Model) M p)
    (v : SU2Model) (w : TangentSpace Completion.ambientEndModel p) :
    mvfderiv Completion.ambientEndModel (fun z => M z v) p w =
      (mvfderiv Completion.ambientEndModel M p w) v := by
  let L : (SU2Model →L[ℝ] SU2Model) →L[ℝ] SU2Model := ContinuousLinearMap.apply ℝ SU2Model v
  have h := mvfderiv_comp_apply p L.mdifferentiableAt hM w
  have hL : mvfderiv 𝓘(ℝ,SU2Model →L[ℝ] SU2Model) L (M p) = L := by
    rw [mvfderiv_eq_fderiv]
    exact L.hasFDerivAt.fderiv
  rw [hL] at h
  exact h

#print axioms original_actual_adjoint_evaluation_endSection_germ
#print axioms original_cylinder_mvfderiv_endomorphism_apply
run_cmd Lean.logInfo "AGY30:ACTUAL_SMOOTH_ORIGINAL_CONSTANT_COEFFICIENT_TESTS_READ_LITERAL_ADJOINT_ENDSECTION_EVALUATION_GERMS_AND_NATIVE_DIFFERENTIAL_EVALUATION_NOT_ALL_NATIVE_JETS_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualAdjointEndEvaluationGerms

section OriginalActualNativeAdjointEndFormula
open ASDSectors

def originalActualBoundaryEndAction
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (B : ASDReference.BoundaryConnections (K := K)) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
    (w : TangentSpace Completion.ambientEndModel p) (v : SU2Model) : SU2Model := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact WithLp.toLp 2 (fun i => ∑ j : Fin 2,
    ((B side).val (ASDGeometry.endBoundaryPoint G side p hp)
      (ASDGeometry.endSpatialVector G side p hp w)) i j * v j)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2500000 in
/-- The given native adjoint derivative, not a separately chosen model
operator, is the literal coefficient derivative plus the retained commutator. -/
theorem original_actual_native_adjoint_end_coefficient_formula
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (B : ASDReference.BoundaryConnections (K := K))
    (A : ASDConfiguration.SmoothSU2Connection E) (hA : ASDReference.EndReferenceCondition E B A)
    (D : ASDAdjoint.NativeAdjointConnection E J A.val.val) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
    ∀ (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (w : TangentSpace Completion.ambientEndModel p) (v : SU2Model),
      originalActualEndomorphismCoefficient E side (ASDGeometry.endPoint G side p hp)
          (D.val T (ASDGeometry.endPoint G side p hp) (ASDGeometry.endVector G side p hp w)) v =
        (mvfderiv Completion.ambientEndModel (originalActualAdjointEndSection E side T) p w) v +
          originalActualBoundaryEndAction G B side p hp w (originalActualAdjointEndSection E side T p v) -
          originalActualAdjointEndSection E side T p (originalActualBoundaryEndAction G B side p hp w v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro side T hT p ht hp w v
  let q := ASDGeometry.endPoint G side p hp
  let M := originalActualAdjointEndSection E side T
  have hbase : q.val ∈ (if side then E.outer else E.inner).baseSet := by
    let ep : UnitS3 × Completion.EndTime := (p.1,Completion.positiveTimeToEndTime p.2)
    cases side
    · exact E.inner_end ⟨ep,rfl⟩
    · exact E.outer_end ⟨ep,rfl⟩
  obtain ⟨U,hU⟩ := original_actual_end_framing_is_unitary E side p hp
  obtain ⟨s,hs,hgerm,href⟩ := original_actual_end_reference_has_constant_coefficient_tests E B A hA side p ht hp v
  let Ts : ASDConfiguration.Section E := fun y => ASDAdjoint.AdjointFiber.toEnd _ (T y) (s y)
  have hTs : ASDConfiguration.SmoothSection E Ts :=
    original_actual_smooth_adjoint_evaluation_on_original_section E J T s hT hs
  have hsv : U (s q) = v := by
    rw [hU]
    have h := hgerm.eq_of_nhds
    simpa only [ASDReference.endSection,dif_pos hp] using h
  have hMeval (R : ASDAdjoint.Fiber E q) (x : E.Fiber q) :
      originalActualEndomorphismCoefficient E side q R (U x) =
        U (ASDAdjoint.AdjointFiber.toEnd _ R x) := by
    rw [hU x,original_actual_endomorphism_coefficient_full_value E side q hbase R]
    rw [original_actual_end_framing_inverse_value E side q hbase x]
    exact (hU _).symm
  have hMread (x : SU2Model) : M p x = originalActualEndomorphismCoefficient E side q (T q) x := by
    classical
    simp only [M,originalActualAdjointEndSection,dif_pos hp]
    rfl
  have hAs : U (A.val.val s q (ASDGeometry.endVector G side p hp w)) =
      originalActualBoundaryEndAction G B side p hp w v := by
    rw [hU]
    exact href w
  have hgTs := original_actual_adjoint_evaluation_endSection_germ E side p hp T s v hgerm
  have hMdiff := (original_actual_adjoint_endSection_smooth E J side T hT p hp).mdifferentiableAt (by simp)
  have hderTs : mvfderiv Completion.ambientEndModel (ASDReference.endSection E side Ts) p w =
      (mvfderiv Completion.ambientEndModel M p w) v := by
    rw [original_cylinder_mvfderiv_eq_of_SU2_coefficient_germ hgTs]
    exact original_cylinder_mvfderiv_endomorphism_apply M p hMdiff v w
  have hvalTs : ASDReference.endSection E side Ts p = M p v := hgTs.eq_of_nhds
  have hATs : U (A.val.val Ts q (ASDGeometry.endVector G side p hp w)) =
      (mvfderiv Completion.ambientEndModel M p w) v +
        originalActualBoundaryEndAction G B side p hp w (M p v) := by
    rw [hU]
    have h := hA side Ts hTs p ht hp w
    rw [hderTs,hvalTs] at h
    exact h
  have hTAs : U (ASDAdjoint.AdjointFiber.toEnd _ (T q)
      (A.val.val s q (ASDGeometry.endVector G side p hp w))) =
      M p (originalActualBoundaryEndAction G B side p hp w v) := by
    rw [← hMeval (T q) (A.val.val s q (ASDGeometry.endVector G side p hp w)),hAs]
    exact (hMread _).symm
  have hD := D.property.2 T s hT (show ASDAdjoint.SmoothOriginalSection E s from hs)
    q (ASDGeometry.endVector G side p hp w)
  change ASDAdjoint.AdjointFiber.toEnd _ (D.val T q (ASDGeometry.endVector G side p hp w)) (s q) =
    A.val.val Ts q (ASDGeometry.endVector G side p hp w) -
      ASDAdjoint.AdjointFiber.toEnd _ (T q) (A.val.val s q (ASDGeometry.endVector G side p hp w)) at hD
  have hline := congrArg (fun x : E.Fiber q => U x) hD
  rw [map_sub] at hline
  calc
    _ = U (ASDAdjoint.AdjointFiber.toEnd _
        (D.val T q (ASDGeometry.endVector G side p hp w)) (s q)) := by
      simpa only [hsv] using hMeval (D.val T q (ASDGeometry.endVector G side p hp w)) (s q)
    _ = U (A.val.val Ts q (ASDGeometry.endVector G side p hp w)) -
        U (ASDAdjoint.AdjointFiber.toEnd _ (T q) (A.val.val s q (ASDGeometry.endVector G side p hp w))) := hline
    _ = _ := by rw [hATs,hTAs]

#print axioms original_actual_native_adjoint_end_coefficient_formula
run_cmd Lean.logInfo "AGY30:SAME_GIVEN_NATIVE_ADJOINT_CONNECTION_HAS_LITERAL_ORIGINAL_END_COEFFICIENT_DERIVATIVE_PLUS_RETAINED_BOUNDARY_COMMUTATOR_FROM_TRUE_GLOBAL_SMOOTH_TESTS_NOT_ALL_HIGHER_JETS_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualNativeAdjointEndFormula

section OriginalActualNativeAdjointEndTimeNaturality
open ASDSectors

set_option maxHeartbeats 400000 in
theorem original_cylinder_mvfderiv_eq_of_adjoint_endomorphism_germ
    {f g : UnitS3 × Completion.PositiveTime → SU2Model →L[ℝ] SU2Model}
    {p : UnitS3 × Completion.PositiveTime} (he : f =ᶠ[𝓝 p] g) :
    mvfderiv Completion.ambientEndModel f p = mvfderiv Completion.ambientEndModel g p := by
  have hd := he.mfderiv_eq (I := Completion.ambientEndModel) (I' := 𝓘(ℝ,SU2Model →L[ℝ] SU2Model))
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun L => L v) hd
  have hto (x v : SU2Model →L[ℝ] SU2Model) : NormedSpace.fromTangentSpace (𝕜 := ℝ) x v = v := rfl
  simpa [mvfderiv,hto,tangentSpaceCast] using hv

set_option maxHeartbeats 600000 in
theorem original_actual_boundary_end_action_time_invariant
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (B : ASDReference.BoundaryConnections (K := K)) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (a : ℝ) (ha : 0 ≤ a)
      (hps : ASDGeometry.openEndMap (d := disk) side (originalCylinderTimeShift a ha p) ∉
        Set.range (Completion.surfaceMap disk))
      (w : TangentSpace Completion.ambientEndModel p) (v : SU2Model),
      originalActualBoundaryEndAction G B side (originalCylinderTimeShift a ha p) hps w v =
        originalActualBoundaryEndAction G B side p hp w v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p hp a ha hps w v
  dsimp only [originalActualBoundaryEndAction]
  rw [original_actual_end_boundary_connection_time_invariant G B side p hp a ha hps w]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2000000 in
/-- Literal original coefficient germs related by time translation have
native adjoint derivatives with the same relation. All connection data are
the actual original ones. -/
theorem original_actual_native_adjoint_end_time_naturality
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (B : ASDReference.BoundaryConnections (K := K))
    (A : ASDConfiguration.SmoothSU2Connection E) (hA : ASDReference.EndReferenceCondition E B A)
    (D : ASDAdjoint.NativeAdjointConnection E J A.val.val) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (T0 T1 : ASDAdjoint.Section E),
      ASDAdjoint.SmoothSection E J T0 → ASDAdjoint.SmoothSection E J T1 →
    ∀ (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (a : ℝ) (ha : 0 ≤ a),
      originalActualAdjointEndSection E side T1 ∘ originalCylinderTimeShift a ha =ᶠ[𝓝 p]
        originalActualAdjointEndSection E side T0 →
      let hps := original_actual_end_time_shift_preserves_complement G side p hp a ha;
      ∀ w : TangentSpace Completion.ambientEndModel p,
        originalActualEndomorphismCoefficient E side
          (ASDGeometry.endPoint G side (originalCylinderTimeShift a ha p) hps)
          (D.val T1 (ASDGeometry.endPoint G side (originalCylinderTimeShift a ha p) hps)
            (ASDGeometry.endVector G side (originalCylinderTimeShift a ha p) hps w)) =
        originalActualEndomorphismCoefficient E side (ASDGeometry.endPoint G side p hp)
          (D.val T0 (ASDGeometry.endPoint G side p hp) (ASDGeometry.endVector G side p hp w)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side T0 T1 hT0 hT1 p ht hp a ha hgerm
  dsimp only
  intro w
  let hps := original_actual_end_time_shift_preserves_complement G side p hp a ha
  have hts : 1 < (originalCylinderTimeShift a ha p).2.val :=
    lt_of_lt_of_le ht (le_add_of_nonneg_right ha)
  have hM1 := (original_actual_adjoint_endSection_smooth E J side T1 hT1
    (originalCylinderTimeShift a ha p) hps).mdifferentiableAt (by simp)
  have hchain := mvfderiv_comp_apply p hM1
    ((original_cylinder_time_shift_smooth a ha).contMDiffAt.mdifferentiableAt (by simp)) w
  rw [original_cylinder_time_shift_native_derivative_is_identity] at hchain
  have hder := DFunLike.congr_fun (original_cylinder_mvfderiv_eq_of_adjoint_endomorphism_germ hgerm) w
  have hD : mvfderiv Completion.ambientEndModel (originalActualAdjointEndSection E side T1)
      (originalCylinderTimeShift a ha p) w =
      mvfderiv Completion.ambientEndModel (originalActualAdjointEndSection E side T0) p w :=
    hchain.symm.trans hder
  have hval : originalActualAdjointEndSection E side T1 (originalCylinderTimeShift a ha p) =
      originalActualAdjointEndSection E side T0 p := hgerm.eq_of_nhds
  apply ContinuousLinearMap.ext
  intro v
  rw [original_actual_native_adjoint_end_coefficient_formula E J B A hA D side T1 hT1
      (originalCylinderTimeShift a ha p) hts hps w v,
    original_actual_native_adjoint_end_coefficient_formula E J B A hA D side T0 hT0 p ht hp w v]
  rw [hD,hval,
    original_actual_boundary_end_action_time_invariant G B side p hp a ha hps w
      (originalActualAdjointEndSection E side T0 p v),
    original_actual_boundary_end_action_time_invariant G B side p hp a ha hps w v]

#print axioms original_actual_native_adjoint_end_time_naturality
run_cmd Lean.logInfo "AGY30:SAME_GIVEN_ORIGINAL_NATIVE_ADJOINT_CONNECTION_RESPECTS_LITERAL_ENDSECTION_TIME_TRANSLATION_GERMS_FROM_EXACT_RETAINED_COMMUTATOR_FORMULA_NOT_ALL_FINITE_TENSOR_JETS_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualNativeAdjointEndTimeNaturality

section OriginalActualAdjointCoefficientRetraction
open ASDSectors

set_option maxHeartbeats 600000 in
theorem original_model_adjoint_realEndInclusion_injective :
    Function.Injective (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model) := by
  intro T S h
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd SU2Model T = ASDAdjoint.AdjointFiber.toEnd SU2Model S
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun L : SU2Model →L[ℝ] SU2Model => L v) h

/-- A finite-dimensional continuous linear left inverse of the literal
original inclusion. Only its exact left-inverse value will be used. -/
def originalModelAdjointCoefficientRetraction :
    (SU2Model →L[ℝ] SU2Model) →L[ℝ] ASDAdjoint.AdjointModel :=
  LinearMap.toContinuousLinearMap
    (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model).toLinearMap.leftInverse

theorem original_model_adjoint_coefficient_retraction_full_value (T : ASDAdjoint.AdjointModel) :
    originalModelAdjointCoefficientRetraction (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model T) = T := by
  change (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model).toLinearMap.leftInverse
    ((ASDAdjoint.AdjointFiber.realEndInclusion SU2Model).toLinearMap T) = T
  exact LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr original_model_adjoint_realEndInclusion_injective) T

def originalActualAdjointEndCoefficient
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (side : Bool)
    (q : ASDGeometry.Complement G) (T : ASDAdjoint.Fiber E q) : ASDAdjoint.AdjointModel :=
  originalModelAdjointCoefficientRetraction
    ((originalActualEndomorphismCoefficient E side q T).restrictScalars ℝ)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1400000 in
/-- On each actual end this coefficient is the existing B38 isometry,
with the exact original normalized adjoint norm. -/
theorem original_actual_adjoint_end_coefficient_is_same_unitary_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)),
      ∃ V : ASDAdjoint.Fiber E (ASDGeometry.endPoint G side p hp) ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel,
        ∀ T, originalActualAdjointEndCoefficient E side (ASDGeometry.endPoint G side p hp) T = V T := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p hp
  obtain ⟨V,hV⟩ := original_actual_end_adjoint_framing_from_existing_unitary_conjugation E side p hp
  refine ⟨V,?_⟩
  intro T
  unfold originalActualAdjointEndCoefficient
  rw [← hV T]
  exact original_model_adjoint_coefficient_retraction_full_value (V T)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
theorem original_actual_adjoint_end_coefficient_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
    ∀ (q : ASDGeometry.Complement G), q.val ∈ (if side then E.outer else E.inner).baseSet →
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞
        (fun y => originalActualAdjointEndCoefficient E side y (T y)) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side T hT q hq
  exact originalModelAdjointCoefficientRetraction.contDiff.contMDiff.contMDiffAt.comp q
    (original_actual_adjoint_endomorphism_coefficient_smooth E J side T hT q hq)

#print axioms original_model_adjoint_coefficient_retraction_full_value
#print axioms original_actual_adjoint_end_coefficient_is_same_unitary_value
#print axioms original_actual_adjoint_end_coefficient_smooth
run_cmd Lean.logInfo "AGY30:ACTUAL_END_COEFFICIENT_IN_ORIGINAL_ADJOINT_MODEL_IS_SMOOTH_AND_EXACTLY_EXISTING_B38_NORMALIZED_UNITARY_VALUE_VIA_PROVED_LINEAR_LEFT_INVERSE_NOT_ARBITRARY_OR_CHANGED_NORM_NOT_INVERSE_BUNDLE_SMOOTHNESS_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualAdjointCoefficientRetraction

section OriginalActualAdjointEndCoefficientLinear
open ASDSectors

def originalActualEndomorphismCoefficientLinear
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (side : Bool) (q : ASDGeometry.Complement G) :
    ASDAdjoint.Fiber E q →L[ℝ] (SU2Model →L[ℂ] SU2Model) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact LinearMap.toContinuousLinearMap {
    toFun T := originalActualEndomorphismCoefficient E side q T
    map_add' T S := by
      apply ContinuousLinearMap.ext
      intro v
      cases side
      · change (E.inner.continuousLinearMapAt ℂ q.val)
          (ASDAdjoint.AdjointFiber.toEnd _ T (E.inner.symmL ℂ q.val v) +
            ASDAdjoint.AdjointFiber.toEnd _ S (E.inner.symmL ℂ q.val v)) = _
        exact map_add (E.inner.continuousLinearMapAt ℂ q.val) _ _
      · change (E.outer.continuousLinearMapAt ℂ q.val)
          (ASDAdjoint.AdjointFiber.toEnd _ T (E.outer.symmL ℂ q.val v) +
            ASDAdjoint.AdjointFiber.toEnd _ S (E.outer.symmL ℂ q.val v)) = _
        exact map_add (E.outer.continuousLinearMapAt ℂ q.val) _ _
    map_smul' r T := by
      apply ContinuousLinearMap.ext
      intro v
      cases side
      · change (E.inner.continuousLinearMapAt ℂ q.val)
          ((r : ℂ) • ASDAdjoint.AdjointFiber.toEnd _ T (E.inner.symmL ℂ q.val v)) =
          r • (E.inner.continuousLinearMapAt ℂ q.val)
            (ASDAdjoint.AdjointFiber.toEnd _ T (E.inner.symmL ℂ q.val v))
        rw [map_smul]
        exact IsScalarTower.algebraMap_smul ℂ r _
      · change (E.outer.continuousLinearMapAt ℂ q.val)
          ((r : ℂ) • ASDAdjoint.AdjointFiber.toEnd _ T (E.outer.symmL ℂ q.val v)) =
          r • (E.outer.continuousLinearMapAt ℂ q.val)
            (ASDAdjoint.AdjointFiber.toEnd _ T (E.outer.symmL ℂ q.val v))
        rw [map_smul]
        exact IsScalarTower.algebraMap_smul ℂ r _ }

theorem original_actual_endomorphism_coefficient_linear_full_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (side : Bool) (q : ASDGeometry.Complement G)
    (T : ASDAdjoint.Fiber E q) :
    originalActualEndomorphismCoefficientLinear E side q T = originalActualEndomorphismCoefficient E side q T := by
  cases side <;> apply ContinuousLinearMap.ext <;> intro v <;> rfl

def originalActualAdjointEndCoefficientLinear
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (side : Bool) (q : ASDGeometry.Complement G) :
    ASDAdjoint.Fiber E q →L[ℝ] ASDAdjoint.AdjointModel :=
  originalModelAdjointCoefficientRetraction.comp
    ((ContinuousLinearMap.restrictScalarsL ℂ SU2Model SU2Model ℝ ℝ).comp
      (originalActualEndomorphismCoefficientLinear E side q))

theorem original_actual_adjoint_end_coefficient_linear_full_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (side : Bool) (q : ASDGeometry.Complement G)
    (T : ASDAdjoint.Fiber E q) :
    originalActualAdjointEndCoefficientLinear E side q T = originalActualAdjointEndCoefficient E side q T := by
  change originalModelAdjointCoefficientRetraction
    ((originalActualEndomorphismCoefficientLinear E side q T).restrictScalars ℝ) = _
  rw [original_actual_endomorphism_coefficient_linear_full_value]
  rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
theorem original_actual_adjoint_end_coefficient_linear_isInvertible
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)),
      (originalActualAdjointEndCoefficientLinear E side (ASDGeometry.endPoint G side p hp)).IsInvertible := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p hp
  obtain ⟨V,hV⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value E side p hp
  refine ⟨V.toContinuousLinearEquiv,?_⟩
  apply ContinuousLinearMap.ext
  intro T
  exact ((original_actual_adjoint_end_coefficient_linear_full_value E side
    (ASDGeometry.endPoint G side p hp) T).trans (hV T)).symm

#print axioms original_actual_adjoint_end_coefficient_linear_full_value
#print axioms original_actual_adjoint_end_coefficient_linear_isInvertible
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_ADJOINT_END_COEFFICIENT_IS_A_LITERAL_BOUNDED_LINEAR_MAP_AND_EXISTING_B38_SUPPLIES_ITS_GENUINE_INVERTIBILITY_AT_EVERY_ACTUAL_END_POINT_NOT_SMOOTH_INVERSE_BUNDLE_MAP_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualAdjointEndCoefficientLinear

section OriginalActualSmoothAdjointEndTransition
open ASDSectors

def originalActualAdjointEndTransition
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    Bool → ASDGeometry.Complement G → ASDGeometry.Complement G →
      ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro side a q
  exact (originalActualAdjointEndCoefficientLinear E side q).comp
    ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).symmL ℝ q)

theorem original_actual_adjoint_end_transition_full_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (side : Bool) (a q : ASDGeometry.Complement G) (v : ASDAdjoint.AdjointModel),
      originalActualAdjointEndTransition E J side a q v = originalActualAdjointEndCoefficient E side q
        ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).symmL ℝ q v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro side a q v
  exact original_actual_adjoint_end_coefficient_linear_full_value E side q _

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1800000 in
theorem original_actual_adjoint_end_transition_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (side : Bool) (a q : ASDGeometry.Complement G),
      q ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet →
      q.val ∈ (if side then E.outer else E.inner).baseSet →
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) ∞
        (originalActualAdjointEndTransition E J side a) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro side a q hqa hq
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
  intro v
  let σ : ASDAdjoint.Section E := fun y => e.symmL ℝ y v
  have hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
      (fun y => (⟨y,σ y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) e.baseSet := by
    apply e.contMDiffOn_section_baseSet_iff.mpr
    apply contMDiffOn_const.congr
    intro y hy
    change (e ⟨y,e.symmL ℝ y v⟩).2 = v
    rw [e.symmL_apply hy]
    exact congrArg Prod.snd (e.apply_mk_symm hy v)
  obtain ⟨T,hT,hgerm⟩ := original_local_smooth_section_has_global_germ
    (F := ASDAdjoint.AdjointModel) (V := ASDAdjoint.Fiber E) e.baseSet e.open_baseSet q hqa σ hσ
  have hcoeff := original_actual_adjoint_end_coefficient_smooth E J side T hT q hq
  apply hcoeff.congr_of_eventuallyEq
  filter_upwards [hgerm] with y hy
  rw [original_actual_adjoint_end_transition_full_value E J side a y v,hy]

#print axioms original_actual_adjoint_end_transition_smooth
run_cmd Lean.logInfo "AGY30:THE_LITERAL_TRANSITION_FROM_ORIGINAL_NATIVE_ADJOINT_BUNDLE_CHART_TO_PRESCRIBED_ACTUAL_END_COEFFICIENT_IS_GENUINELY_SMOOTH_USING_ORIGINAL_GLOBAL_SECTION_GERMS_NOT_SMOOTH_INVERSE_BUNDLE_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualSmoothAdjointEndTransition

section OriginalActualInverseAdjointEndTransition
open ASDSectors

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1600000 in
theorem original_actual_adjoint_end_transition_isInvertible
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (side : Bool) (a : ASDGeometry.Complement G) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)),
      ASDGeometry.endPoint G side p hp ∈
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet →
      (originalActualAdjointEndTransition E J side a (ASDGeometry.endPoint G side p hp)).IsInvertible := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro side a p hp hqa
  let q := ASDGeometry.endPoint G side p hp
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  let L := e.continuousLinearEquivAt ℝ q hqa
  obtain ⟨V,hV⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value E side p hp
  let W := L.symm.trans V.toContinuousLinearEquiv
  refine ⟨W,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have hsymm : L.symm v = e.symmL ℝ q v :=
    congrFun (e.symm_continuousLinearEquivAt_eq (R := ℝ) hqa) v
  change V (L.symm v) = originalActualAdjointEndTransition E J side a q v
  calc
    _ = V (e.symmL ℝ q v) := congrArg V hsymm
    _ = originalActualAdjointEndCoefficient E side q (e.symmL ℝ q v) := (hV _).symm
    _ = _ := (original_actual_adjoint_end_transition_full_value E J side a q v).symm

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1400000 in
theorem original_actual_adjoint_end_transition_inverse_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (side : Bool) (a : ASDGeometry.Complement G) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)),
      ASDGeometry.endPoint G side p hp ∈
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet →
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) ∞
        (fun q => (originalActualAdjointEndTransition E J side a q).inverse)
          (ASDGeometry.endPoint G side p hp) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro side a p hp hqa
  let q := ASDGeometry.endPoint G side p hp
  have hbase : q.val ∈ (if side then E.outer else E.inner).baseSet := by
    let ep : UnitS3 × Completion.EndTime := (p.1,Completion.positiveTimeToEndTime p.2)
    cases side
    · exact E.inner_end ⟨ep,rfl⟩
    · exact E.outer_end ⟨ep,rfl⟩
  have hL := original_actual_adjoint_end_transition_smooth E J side a q hqa hbase
  have hinv := original_actual_adjoint_end_transition_isInvertible E J side a p hp hqa
  exact hinv.contDiffAt_map_inverse.comp_contMDiffAt hL

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2000000 in
/-- A genuinely smooth original adjoint section realizes any smooth end
coefficient germ, using the actual native bundle chart and its actual inverse
transition. This supplies a local section rather than assuming one. -/
theorem original_actual_smooth_end_coefficient_has_native_local_section
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (F : ASDGeometry.Complement G → ASDAdjoint.AdjointModel),
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞ F (ASDGeometry.endPoint G side p hp) →
      ∃ T : ASDAdjoint.Section E,
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
          (fun q => (⟨q,T q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
            (ASDGeometry.endPoint G side p hp) ∧
        (fun q => originalActualAdjointEndCoefficient E side q (T q)) =ᶠ[𝓝 (ASDGeometry.endPoint G side p hp)] F := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro side p hp F hF
  let q0 := ASDGeometry.endPoint G side p hp
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q0
  have hq : q0 ∈ e.baseSet := mem_baseSet_trivializationAt _ _ q0
  let L := originalActualAdjointEndTransition E J side q0
  let c : ASDGeometry.Complement G → ASDAdjoint.AdjointModel := fun q => (L q).inverse (F q)
  let T : ASDAdjoint.Section E := fun q => e.symmL ℝ q (c q)
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞ c q0 :=
    (original_actual_adjoint_end_transition_inverse_smooth E J side q0 p hp hq).clm_apply hF
  have hT : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
      (fun q => (⟨q,T q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q0 := by
    apply (e.contMDiffAt_section_iff hq).mpr
    apply hc.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hq] with q hqe
    change (e ⟨q,e.symmL ℝ q (c q)⟩).2 = c q
    rw [e.symmL_apply hqe]
    exact congrArg Prod.snd (e.apply_mk_symm hqe (c q))
  have hbase : q0.val ∈ (if side then E.outer else E.inner).baseSet := by
    let ep : UnitS3 × Completion.EndTime := (p.1,Completion.positiveTimeToEndTime p.2)
    cases side
    · exact E.inner_end ⟨ep,rfl⟩
    · exact E.outer_end ⟨ep,rfl⟩
  have hL := original_actual_adjoint_end_transition_smooth E J side q0 q0 hq hbase
  have hinv := original_actual_adjoint_end_transition_isInvertible E J side q0 p hp hq
  have hnear : ∀ᶠ q in 𝓝 q0, (L q).IsInvertible := hL.continuousAt.tendsto.eventually hinv.eventually_nhds
  refine ⟨T,hT,?_⟩
  filter_upwards [hnear] with q hqi
  change originalActualAdjointEndCoefficient E side q (e.symmL ℝ q ((L q).inverse (F q))) = F q
  rw [← original_actual_adjoint_end_transition_full_value E J side q0 q ((L q).inverse (F q))]
  exact hqi.self_apply_inverse (F q)

#print axioms original_actual_adjoint_end_transition_inverse_smooth
#print axioms original_actual_smooth_end_coefficient_has_native_local_section
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_ADJOINT_END_TRANSITION_HAS_GENUINELY_SMOOTH_INVERSE_AND_CONSTRUCTS_ORIGINAL_LOCAL_SMOOTH_SECTION_WITH_EVERY_SMOOTH_END_COEFFICIENT_GERM_NOT_ALL_FINITE_TENSOR_JETS_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualInverseAdjointEndTransition

section OriginalActualGlobalAdjointEndReconstruction
open ASDSectors

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2500000 in
/-- Smooth end coefficients on an actual native open neighborhood are supplied
by a genuinely globally smooth original adjoint section with the same germ. -/
theorem original_actual_smooth_end_coefficient_has_global_section_germ
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (O : Set (ASDGeometry.Complement G)), IsOpen O → ASDGeometry.endPoint G side p hp ∈ O →
    ∀ (F : ASDGeometry.Complement G → ASDAdjoint.AdjointModel),
      ContMDiffOn (𝓡 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞ F O →
      ∃ T : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J T ∧
        (fun q => originalActualAdjointEndCoefficient E side q (T q)) =ᶠ[𝓝 (ASDGeometry.endPoint G side p hp)] F := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro side p hp O hO hpO F hF
  let q0 := ASDGeometry.endPoint G side p hp
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q0
  let ef := if side then E.outer else E.inner
  let A := e.baseSet ∩ {q : ASDGeometry.Complement G | q.val ∈ ef.baseSet}
  let L := originalActualAdjointEndTransition E J side q0
  have hqJ : q0 ∈ e.baseSet := mem_baseSet_trivializationAt _ _ q0
  have hqE : q0.val ∈ ef.baseSet := by
    let ep : UnitS3 × Completion.EndTime := (p.1,Completion.positiveTimeToEndTime p.2)
    cases side
    · exact E.inner_end ⟨ep,rfl⟩
    · exact E.outer_end ⟨ep,rfl⟩
  have hA : IsOpen A := e.open_baseSet.inter (ef.open_baseSet.preimage continuous_subtype_val)
  have hL0 := original_actual_adjoint_end_transition_smooth E J side q0 q0 hqJ hqE
  have hi0 := original_actual_adjoint_end_transition_isInvertible E J side q0 p hp hqJ
  have hnear : ∀ᶠ q in 𝓝 q0, (L q).IsInvertible := hL0.continuousAt.tendsto.eventually hi0.eventually_nhds
  obtain ⟨U,hUinv,hU,hqU⟩ := mem_nhds_iff.mp hnear
  let W := (O ∩ A) ∩ U
  have hW : IsOpen W := (hO.inter hA).inter hU
  have hqW : q0 ∈ W := ⟨⟨hpO,hqJ,hqE⟩,hqU⟩
  let c : ASDGeometry.Complement G → ASDAdjoint.AdjointModel := fun q => (L q).inverse (F q)
  let σ : ASDAdjoint.Section E := fun q => e.symmL ℝ q (c q)
  have hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
      (fun q => (⟨q,σ q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) W := by
    intro q hq
    have hLq := original_actual_adjoint_end_transition_smooth E J side q0 q hq.1.2.1 hq.1.2.2
    have hFq := (hF q hq.1.1).contMDiffAt (hO.mem_nhds hq.1.1)
    have hiq : (L q).IsInvertible := hUinv hq.2
    have hcq : ContMDiffAt (𝓡 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞ c q :=
      (hiq.contDiffAt_map_inverse.comp_contMDiffAt hLq).clm_apply hFq
    apply ContMDiffAt.contMDiffWithinAt
    apply (e.contMDiffAt_section_iff hq.1.2.1).mpr
    apply hcq.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hq.1.2.1] with y hy
    change (e ⟨y,e.symmL ℝ y (c y)⟩).2 = c y
    rw [e.symmL_apply hy]
    exact congrArg Prod.snd (e.apply_mk_symm hy (c y))
  obtain ⟨T,hT,hgerm⟩ := original_local_smooth_section_has_global_germ
    (F := ASDAdjoint.AdjointModel) (V := ASDAdjoint.Fiber E) W hW q0 hqW σ hσ
  refine ⟨T,hT,?_⟩
  filter_upwards [hgerm,hW.mem_nhds hqW] with q hTq hq
  rw [hTq]
  change originalActualAdjointEndCoefficient E side q (e.symmL ℝ q ((L q).inverse (F q))) = F q
  rw [← original_actual_adjoint_end_transition_full_value E J side q0 q ((L q).inverse (F q))]
  exact (hUinv hq.2).self_apply_inverse (F q)

#print axioms original_actual_smooth_end_coefficient_has_global_section_germ
run_cmd Lean.logInfo "AGY30:SMOOTH_ORIGINAL_END_COEFFICIENT_ON_NATIVE_OPEN_SET_HAS_A_GENUINE_GLOBALLY_SMOOTH_ORIGINAL_ADJOINT_SECTION_WITH_IDENTICAL_GERM_BY_ACTUAL_INVERSE_TRANSITION_AND_BUMP_NOT_ALL_FINITE_TENSOR_JETS_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualGlobalAdjointEndReconstruction

section OriginalActualAdjointTimePullbackSupplier
open ASDSectors

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
theorem original_actual_end_adjoint_coefficient_recovers_endSection
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (T : ASDAdjoint.Section E) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)),
      ASDAdjoint.AdjointFiber.realEndInclusion SU2Model
        (originalActualAdjointEndCoefficient E side (ASDGeometry.endPoint G side p hp)
          (T (ASDGeometry.endPoint G side p hp))) = originalActualAdjointEndSection E side T p := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side T p hp
  let q := ASDGeometry.endPoint G side p hp
  obtain ⟨V,hV⟩ := original_actual_end_adjoint_framing_from_existing_unitary_conjugation E side p hp
  unfold originalActualAdjointEndCoefficient
  simp only [originalActualAdjointEndSection,dif_pos hp]
  rw [← hV (T q)]
  exact congrArg (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model)
    (original_model_adjoint_coefficient_retraction_full_value (V (T q)))

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 3000000 in
/-- Actual original geometry and the proved smooth inverse end framing
supply a globally smooth original pullback section. Its coefficient germ
is the literal time translation, with no additional section supplier. -/
theorem original_actual_smooth_adjoint_time_pullback_has_global_section
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement G)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
    ∀ (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (a : ℝ) (ha : 0 ≤ a) (T1 : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T1 →
      ∃ T0 : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J T0 ∧
        originalActualAdjointEndSection E side T1 ∘ originalCylinderTimeShift a ha =ᶠ[𝓝 p]
          originalActualAdjointEndSection E side T0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side region hregion hread p ht hp a ha T1 hT1
  let q0 := ASDGeometry.endPoint G side p hp
  obtain ⟨F,U,hU,hqU,hUregion,hF,hvalues⟩ :=
    original_actual_end_has_native_smooth_local_time_translation G side region hregion hread p ht hp a ha
  let C1 : ASDGeometry.Complement G → ASDAdjoint.AdjointModel :=
    fun q => originalActualAdjointEndCoefficient E side q (T1 q)
  have hC : ContMDiffOn (𝓡 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞ (C1 ∘ F) U := by
    intro q hq
    obtain ⟨z,hz,htz,hzq⟩ := (hread q).mp (hUregion hq)
    have hzU : ASDGeometry.endPoint G side z hz ∈ U := by rw [hzq]; exact hq
    have hFq : F q = ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z)
        (original_actual_end_time_shift_preserves_complement G side z hz a ha) := by
      rw [← hzq]
      exact hvalues z hz hzU
    have hbase : (F q).val ∈ (if side then E.outer else E.inner).baseSet := by
      rw [hFq]
      let ep : UnitS3 × Completion.EndTime :=
        (z.1,Completion.positiveTimeToEndTime (originalCylinderTimeShift a ha z).2)
      cases side
      · exact E.inner_end ⟨ep,rfl⟩
      · exact E.outer_end ⟨ep,rfl⟩
    exact ((original_actual_adjoint_end_coefficient_smooth E J side T1 hT1 (F q) hbase).comp q
      (hF q hq)).contMDiffWithinAt
  obtain ⟨T0,hT0,hgerm⟩ := original_actual_smooth_end_coefficient_has_global_section_germ E J
    side p hp U hU hqU (C1 ∘ F) hC
  obtain ⟨V,g,hV,hpV,hgval,hg,hgd⟩ := original_actual_end_has_same_complement_smooth_local_map G side p hp
  have hgp : g p = q0 := Subtype.ext (hgval p hpV)
  have hgermg : (fun q => originalActualAdjointEndCoefficient E side q (T0 q)) =ᶠ[𝓝 (g p)] (C1 ∘ F) := by
    simpa only [hgp] using hgerm
  have hnearC := (hg p hpV).continuousAt.tendsto.eventually hgermg
  have hgpU : g p ∈ U := by rw [hgp]; exact hqU
  have hnearU := (hg p hpV).continuousAt.preimage_mem_nhds (hU.mem_nhds hgpU)
  refine ⟨T0,hT0,?_⟩
  filter_upwards [hnearC,hnearU,hV.mem_nhds hpV] with z hcz hzU hzV
  have hpz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk) := by
    rw [← hgval z hzV]
    exact (g z).property
  let qz := ASDGeometry.endPoint G side z hpz
  have hqzg : qz = g z := Subtype.ext (hgval z hzV).symm
  have hqzU : qz ∈ U := by rw [hqzg]; exact hzU
  have hFz := hvalues z hpz hqzU
  let hps := original_actual_end_time_shift_preserves_complement G side z hpz a ha
  have hcoef : originalActualAdjointEndCoefficient E side qz (T0 qz) =
      originalActualAdjointEndCoefficient E side
        (ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z) hps)
        (T1 (ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z) hps)) := by
    rw [← hqzg] at hcz
    dsimp only [Function.comp_apply] at hcz
    rw [hFz] at hcz
    exact hcz
  change originalActualAdjointEndSection E side T1 (originalCylinderTimeShift a ha z) =
    originalActualAdjointEndSection E side T0 z
  calc
    _ = ASDAdjoint.AdjointFiber.realEndInclusion SU2Model
        (originalActualAdjointEndCoefficient E side
          (ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z) hps)
          (T1 (ASDGeometry.endPoint G side (originalCylinderTimeShift a ha z) hps))) :=
      (original_actual_end_adjoint_coefficient_recovers_endSection E side T1
        (originalCylinderTimeShift a ha z) hps).symm
    _ = ASDAdjoint.AdjointFiber.realEndInclusion SU2Model
        (originalActualAdjointEndCoefficient E side qz (T0 qz)) :=
      congrArg (ASDAdjoint.AdjointFiber.realEndInclusion SU2Model) hcoef.symm
    _ = _ := original_actual_end_adjoint_coefficient_recovers_endSection E side T0 z hpz

#print axioms original_actual_smooth_adjoint_time_pullback_has_global_section
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_GEOMETRY_AND_INVERSE_END_FRAMING_SUPPLY_GENUINE_GLOBAL_SMOOTH_ADJOINT_TIME_PULLBACK_SECTION_WITH_LITERAL_ENDSECTION_GERM_NOT_EXTRA_SUPPLIER_NOT_ALL_FINITE_TENSOR_JETS_OR_GLOBAL_H4_NOT_PASS"
end OriginalActualAdjointTimePullbackSupplier

section SameOriginalRawActualAdjointEndFirstJetTransport
open ASDSectors

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1600000 in
/-- The actual Raw values supply both the original smooth pullback section
and its exact first native covariant jet under the same end translation. -/
theorem same_original_raw_end_smooth_adjoint_time_pullback_supplies_first_jet
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement S.completion)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
    ∀ (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk))
      (a : ℝ) (ha : 0 ≤ a) (T1 : ASDAdjoint.Section S.bundle),
      ASDAdjoint.SmoothSection S.bundle S.adjoint T1 →
      let hps := original_actual_end_time_shift_preserves_complement S.completion side p hp a ha;
      ∃ T0 : ASDAdjoint.Section S.bundle, ASDAdjoint.SmoothSection S.bundle S.adjoint T0 ∧
        (originalActualAdjointEndSection S.bundle side T1 ∘ originalCylinderTimeShift a ha =ᶠ[𝓝 p]
          originalActualAdjointEndSection S.bundle side T0) ∧
        ∀ w : TangentSpace Completion.ambientEndModel p,
          originalActualEndomorphismCoefficient S.bundle side
            (ASDGeometry.endPoint S.completion side (originalCylinderTimeShift a ha p) hps)
            (S.nativeAdjoint.val T1
              (ASDGeometry.endPoint S.completion side (originalCylinderTimeShift a ha p) hps)
              (ASDGeometry.endVector S.completion side (originalCylinderTimeShift a ha p) hps w)) =
          originalActualEndomorphismCoefficient S.bundle side (ASDGeometry.endPoint S.completion side p hp)
            (S.nativeAdjoint.val T0 (ASDGeometry.endPoint S.completion side p hp)
              (ASDGeometry.endVector S.completion side p hp w)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro side region hregion hread p ht hp a ha T1 hT1
  dsimp only
  obtain ⟨T0,hT0,hgerm⟩ := original_actual_smooth_adjoint_time_pullback_has_global_section
    S.bundle S.adjoint side region hregion hread p ht hp a ha T1 hT1
  refine ⟨T0,hT0,hgerm,?_⟩
  exact original_actual_native_adjoint_end_time_naturality S.bundle S.adjoint S.boundary
    S.reference hS.ends S.nativeAdjoint side T0 T1 hT0 hT1 p ht hp a ha hgerm

#print axioms same_original_raw_end_smooth_adjoint_time_pullback_supplies_first_jet
run_cmd Lean.logInfo "AGY30:SAME_RAW_VALUES_SUPPLY_GENUINE_GLOBAL_ORIGINAL_ADJOINT_TIME_PULLBACK_SECTION_AND_EXACT_FIRST_NATIVE_COVARIANT_JET_NOT_ALL_HIGHER_RANK_TENSOR_JETS_OR_BOTH_END_GLOBAL_H4_NOT_PASS"
end SameOriginalRawActualAdjointEndFirstJetTransport

end KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
