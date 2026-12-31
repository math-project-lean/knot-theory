import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.NormNum
import KnotHolonomy.ProofExecution20261113.NativeTensorComponents
import KnotHolonomy.ProofExecution20261113.SourceNativeJetReadout
import KnotHolonomy.FullContracts20261013.FloerGeometricContracts
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeVolumeCoordinates
import KnotHolonomy.Dots.Development.SphereIntegration.FrameRegularity
import KnotHolonomy.ProofExecution20261113.LiteralJetReadout
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.WithDensity
import KnotHolonomy.Dots.Development.SphereIntegration.ComplementChart
import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldMatrixCalculus
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.Order.Compact
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
import KnotHolonomy.FullContracts20261013.FloerCriticalContracts
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
open Set Filter Function Bundle Manifold MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts
open KnotHolonomy.FullContracts20261013.FloerCriticalContracts
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace

private abbrev Disk := {z : ℂ // ‖z‖ ≤ 1}
private abbrev Time := Set.Icc (0 : ℝ) 1

private instance : CompactSpace Disk := by
  have he : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall 0 1 := by
    ext z
    simp [Metric.mem_closedBall,dist_zero_right]
  exact isCompact_iff_compactSpace.mp
    (Eq.mpr (congrArg (fun s : Set ℂ => IsCompact s) he) (isCompact_closedBall (0 : ℂ) 1))

private theorem scalar_slice_tangent {K : Representative} {r : ℕ}
    (Q : IntrinsicTori K r) (i : Fin r) (t : ℝ) (z : Disk) :
    realCurveTangent (𝓡 3) (Q.curve i z.val) t =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Q.q i) (t, z.val)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (t, z.val)).symm (1, 0)) := by
  let j : ℝ → ℝ × ℂ := fun s => (s, z.val)
  have hJ : HasFDerivAt j ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℂ)) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const z.val t)
  have hQ := (Q.smooth_at i t z.val z.property).mdifferentiableAt (by simp)
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Q.q i ∘ j) t
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = _
  rw [mfderiv_comp t hQ hJ.hasMFDerivAt.mdifferentiableAt,
    hJ.hasMFDerivAt.mfderiv]
  rfl

private def torusTangent {K : Representative} {r : ℕ}
    (Q : IntrinsicTori K r) (i : Fin r) (p : Disk × Time) :
    TangentBundle (𝓡 3) (Complement K) :=
  ⟨Q.curve i p.1.val p.2.val, realCurveTangent (𝓡 3) (Q.curve i p.1.val) p.2.val⟩

/-- The entire disk including its boundary is in the supplied smooth
germs. The two-dimensional disk is not enlarged and no inverse-sheet
hypothesis at radius one is introduced. -/
theorem torusTangent_continuous {K : Representative} {r : ℕ}
    (Q : IntrinsicTori K r) (i : Fin r) :
    Continuous (torusTangent Q i) := by
  let J := 𝓘(ℝ, ℝ × ℂ)
  let cyl := (Set.univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1
  have hQ (p : ℝ × ℂ) (hp : p ∈ cyl) : ContMDiffAt J (𝓡 3) ∞ (Q.q i) p := by
    have hz : p.2 ∈ Metric.closedBall (0 : ℂ) 1 := hp.2
    exact Q.smooth_at i p.1 p.2 (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)
  have hQOn : ContMDiffOn J (𝓡 3) ∞ (Q.q i) cyl :=
    fun p hp => (hQ p hp).contMDiffWithinAt
  have hUnique : UniqueMDiffOn J cyl := by
    apply UniqueDiffOn.uniqueMDiffOn
    refine uniqueDiffOn_convex (convex_univ.prod (convex_closedBall (0 : ℂ) 1)) ?_
    refine ⟨(0, 0), ?_⟩
    rw [show cyl = (Set.univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1 from rfl,
      interior_prod_eq, interior_univ]
    exact ⟨Set.mem_univ _, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)⟩
  let lift (p : ℝ × ℂ) : TangentBundle J (ℝ × ℂ) :=
    ⟨p, (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (1, 0)⟩
  have hLift : Continuous lift := by
    have h : ContMDiff J J.tangent ∞ lift :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    exact h.continuous
  have hTangencyWithin : ContinuousOn (tangentMapWithin J (𝓡 3) (Q.q i) cyl ∘ lift) cyl :=
    (hQOn.continuousOn_tangentMapWithin (by simp) hUnique).comp hLift.continuousOn fun _ hp => hp
  have hTangency : ContinuousOn (tangentMap J (𝓡 3) (Q.q i) ∘ lift) cyl := by
    apply hTangencyWithin.congr
    intro p hp
    exact (tangentMapWithin_eq_tangentMap (p := lift p) (hUnique p hp)
      ((hQ p hp).mdifferentiableAt (by simp))).symm
  let joint : Disk × Time → ℝ × ℂ := fun p => (p.2.val, p.1.val)
  have hJoint : Continuous joint :=
    (continuous_subtype_val.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst)
  have hJointCyl (p : Disk × Time) : joint p ∈ cyl := by
    exact ⟨Set.mem_univ _, by simpa only [Metric.mem_closedBall, dist_zero_right] using p.1.property⟩
  convert hTangency.comp_continuous hJoint hJointCyl using 1
  funext p
  unfold torusTangent
  rw [scalar_slice_tangent Q i p.2.val p.1]
  rfl

private def rawTraceRead {K : Representative} (P : IntrinsicGenerator K)
    (i : Fin P.arity) (a : ConeSmoothOneForm K HilbertSU2) : C(Disk × Time, Matrix2) :=
  ⟨fun p => matrixOneForm a (torusTangent P.tori i p).proj (torusTangent P.tori i p).2,
    (matrixOneForm_smooth a).continuous.comp (torusTangent_continuous P.tori i)⟩

private def rawTraceLinear {K : Representative} (P : IntrinsicGenerator K)
    (i : Fin P.arity) : ConeSmoothOneForm K HilbertSU2 →ₗ[ℝ] C(Disk × Time, Matrix2) where
  toFun := rawTraceRead P i
  map_add' a b := by
    ext p
    simp [rawTraceRead,matrixOneForm,ContinuousLinearMap.comp_apply]
  map_smul' c a := by
    ext p
    simp [rawTraceRead,matrixOneForm,ContinuousLinearMap.comp_apply]



/- Independent closed disk fixture; the target is the original total tangent bundle. -/
example :
  ∀ {K : Representative} {r : ℕ} (Q : IntrinsicTori K r) (i : Fin r),
    Continuous (fun p : ({z : ℂ // ‖z‖ ≤ 1} × Set.Icc (0 : ℝ) 1) =>
      (⟨Q.curve i p.1.val p.2.val, realCurveTangent (𝓡 3) (Q.curve i p.1.val) p.2.val⟩ :
        TangentBundle (𝓡 3) (Complement K))) :=
  @torusTangent_continuous
#print axioms scalar_slice_tangent
#print axioms torusTangent_continuous
#print axioms rawTraceRead
#print axioms rawTraceLinear
end KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace
end


noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
open Set Filter Function Bundle Manifold MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts
open KnotHolonomy.FullContracts20261013.FloerCriticalContracts
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace

section Compatibility
variable {K : Representative} {n ell : ℕ} {hn : (n : ℝ) ≠ 0}
  {A : SmoothConnection K} {k : ℕ}

private def CoreCarrier (h : CoreLinearityGoal K n ell hn A k) :
    Submodule ℝ (ConeSmoothOneForm K HilbertSU2) where
  carrier := Set.range (Subtype.val : Core K n ell hn A k → ConeSmoothOneForm K HilbertSU2)
  zero_mem' := h.1
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact h.2.1 a b
  smul_mem' := by
    rintro r _ ⟨a,rfl⟩
    exact h.2.2 r a

private def CoreCarrier.toCore (h : CoreLinearityGoal K n ell hn A k)
    (a : CoreCarrier h) : Core K n ell hn A k :=
  ⟨a.val,by
    obtain ⟨b,hb⟩ := a.property
    rw [← hb]
    exact b.property⟩

private def CoreCarrier.ofCore (h : CoreLinearityGoal K n ell hn A k)
    (a : Core K n ell hn A k) : CoreCarrier h := ⟨a.val, ⟨a,rfl⟩⟩

private theorem CoreCarrier.toCore_ofCore (h : CoreLinearityGoal K n ell hn A k)
    (a : Core K n ell hn A k) : CoreCarrier.toCore h (CoreCarrier.ofCore h a) = a := by
  rfl

private theorem actual_model_zero_projection_eq (a : Configuration K n ell hn A k) :
    physicalZeroJet K n ell hn A k (completionToBanach K n ell hn A k a) =
      BoundaryOrbifoldSobolev.connectionRealization K n ell hn A.val A.property.1 k a := by
  refine UniformSpace.Completion.induction_on (p := fun x =>
    physicalZeroJet K n ell hn A k (completionToBanach K n ell hn A k x) =
      BoundaryOrbifoldSobolev.connectionRealization K n ell hn A.val A.property.1 k x) a ?_ ?_
  · exact isClosed_eq
      ((physicalZeroJet K n ell hn A k).continuous.comp
        (completionToBanach_isometry K n ell hn A k).continuous)
      (BoundaryOrbifoldSobolev.connectionRealization_continuous K n ell hn A.val A.property.1 k)
  · intro c
    rw [completionToBanach_core,BoundaryOrbifoldSobolev.connectionRealization_coe]
    rfl

private theorem actual_model_zero_projection_injective
    (hm : BanachModelComparisonGoal K n ell hn A k) :
    Function.Injective (physicalZeroJet K n ell hn A k) := by
  intro x y hxy
  obtain ⟨a,rfl⟩ := hm.2.2.1 x
  obtain ⟨b,rfl⟩ := hm.2.2.1 y
  rw [actual_model_zero_projection_eq,actual_model_zero_projection_eq] at hxy
  exact congrArg (completionToBanach K n ell hn A k) (hm.2.2.2 hxy)

private def fieldOfSmooth (a : ConeSmoothOneForm K HilbertSU2) : NativeField K :=
  smoothNativeField K (BoundaryOrbifoldSobolev.oneAsExtended K a)

private theorem core_zeroJet_membership (a : Core K n ell hn A k) :
    NativeMemL2 K n 1 (fieldOfSmooth a.val) :=
  regularCoverSmooth_memL2 K (by exact_mod_cast hn) ell 1
    (BoundaryOrbifoldSobolev.oneAsExtended K a.val) a.property.1

private theorem core_point_add_smul (a b : ConeSmoothOneForm K HilbertSU2)
    (t : ℝ) (p : Complement K) :
    fieldCoordinates K n 1 (fieldOfSmooth (a + t • b)) p =
      fieldCoordinates K n 1 (fieldOfSmooth a) p + t • fieldCoordinates K n 1 (fieldOfSmooth b) p := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [fieldCoordinates,fieldOfSmooth,smoothNativeField,
    BoundaryOrbifoldSobolev.oneAsExtended,fiberCoordinates]

private theorem same_core_actual_linear_read
    (hm : BanachModelComparisonGoal K n ell hn A k)
    (a b c : Core K n ell hn A k) (t : ℝ) (hc : c.val = a.val + t • b.val) :
    coreToBanach K n ell hn A k c =
      coreToBanach K n ell hn A k a + t • coreToBanach K n ell hn A k b := by
  apply actual_model_zero_projection_injective hm
  rw [map_add,map_smul]
  let ha := core_zeroJet_membership a
  let hb := core_zeroJet_membership b
  let hd := core_zeroJet_membership c
  let hau := toH K n 1 (fieldOfSmooth a.val) ha
  let hbu := toH K n 1 (fieldOfSmooth b.val) hb
  let hcu := toH K n 1 (fieldOfSmooth c.val) hd
  change hcu = hau + t • hbu
  apply Lp.ext
  filter_upwards [toH_ae K n 1 (fieldOfSmooth a.val) ha,
    toH_ae K n 1 (fieldOfSmooth b.val) hb,
    toH_ae K n 1 (fieldOfSmooth c.val) hd,
    Lp.coeFn_add hau (t • hbu), Lp.coeFn_smul t hbu] with p hA hB hC hAdd hSmul
  change hcu p = (hau + t • hbu) p

  rw [hC,hAdd]
  change fieldCoordinates K n 1 (fieldOfSmooth c.val) p = hau p + (t • hbu) p
  rw [hSmul]
  change fieldCoordinates K n 1 (fieldOfSmooth c.val) p =
    (toH K n 1 (fieldOfSmooth a.val) ha) p + t • (toH K n 1 (fieldOfSmooth b.val) hb) p
  rw [hA,hB,hc]
  exact core_point_add_smul a.val b.val t p

set_option synthInstance.maxHeartbeats 100000 in
private theorem core_read_zero (hm : BanachModelComparisonGoal K n ell hn A k)
    (a : Core K n ell hn A k) (ha : a.val = 0) :
    coreToBanach K n ell hn A k a = 0 := by
  have hv : a.val = a.val + (1 : ℝ) • a.val := by
    rw [ha]
    calc
      (0 : ConeSmoothOneForm K HilbertSU2) = 0 + 0 := (zero_add _).symm
      _ = 0 + (1 : ℝ) • 0 :=
        congrArg (fun u : ConeSmoothOneForm K HilbertSU2 => 0 + u)
          (one_smul ℝ (0 : ConeSmoothOneForm K HilbertSU2)).symm
  have h := same_core_actual_linear_read hm a a a 1 hv
  rw [one_smul] at h
  exact (add_left_cancel (show
    coreToBanach K n ell hn A k a + 0 =
      coreToBanach K n ell hn A k a + coreToBanach K n ell hn A k a from
    (add_zero _).trans h)).symm

set_option synthInstance.maxHeartbeats 100000 in
private def originalCoreEmbedding (hm : BanachModelComparisonGoal K n ell hn A k) :
    CoreCarrier hm.1 →ₗ[ℝ] BanachConfiguration K n ell hn A k where
  toFun v := coreToBanach K n ell hn A k (CoreCarrier.toCore hm.1 v)
  map_add' v w := by
    have h : (CoreCarrier.toCore hm.1 (v+w)).val = v.val + (1 : ℝ) • w.val := by
      change v.val + w.val = v.val + (1 : ℝ) • w.val
      rw [one_smul]
    simpa only [one_smul] using
      same_core_actual_linear_read hm (CoreCarrier.toCore hm.1 v) (CoreCarrier.toCore hm.1 w)
        (CoreCarrier.toCore hm.1 (v+w)) 1 h
  map_smul' t v := by
    have h := same_core_actual_linear_read hm (CoreCarrier.toCore hm.1 (0 : CoreCarrier hm.1))
      (CoreCarrier.toCore hm.1 v) (CoreCarrier.toCore hm.1 (t • v)) t (by change t • v.val = 0 + t • v.val; rw [zero_add])
    simpa only [core_read_zero hm (CoreCarrier.toCore hm.1 (0 : CoreCarrier hm.1)) rfl,zero_add,RingHom.id_apply] using h

private theorem originalCoreEmbedding_dense (hm : BanachModelComparisonGoal K n ell hn A k) :
    DenseRange (originalCoreEmbedding hm) := by
  intro z
  have he := Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image
    (Set.range (originalCoreEmbedding hm))
  rw [he]
  have hRange : (Subtype.val '' Set.range (originalCoreEmbedding hm)) =
      Set.range (BoundaryOrbifoldSobolev.oneFormJetLpMap K n ell hn A.val A.property.1 k) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨CoreCarrier.toCore hm.1 a,rfl⟩
    · rintro _ ⟨a,rfl⟩
      refine ⟨originalCoreEmbedding hm (CoreCarrier.ofCore hm.1 a), Set.mem_range_self _,?_⟩
      rfl
  rw [hRange,hm.2.1]
  exact z.property

end Compatibility

/-- The map evaluated in the holonomy equation is the literal affine native
connection, not a second family of arbitrary smooth coefficient paths. -/
def nativeLinearVariation {K : Representative} (a : ConeSmoothOneForm K HilbertSU2) :
    SmoothConnection K :=
  ⟨matrixOneForm a, matrixOneForm_mem_su2 a, matrixOneForm_smooth a⟩

set_option synthInstance.maxHeartbeats 100000 in
theorem its_original_high_core_realizes_the_same_affine_holonomy_input
    (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (R : SmoothConnection K) (k : ℕ)
    (hm : BanachModelComparisonGoal K n ell hn R k)
    (a : Core K n ell hn R k) (m : ℕ) (V : Fin m → Core K n ell hn R k)
    (c : Fin m → ℝ) :
    ∃ w : Core K n ell hn R k,
      w.val = a.val + ∑ j, c j • (V j).val ∧
      coreToBanach K n ell hn R k w =
        coreToBanach K n ell hn R k a + ∑ j, c j • coreToBanach K n ell hn R k (V j) ∧
      coreConnection R w.val =
        affineConnection (coreConnection R a.val) (fun j => nativeLinearVariation (V j).val) c := by
  let e := originalCoreEmbedding hm
  let v := CoreCarrier.ofCore hm.1
  let x := v a + ∑ j, c j • v (V j)
  let w := CoreCarrier.toCore hm.1 x
  let proj : CoreCarrier hm.1 →ₗ[ℝ] ConeSmoothOneForm K HilbertSU2 :=
    (CoreCarrier hm.1).subtype
  have hv (u : Core K n ell hn R k) : proj (v u) = u.val := rfl
  have hw : w.val = a.val + ∑ j, c j • (V j).val := by
    change proj x = _
    simp only [x,map_add,map_sum,map_smul,hv]
  use w, hw
  constructor
  · have he (u : Core K n ell hn R k) : e (v u) = coreToBanach K n ell hn R k u := rfl
    change e x = _
    simp only [x,map_add,map_sum,map_smul,he]
  · apply Subtype.ext
    funext p
    apply ContinuousLinearMap.ext
    intro u
    change R.val p u + toMatrix (w.val p u) =
      affineTangentForm (𝓡 3) (coreConnection R a.val).val
        (fun j => (nativeLinearVariation (V j).val).val) c p u
    rw [affineTangentForm_apply,hw]
    let ev : ConeSmoothOneForm K HilbertSU2 →ₗ[ℝ] HilbertSU2 :=
      { toFun := fun f => f p u
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change R.val p u + toMatrix (ev (a.val + ∑ j, c j • (V j).val)) =
      R.val p u + toMatrix (ev a.val) + ∑ j, c j • toMatrix (ev (V j).val)
    simp only [map_add,map_sum,map_smul,add_assoc]



private def originalReferenceTrace {K : Representative} (P : IntrinsicGenerator K)
    (A : SmoothConnection K) (i : Fin P.arity) : C(Disk × Time, Matrix2) :=
  ⟨fun x => actualOriginalDiskCurve K P A i x.1 x.2,
    by
      change Continuous (fun x : Disk × Time =>
        A.val (torusTangent P.tori i x).proj (torusTangent P.tori i x).2)
      exact A.property.2.continuous.comp (torusTangent_continuous P.tori i)⟩

private theorem reference_path_le_full_reference_trace {K : Representative}
    (P : IntrinsicGenerator K) (A : SmoothConnection K) (i : Fin P.arity) (z : Disk) :
    ‖actualOriginalDiskCurve K P A i z‖ ≤ ‖originalReferenceTrace P A i‖ :=
  (ContinuousMap.norm_le (actualOriginalDiskCurve K P A i z) (norm_nonneg _)).2 fun t =>
    (originalReferenceTrace P A i).norm_coe_le_norm (z,t)



/- Same original finite affine interpolation, with no private map alias in its type. -/
example :
  ∀ (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (R : SmoothConnection K) (k : ℕ),
    BanachModelComparisonGoal K n ell hn R k →
    ∀ (a : Core K n ell hn R k) (m : ℕ) (V : Fin m → Core K n ell hn R k)
      (c : Fin m → ℝ),
    ∃ w : Core K n ell hn R k,
      w.val = a.val + ∑ j, c j • (V j).val ∧
      coreToBanach K n ell hn R k w =
        coreToBanach K n ell hn R k a + ∑ j, c j • coreToBanach K n ell hn R k (V j) ∧
      coreConnection R w.val =
        affineConnection (coreConnection R a.val)
          (fun j => (⟨matrixOneForm (V j).val, matrixOneForm_mem_su2 (V j).val,
            matrixOneForm_smooth (V j).val⟩ : SmoothConnection K)) c :=
  its_original_high_core_realizes_the_same_affine_holonomy_input
#print axioms actual_model_zero_projection_eq
#print axioms actual_model_zero_projection_injective
#print axioms same_core_actual_linear_read
#print axioms originalCoreEmbedding_dense
#print axioms its_original_high_core_realizes_the_same_affine_holonomy_input
#print axioms reference_path_le_full_reference_trace
end KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace
end


noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
open Set Filter Function Bundle Manifold MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts
open KnotHolonomy.FullContracts20261013.FloerCriticalContracts
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace

/- This is the exact planned output of the original frame combination, as a
private separate argument solely to validate the completion consumer independently.
H1 and H2 have verified proofs; their coordinate-to-frame composition is not claimed here.
The original published target applies the proved donor, without a premise. -/
private def ExactOriginalFrameSup : Prop :=
  ∀ (K : Representative) (n ell : ℕ)
    (hn : (n : ℝ) ≠ 0) (A : SmoothConnection K) (k : ℕ) (hk : 3 ≤ k) (z₀ : Circle)
    (Q : Set (Complement K)) (hQ : IsCompact Q),
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : Core K n ell hn A k) (q : Complement K), q ∈ Q → ∀ i : Fin 3,
      ‖a.val q (patchedConeFrame K n 1 q i)‖ ≤ M * ‖coreToBanach K n ell hn A k a‖

private theorem actual_original_raw_trace_bound
    (nativeLocal : ExactOriginalFrameSup)
    (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : SmoothConnection K) (k : ℕ) (hk : 3 ≤ k) (z₀ : Circle)
    (P : IntrinsicGenerator K) (i : Fin P.arity) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : Core K n ell hn A k,
      ‖rawTraceRead P i a.val‖ ≤ M * ‖coreToBanach K n ell hn A k a‖ := by
  let tangent := torusTangent P.tori i
  have ht : Continuous tangent := torusTangent_continuous P.tori i
  let q : Disk × Time → Complement K := fun x => (tangent x).proj
  have hProj :
      Continuous (fun v : TangentBundle (𝓡 3) (Complement K) => v.proj) :=
    FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3) : Complement K → Type)
  have hq : Continuous q := hProj.comp ht
  obtain ⟨M,hM,hbound⟩ :=
    nativeLocal K n ell hn A k hk z₀ (Set.range q) (isCompact_range hq)
  let c (j : Fin 3) (x : Disk × Time) :=
    patchedConeCoframe K n 1 (q x) j (tangent x).2
  have hC (j : Fin 3) : Continuous (c j) :=
    (patchedConeCoframe_contMDiff K hn (1 : Circle) j).continuous.comp ht
  let C := fun x : Disk × Time => ∑ j, |c j x|
  have hCsum : Continuous C := continuous_finset_sum _ (fun j _ => (hC j).abs)
  obtain ⟨R0,hR0⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    (isCompact_range hCsum).isBounded
  let R := max 0 R0
  have hR : 0 ≤ R := le_max_left _ _
  have hCx (x : Disk × Time) : C x ≤ R := by
    have hc : ‖C x‖ ≤ R0 := by simpa [Metric.mem_closedBall,dist_zero_right] using hR0 ⟨x,rfl⟩
    exact (le_abs_self _).trans (hc.trans (le_max_right _ _))
  refine ⟨‖toMatrix‖ * R * M,
    mul_nonneg (mul_nonneg (norm_nonneg _) hR) hM,?_⟩
  intro a
  have hP (x : Disk × Time) (j : Fin 3) :
      ‖a.val (q x) (patchedConeFrame K n 1 (q x) j)‖ ≤ M * ‖coreToBanach K n ell hn A k a‖ :=
    hbound a (q x) ⟨x,rfl⟩ j
  apply (ContinuousMap.norm_le (rawTraceRead P i a.val)
    (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) hR) hM)
    (norm_nonneg _))).2
  intro x
  let v := tangent x
  have he := patchedConeFrame_expansion K hn (1 : Circle) (q x) v.2
  have ha : a.val (q x) v.2 =
      ∑ j, c j x • a.val (q x) (patchedConeFrame K n 1 (q x) j) := by
    simpa only [map_sum,map_smul,c] using congrArg (fun w => a.val (q x) w) he.symm
  change ‖toMatrix (a.val (q x) v.2)‖ ≤ _
  rw [ha]
  calc
    _ ≤ ‖toMatrix‖ * ‖∑ j, c j x • a.val (q x) (patchedConeFrame K n 1 (q x) j)‖ :=
      toMatrix.le_opNorm _
    _ ≤ ‖toMatrix‖ * ∑ j, |c j x| * ‖a.val (q x) (patchedConeFrame K n 1 (q x) j)‖ :=
      by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hs := norm_sum_le Finset.univ
          (fun j : Fin 3 => c j x • a.val (q x) (patchedConeFrame K n 1 (q x) j))
        simpa only [norm_smul,Real.norm_eq_abs] using hs
    _ ≤ ‖toMatrix‖ * (C x * (M * ‖coreToBanach K n ell hn A k a‖)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simp only [C,Finset.sum_mul]
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hP x j) (abs_nonneg _))
    _ ≤ _ := by
      rw [mul_assoc (‖toMatrix‖ * R),mul_assoc ‖toMatrix‖]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hCx x) (mul_nonneg hM (norm_nonneg _))) (norm_nonneg _)

def ExpectedB2838 : Prop :=
∀ (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (A : SmoothConnection K) (k : ℕ), 3 ≤ k →
    BanachModelComparisonGoal K n ell hn.ne' A k →
    ∀ (P : IntrinsicGenerator K) (z₀ : Circle),
      let Disk := {z : ℂ // ‖z‖ ≤ 1}
      let Time := Set.Icc (0 : ℝ) 1
      let J := Disk × Time
      let U := BanachConfiguration K n ell hn.ne' A k
      ∃ (L : Fin P.arity → U →L[ℝ] C(J, Matrix2)) (C : ℝ),
        0 ≤ C ∧ (∀ i, ‖L i‖ ≤ C) ∧
        (∀ (a : Core K n ell hn.ne' A k) (i : Fin P.arity) (z : Disk) (t : Time),
          L i (coreToBanach K n ell hn.ne' A k a) (z,t) =
            matrixOneForm a.val (P.tori.curve i z.val t.val)
              (realCurveTangent (𝓡 3) (P.tori.curve i z.val) t.val) ∧
          actualOriginalDiskCurve K P (coreConnection A a.val) i z t =
            actualOriginalDiskCurve K P A i z t +
              L i (coreToBanach K n ell hn.ne' A k a) (z,t)) ∧
        (∀ (R : ℝ), 0 ≤ R →
          ∃ M : ℝ, 0 ≤ M ∧
            ∀ (u : U), ‖u‖ ≤ R → ∀ (i : Fin P.arity) (z : Disk),
                ‖matrixMultiplicationPathCLM
                  (actualOriginalDiskCurve K P A i z +
                    ⟨fun t : Time => L i u (z,t),
                      (L i u).continuous.comp (continuous_const.prodMk continuous_id)⟩)‖ ≤ M)


set_option synthInstance.maxHeartbeats 100000 in
private theorem nativeTrace_of_exact_original_frame_sup
    (nativeLocal : ExactOriginalFrameSup) : ExpectedB2838 := by
  intro K n ell hn A k hk hm P z₀
  dsimp only
  classical
  let e := originalCoreEmbedding hm
  have he := originalCoreEmbedding_dense hm
  let f (i : Fin P.arity) := (rawTraceLinear P i).comp (CoreCarrier hm.1).subtype
  choose B hB hbd using fun i : Fin P.arity =>
    actual_original_raw_trace_bound nativeLocal K n ell hn.ne' A k hk z₀ P i
  have hf (i : Fin P.arity) (a : CoreCarrier hm.1) : ‖f i a‖ ≤ B i * ‖e a‖ :=
    hbd i (CoreCarrier.toCore hm.1 a)
  let L (i : Fin P.arity) := (f i).extendOfNorm e
  let C := ∑ i : Fin P.arity, B i
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => hB j
  have hLC (i : Fin P.arity) : ‖L i‖ ≤ C :=
    (LinearMap.opNorm_extendOfNorm_le (f := f i) (e := e) he (hB i) (hf i)).trans
      (Finset.single_le_sum (f := B) (fun j _ => hB j) (Finset.mem_univ i))
  have hLcore (a : Core K n ell hn.ne' A k) (i : Fin P.arity) :
      L i (coreToBanach K n ell hn.ne' A k a) = rawTraceRead P i a.val := by
    have ha := LinearMap.extendOfNorm_eq (f := f i) (e := e) he ⟨B i,hf i⟩ (CoreCarrier.ofCore hm.1 a)
    exact ha
  refine ⟨L,C,hC,hLC,?_,?_⟩
  · intro a i z t
    rw [hLcore]
    exact ⟨rfl,rfl⟩
  · intro ρ hρ
    let S := ∑ i : Fin P.arity, ‖originalReferenceTrace P A i‖
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
    let T : ℝ := ‖matrixLeftMultiplication‖ * (S + C * ρ)
    have hLeft : 0 ≤ ‖matrixLeftMultiplication‖ :=
      ContinuousLinearMap.opNorm_nonneg matrixLeftMultiplication
    refine ⟨T,mul_nonneg hLeft (add_nonneg hS (mul_nonneg hC hρ)),?_⟩
    intro u hu i z
    let E : MatrixTimePath :=
      ⟨fun t : Time => L i u (z,t),(L i u).continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hBnd : ‖E‖ ≤ C * ρ := by
      apply (ContinuousMap.norm_le E (mul_nonneg hC hρ)).2
      intro t
      change ‖L i u (z,t)‖ ≤ _
      exact ((L i u).norm_coe_le_norm _).trans
        (((L i).le_opNorm u).trans (mul_le_mul (hLC i) hu (norm_nonneg _) hC))
    have hA : ‖actualOriginalDiskCurve K P A i z‖ ≤ S :=
      (reference_path_le_full_reference_trace P A i z).trans
        (Finset.single_le_sum (f := fun j => ‖originalReferenceTrace P A j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i))
    calc
      _ = ‖matrixMultiplicationPath (actualOriginalDiskCurve K P A i z + E)‖ := by
        rw [matrixMultiplicationPathCLM_apply]
      _ ≤ ‖matrixLeftMultiplication‖ * ‖actualOriginalDiskCurve K P A i z + E‖ :=
        matrixMultiplicationPath_norm_le _
      _ ≤ ‖matrixLeftMultiplication‖ * (S + C*ρ) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hA hBnd)) hLeft
      _ = T := rfl


/- The only one private, discharged later, input is the exact proven native frame bound;
the consequent below is the original byte-for-byte full physical target. -/
example (nativeLocal : ExactOriginalFrameSup) :
  ∀ (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (A : SmoothConnection K) (k : ℕ), 3 ≤ k →
    BanachModelComparisonGoal K n ell hn.ne' A k →
    ∀ (P : IntrinsicGenerator K) (z₀ : Circle),
      let Disk := {z : ℂ // ‖z‖ ≤ 1}
      let Time := Set.Icc (0 : ℝ) 1
      let J := Disk × Time
      let U := BanachConfiguration K n ell hn.ne' A k
      ∃ (L : Fin P.arity → U →L[ℝ] C(J, Matrix2)) (C : ℝ),
        0 ≤ C ∧ (∀ i, ‖L i‖ ≤ C) ∧
        (∀ (a : Core K n ell hn.ne' A k) (i : Fin P.arity) (z : Disk) (t : Time),
          L i (coreToBanach K n ell hn.ne' A k a) (z,t) =
            matrixOneForm a.val (P.tori.curve i z.val t.val)
              (realCurveTangent (𝓡 3) (P.tori.curve i z.val) t.val) ∧
          actualOriginalDiskCurve K P (coreConnection A a.val) i z t =
            actualOriginalDiskCurve K P A i z t +
              L i (coreToBanach K n ell hn.ne' A k a) (z,t)) ∧
        (∀ (R : ℝ), 0 ≤ R →
          ∃ M : ℝ, 0 ≤ M ∧
            ∀ (u : U), ‖u‖ ≤ R → ∀ (i : Fin P.arity) (z : Disk),
                ‖matrixMultiplicationPathCLM
                  (actualOriginalDiskCurve K P A i z +
                    ⟨fun t : Time => L i u (z,t),
                      (L i u).continuous.comp (continuous_const.prodMk continuous_id)⟩)‖ ≤ M) :=
  nativeTrace_of_exact_original_frame_sup nativeLocal

#print axioms actual_original_raw_trace_bound
#print axioms nativeTrace_of_exact_original_frame_sup

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace

end


section
set_option Elab.async false

/-!
Product boxes in actual three real coordinates.  This support module only supplies
the integration step.  It does not take the native-to-coordinate jet estimate
as a premise in the boundary statement that follows it.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Interval ContDiff

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactHolonomyBoxFTC

abbrev RBox := ℝ × ℝ × ℝ

def orientedBox (a b : RBox) : Set RBox :=
  Ioc a.1 b.1 ×ˢ (Ioc a.2.1 b.2.1 ×ˢ Ioc a.2.2 b.2.2)

/-- The three actual coordinate vector directions, with (D_2D_1D_0)
in exactly this order. -/
def partial0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : RBox → E) (u : RBox) : E :=
  fderiv ℝ f u (1,0,0)

def partial1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : RBox → E) (u : RBox) : E :=
  fderiv ℝ f u (0,1,0)

def partial2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : RBox → E) (u : RBox) : E :=
  fderiv ℝ f u (0,0,1)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem path0 (y z : ℝ) (x : ℝ) :
    HasFDerivAt (fun t : ℝ => (t,y,z)) 
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ × ℝ)) x := by
  simpa using (hasFDerivAt_id x).prodMk (hasFDerivAt_const (y,z) x)

private theorem path1 (x z : ℝ) (y : ℝ) :
    HasFDerivAt (fun t : ℝ => (x,t,z))
      ((0 : ℝ →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) y := by
  exact (hasFDerivAt_const x y).prodMk
    ((hasFDerivAt_id y).prodMk (hasFDerivAt_const z y))

private theorem path2 (x y : ℝ) (z : ℝ) :
    HasFDerivAt (fun t : ℝ => (x,y,t))
      ((0 : ℝ →L[ℝ] ℝ).prod
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) z := by
  exact (hasFDerivAt_const x z).prodMk
    ((hasFDerivAt_const y z).prodMk (hasFDerivAt_id z))

theorem hasDerivAt_partial0 (f : RBox → E) (x y z : ℝ)
    (hf : DifferentiableAt ℝ f (x,y,z)) :
    HasDerivAt (fun t : ℝ => f (t,y,z)) (partial0 f (x,y,z)) x := by
  have h := (hf.hasFDerivAt.comp x (path0 y z x)).hasDerivAt
  simpa only [Function.comp_def, partial0, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply,
    show (0 : ℝ × ℝ) = ((0 : ℝ),(0 : ℝ)) by rfl] using h

theorem hasDerivAt_partial1 (f : RBox → E) (x y z : ℝ)
    (hf : DifferentiableAt ℝ f (x,y,z)) :
    HasDerivAt (fun t : ℝ => f (x,t,z)) (partial1 f (x,y,z)) y := by
  have h := (hf.hasFDerivAt.comp y (path1 x z y)).hasDerivAt
  simpa only [Function.comp_def, partial1, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] using h

theorem hasDerivAt_partial2 (f : RBox → E) (x y z : ℝ)
    (hf : DifferentiableAt ℝ f (x,y,z)) :
    HasDerivAt (fun t : ℝ => f (x,y,t)) (partial2 f (x,y,z)) z := by
  have h := (hf.hasFDerivAt.comp z (path2 x y z)).hasDerivAt
  simpa only [Function.comp_def, partial2, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] using h

private theorem scalar_FTC_box (f g : ℝ → E) {a b : ℝ} (hab : a ≤ b)
    (hg : Continuous g) (h : ∀ s, HasDerivAt f (g s) s) :
    (∫ s in Ioc a b, g s) = f b - f a := by
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (hg.intervalIntegrable _ _)

theorem boxFTC_actual_coordinate_rows
    (f d0 d10 d210 : RBox → E) (a b : RBox)
    (h01 : a.1 ≤ b.1) (h11 : a.2.1 ≤ b.2.1) (h21 : a.2.2 ≤ b.2.2)
    (hc0 : Continuous d0) (hc10 : Continuous d10) (hc210 : Continuous d210)
    (h0 : ∀ x y z, HasDerivAt (fun t => f (t,y,z)) (d0 (x,y,z)) x)
    (h1 : ∀ x y z, HasDerivAt (fun t => d0 (x,t,z)) (d10 (x,y,z)) y)
    (h2 : ∀ x y z, HasDerivAt (fun t => d10 (x,y,t)) (d210 (x,y,z)) z)
    (hz0 : ∀ y z, f (a.1,y,z) = 0)
    (hz1 : ∀ x z, d0 (x,a.2.1,z) = 0)
    (hz2 : ∀ x y, d10 (x,y,a.2.2) = 0) :
    f b = ∫ v in orientedBox a b, d210 v ∂ (volume.prod (volume.prod volume)) := by
  have rectangleIntegrable : IntegrableOn d210 (orientedBox a b)
       ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
    have hrect : IsCompact (Icc a.1 b.1 ×ˢ
      (Icc a.2.1 b.2.1 ×ˢ Icc a.2.2 b.2.2)) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    exact (hc210.continuousOn.integrableOn_compact hrect).mono_set
      (Set.prod_mono Ioc_subset_Icc_self
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  have first (y z : ℝ) : ∫ x in Ioc a.1 b.1, d0 (x,y,z) = f (b.1,y,z) := by
    rw [scalar_FTC_box (fun t => f (t,y,z)) (fun t => d0 (t,y,z)) h01]
    · rw [hz0, sub_zero]
    · exact hc0.comp (continuous_id.prodMk continuous_const)
    · intro x
      exact h0 x y z
  have second (x z : ℝ) : ∫ y in Ioc a.2.1 b.2.1, d10 (x,y,z) = d0 (x,b.2.1,z) := by
    rw [scalar_FTC_box (fun t => d0 (x,t,z)) (fun t => d10 (x,t,z)) h11]
    · rw [hz1, sub_zero]
    · exact hc10.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    · intro y
      exact h1 x y z
  have third (x y : ℝ) : ∫ z in Ioc a.2.2 b.2.2, d210 (x,y,z) = d10 (x,y,b.2.2) := by
    rw [scalar_FTC_box (fun t => d10 (x,y,t)) (fun t => d210 (x,y,t)) h21]
    · rw [hz2, sub_zero]
    · exact hc210.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    · intro z
      exact h2 x y z
  unfold orientedBox at rectangleIntegrable ⊢
  rw [setIntegral_prod d210 rectangleIntegrable]
  have inside (x : ℝ) :
      (∫ yz in Ioc a.2.1 b.2.1 ×ˢ Ioc a.2.2 b.2.2, d210 (x,yz)
          ∂ (volume.prod volume)) = d0 (x,b.2.1,b.2.2) := by
    have hint : IntegrableOn (fun yz : ℝ × ℝ => d210 (x,yz))
          (Ioc a.2.1 b.2.1 ×ˢ Ioc a.2.2 b.2.2)
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      have hrect : IsCompact (Icc a.2.1 b.2.1 ×ˢ Icc a.2.2 b.2.2) :=
        isCompact_Icc.prod isCompact_Icc
      have hcont : Continuous (fun yz : ℝ × ℝ => d210 (x,yz)) :=
        hc210.comp (continuous_const.prodMk continuous_id)
      exact (hcont.continuousOn.integrableOn_compact hrect).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [setIntegral_prod (fun yz : ℝ × ℝ => d210 (x,yz)) hint]
    simpa only [third] using second x b.2.2
  simp_rw [inside]
  simpa using (first b.2.1 b.2.2).symm


/-- The genuinely finite integration region supplies the square-root-volume
constant. It is not a norm bound on each point of the box. -/
theorem norm_setIntegral_le_sqrt_mass_mul_l2 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Set X) (hS : μ S < ⊤) (g : X → E)
    (hg : MemLp g 2 μ) :
    ‖∫ x in S, g x ∂μ‖ ≤
      Real.sqrt (μ.real S) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  letI : IsFiniteMeasure (μ.restrict S) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hgrestrict : MemLp g 2 (μ.restrict S) := hg.mono_measure Measure.restrict_le_self
  have habs : MemLp (fun x => ‖g x‖) (ENNReal.ofReal 2) (μ.restrict S) := by
    norm_num
    exact hgrestrict.norm
  have hone : MemLp (fun _ : X => (1 : ℝ)) (ENNReal.ofReal 2) (μ.restrict S) :=
    memLp_const 1
  have hHolder := integral_mul_norm_le_Lp_mul_Lq
    (μ := μ.restrict S) Real.HolderConjugate.two_two habs hone
  have hH : (∫ x in S, ‖g x‖ ∂μ) ≤
      Real.sqrt (∫ x in S, ‖g x‖ ^ 2 ∂μ) * Real.sqrt (μ.real S) := by
    simpa only [norm_norm, norm_one, mul_one, Real.rpow_two, one_pow,
      ← Real.sqrt_eq_rpow, integral_const, Measure.real_def,
      Measure.restrict_apply_univ, smul_eq_mul] using hHolder
  have hIntegralSq : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have hSq : (∫ x in S, ‖g x‖ ^ 2 ∂μ) ≤ ∫ x, ‖g x‖ ^ 2 ∂μ :=
    integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall (fun x => sq_nonneg ‖g x‖)) hIntegralSq
  calc
    ‖∫ x in S, g x ∂μ‖ ≤ ∫ x in S, ‖g x‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ Real.sqrt (∫ x in S, ‖g x‖ ^ 2 ∂μ) * Real.sqrt (μ.real S) := hH
    _ ≤ Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) * Real.sqrt (μ.real S) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hSq) (Real.sqrt_nonneg _)
    _ = _ := mul_comm _ _


/-- Literal coordinate identification with the original three-coordinate
Lebesgue measure, not a normalization chosen after the calculation. -/
def piThreeBox : (Fin 3 → ℝ) ≃ᵐ RBox :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)))

theorem piThreeBox_measurePreserving :
    MeasurePreserving piThreeBox (volume : Measure (Fin 3 → ℝ))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  exact (((MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0))

theorem piThreeBox_values (x : Fin 3 → ℝ) :
    piThreeBox x = (x 0,x 1,x 2) := by
  rfl

theorem orientedBox_mass {a b : RBox} (h0 : a.1 ≤ b.1)
    (h1 : a.2.1 ≤ b.2.1) (h2 : a.2.2 ≤ b.2.2) :
    ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).real
      (orientedBox a b) = (b.1 - a.1)*((b.2.1-a.2.1)*(b.2.2-a.2.2)) := by
  simp [orientedBox, Measure.real_def, Measure.prod_prod, Real.volume_Ioc,
    ENNReal.toReal_mul, sub_nonneg.mpr h0, sub_nonneg.mpr h1, sub_nonneg.mpr h2]

lemma orientedBox_mass_lt_top (a b : RBox) :
    ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))
      (orientedBox a b) < ⊤ := by
  rw [orientedBox, Measure.prod_prod, Measure.prod_prod]
  simp only [Real.volume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

theorem smooth_partial0 (f : RBox → E) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partial0 f) :=
  (hf.fderiv_right (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)).clm_apply contDiff_const

theorem smooth_partial1 (f : RBox → E) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partial1 f) :=
  (hf.fderiv_right (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)).clm_apply contDiff_const

theorem smooth_partial2 (f : RBox → E) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partial2 f) :=
  (hf.fderiv_right (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)).clm_apply contDiff_const

theorem boxFTC_smooth_mixed_read
    (f : RBox → E) (hf : ContDiff ℝ ∞ f) (a b : RBox)
    (h0 : a.1 ≤ b.1) (h1 : a.2.1 ≤ b.2.1) (h2 : a.2.2 ≤ b.2.2)
    (ha0 : ∀ y z, f (a.1,y,z) = 0)
    (ha1 : ∀ x z, f (x,a.2.1,z) = 0)
    (ha2 : ∀ x y, f (x,y,a.2.2) = 0) :
    f b = ∫ v in orientedBox a b, partial2 (partial1 (partial0 f)) v
      ∂ (volume.prod (volume.prod volume)) := by
  have hD0 := smooth_partial0 f hf
  have hD10 := smooth_partial1 (partial0 f) hD0
  have hD210 := smooth_partial2 (partial1 (partial0 f)) hD10
  have hface0 (x z : ℝ) : partial0 f (x,a.2.1,z) = 0 := by
    have hd := hasDerivAt_partial0 f x a.2.1 z (hf.differentiable (by simp) _)
    have hEq : (fun t => f (t,a.2.1,z)) = fun _ => 0 := funext (fun t => ha1 t z)
    rw [hEq] at hd
    exact hd.unique (hasDerivAt_const x (0 : E))
  have hface1 (x y : ℝ) : partial1 (partial0 f) (x,y,a.2.2) = 0 := by
    have he0 (v : ℝ) : partial0 f (x,v,a.2.2) = 0 := by
      have hd := hasDerivAt_partial0 f x v a.2.2 (hf.differentiable (by simp) _)
      have hEq : (fun t => f (t,v,a.2.2)) = fun _ => 0 := funext (fun t => ha2 t v)
      rw [hEq] at hd
      exact hd.unique (hasDerivAt_const x (0 : E))
    have hd := hasDerivAt_partial1 (partial0 f) x y a.2.2 (hD0.differentiable (by simp) _)
    rw [show (fun t => partial0 f (x,t,a.2.2)) = fun _ => 0 from funext he0] at hd
    exact hd.unique (hasDerivAt_const y (0 : E))
  exact boxFTC_actual_coordinate_rows f (partial0 f) (partial1 (partial0 f))
    (partial2 (partial1 (partial0 f))) a b h0 h1 h2
    hD0.continuous hD10.continuous hD210.continuous
    (fun x y z => hasDerivAt_partial0 f x y z (hf.differentiable (by simp) _))
    (fun x y z => hasDerivAt_partial1 (partial0 f) x y z (hD0.differentiable (by simp) _))
    (fun x y z => hasDerivAt_partial2 (partial1 (partial0 f)) x y z (hD10.differentiable (by simp) _))
    ha0 hface0 hface1

theorem boxFTC_smooth_mixed_point_bound
    (f : RBox → E) (hf : ContDiff ℝ ∞ f) (a b : RBox)
    (h0 : a.1 ≤ b.1) (h1 : a.2.1 ≤ b.2.1) (h2 : a.2.2 ≤ b.2.2)
    (ha0 : ∀ y z, f (a.1,y,z) = 0)
    (ha1 : ∀ x z, f (x,a.2.1,z) = 0)
    (ha2 : ∀ x y, f (x,y,a.2.2) = 0)
    (hm : MemLp (partial2 (partial1 (partial0 f))) 2
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))) :
    ‖f b‖ ≤ Real.sqrt ((b.1 - a.1)*((b.2.1-a.2.1)*(b.2.2-a.2.2))) *
      Real.sqrt (∫ v, ‖partial2 (partial1 (partial0 f)) v‖ ^ 2
        ∂ (volume.prod (volume.prod volume))) := by
  have he := boxFTC_smooth_mixed_read f hf a b h0 h1 h2 ha0 ha1 ha2
  rw [he, ← orientedBox_mass h0 h1 h2]
  exact norm_setIntegral_le_sqrt_mass_mul_l2 _ _ (orientedBox_mass_lt_top a b) _ hm

end


/- Independent literal has no reusable proposed row aliases. -/
example :
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ × ℝ × ℝ → E) (hf : ContDiff ℝ ∞ f) (a b : ℝ × ℝ × ℝ)
    (h0 : a.1 ≤ b.1) (h1 : a.2.1 ≤ b.2.1) (h2 : a.2.2 ≤ b.2.2)
    (ha0 : ∀ y z, f (a.1,y,z) = 0)
    (ha1 : ∀ x z, f (x,a.2.1,z) = 0)
    (ha2 : ∀ x y, f (x,y,a.2.2) = 0)
    (hm : MemLp
      (fun v => fderiv ℝ
        (fun w => fderiv ℝ (fun u => fderiv ℝ f u (1,0,0)) w (0,1,0)) v (0,0,1))
      2 ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))),
    ‖f b‖ ≤ Real.sqrt ((b.1 - a.1)*((b.2.1-a.2.1)*(b.2.2-a.2.2))) *
      Real.sqrt (∫ v, ‖fderiv ℝ
        (fun w => fderiv ℝ (fun u => fderiv ℝ f u (1,0,0)) w (0,1,0)) v (0,0,1)‖ ^ 2
        ∂ ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))) :=
  @boxFTC_smooth_mixed_point_bound

#print axioms boxFTC_smooth_mixed_point_bound
#print axioms boxFTC_smooth_mixed_read
#print axioms piThreeBox_measurePreserving

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactHolonomyBoxFTC

end

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
open Set Function Filter Bundle Manifold MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.HigherCovariantJets
open KnotHolonomy.ProofExecution20261113.SourceHigherJetReadout
open KnotHolonomy.ProofExecution20261113.SourceNativeJetReadout
open KnotHolonomy.ProofExecution20261113.LiteralJetReadout
open KnotHolonomy.ProofExecution20261113.NativeTensorComponents
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates

variable (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
  (A : FloerPerturbations.SmoothConnection K)

abbrev JetIndex (m : ℕ) := Fin (tensorRank 1 m) → Fin 3

def nativeComponent (a : ConeSmoothOneForm K HilbertSU2) (m : ℕ) (β : JetIndex m) :
    ConeSmoothSection K HilbertSU2 :=
  component K n hn (oneJetTensor K n hn A.val A.property.1 A.property.2
    (BoundaryOrbifoldSobolev.oneAsExtended K a) m)
    (oneJetTensor_smooth K n hn A.val A.property.1 A.property.2
      (BoundaryOrbifoldSobolev.oneAsExtended K a) m) β

/-- The actual derivative of the original native (m)-tensor component. There
is no assumption that the orthonormal patched frame is a coordinate frame. -/
theorem frame_derivative_actual_native_component
    (a : ConeSmoothOneForm K HilbertSU2) (m : ℕ) (β : JetIndex m)
    (i : Fin 3) (q : Complement K) :
    mvfderiv (𝓡 3) (nativeComponent K n hn A a m β) q
      (patchedConeFrame K n 1 q i) =
      nativeComponent K n hn A a (m+1) (Fin.cons i β) q +
      (∑ j : Fin (tensorRank 1 m), ∑ l : Fin 3,
        correctionCoefficient K n hn i (β j) l q •
          nativeComponent K n hn A a m (Function.update β j l) q) -
      adjoint (tangentFormToSU2 (𝓡 3) A.val A.property.1 q
        (patchedConeFrame K n 1 q i)) (nativeComponent K n hn A a m β q) := by
  have h := oneJet_component_succ K A.val A.property.1 A.property.2 n hn
    (BoundaryOrbifoldSobolev.oneAsExtended K a) m i β q
  rw [nativeSmoothD0_apply] at h
  change _ = hilbertNativeAdjointConnection (𝓡 3) A.val A.property.1 _ q
    (patchedConeFrame K n 1 q i) - _ at h
  rw [hilbertNativeAdjointConnection_apply] at h
  have htuple : (fun j : Fin (tensorRank 1 (m+1)) =>
      patchedConeFrame K n 1 q ((Fin.cons (α := fun _ => Fin 3) i β) j)) =
      Fin.cons (α := fun _ => TangentSpace (𝓡 3) q) (patchedConeFrame K n 1 q i)
        (fun j => patchedConeFrame K n 1 q (β j)) := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j <;> rfl
  rw [← htuple] at h
  change nativeComponent K n hn A a (m+1) (Fin.cons i β) q = _ at h
  simp only [nativeComponent] at h ⊢
  rw [h]
  abel

/-- The coframe change to the fixed physical coordinate observer is actual
tangent reconstruction, with the covariant frame remaining the original one. -/
def coordinateFrameRead (z₀ : Circle) (q : Complement K)
    (d : SphereIntegration.R3) (i : Fin 3) : ℝ :=
  patchedConeCoframe K n 1 q i (complementCoordinateFrame K z₀ q d)

include hn in
theorem coordinateFrameRead_smooth (z₀ : Circle)
    (d : SphereIntegration.R3) (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun q => coordinateFrameRead K n z₀ q d i) :=
  (patchedConeCoframe_contMDiff K hn (1 : Circle) i).comp
    (complementCoordinateFrame_contMDiff K z₀ d)

theorem coordinate_derivative_actual_native_component (z₀ : Circle)
    (d : SphereIntegration.R3) (a : ConeSmoothOneForm K HilbertSU2)
    (m : ℕ) (β : JetIndex m) (q : Complement K) :
    mvfderiv (𝓡 3) (nativeComponent K n hn A a m β) q
      (complementCoordinateFrame K z₀ q d) =
    ∑ i : Fin 3, coordinateFrameRead K n z₀ q d i •
      (nativeComponent K n hn A a (m+1) (Fin.cons i β) q +
      (∑ j : Fin (tensorRank 1 m), ∑ l : Fin 3,
        correctionCoefficient K n hn i (β j) l q •
          nativeComponent K n hn A a m (Function.update β j l) q) -
      adjoint (tangentFormToSU2 (𝓡 3) A.val A.property.1 q
        (patchedConeFrame K n 1 q i)) (nativeComponent K n hn A a m β q)) := by
  let L := mvfderiv (𝓡 3) (nativeComponent K n hn A a m β) q
  change L (complementCoordinateFrame K z₀ q d) = _
  have hv := congrArg (fun v => L v)
    (patchedConeFrame_expansion K hn (1 : Circle) q
      (complementCoordinateFrame K z₀ q d)).symm
  rw [hv, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, frame_derivative_actual_native_component]
  rfl

include hn in
/-- Positive density on the same genuine coordinate domain; its arbitrary
global extension by zero is never bounded below outside that domain. -/
theorem actual_coordinate_density_compact_bounds (z₀ : Circle)
    (C : Set (complementCoordinateOpen K z₀)) (hC : IsCompact C) :
    ∃ (c M : ℝ), 0 < c ∧ c ≤ M ∧ ∀ y ∈ C,
      ENNReal.ofReal c ≤ patchedConeCoordinateVolumeDensity K n z₀ y.1 ∧
      patchedConeCoordinateVolumeDensity K n z₀ y.1 ≤ ENNReal.ofReal M := by
  let E := complementCoordinateDiffeomorph K z₀
  let rho : complementCoordinateOpen K z₀ → ℝ :=
    fun y => chartDensity y.1 * patchedConeVolumeRatio K n z₀ (E.symm y)
  have hcont : Continuous rho :=
    (chartDensity_continuous.comp continuous_subtype_val).mul
      ((patchedConeVolumeRatio_continuous K n z₀).comp E.symm.continuous)
  have hpos (y : complementCoordinateOpen K z₀) : 0 < rho y :=
    mul_pos (chartDensity_pos _) (patchedConeVolumeRatio_pos K hn z₀ _)
  by_cases hne : C.Nonempty
  · obtain ⟨lo,hlo,hlo'⟩ := hC.exists_isMinOn hne hcont.continuousOn
    obtain ⟨hi,hhi,hhi'⟩ := hC.exists_isMaxOn hne hcont.continuousOn
    refine ⟨rho lo,rho hi,hpos lo,hlo' hhi,?_⟩
    intro y hy
    have hd : patchedConeCoordinateVolumeDensity K n z₀ y.1 = ENNReal.ofReal (rho y) := by
      rw [patchedConeCoordinateVolumeDensity_eq]
      rw [complementCoordinateExtension_subtype]
      exact (ENNReal.ofReal_mul (chartDensity_pos _).le).symm
    rw [hd]
    exact ⟨ENNReal.ofReal_le_ofReal (hlo' hy), ENNReal.ofReal_le_ofReal (hhi' hy)⟩
  · simp only [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1,1,zero_lt_one,le_rfl,?_⟩
    simpa [hne]


/-- Original adjoint coefficient on a fixed, genuinely smooth native vector
of the covariant reference frame. Smoothness is not asserted for a free
matrix-valued multiplier chosen independently of that reference. -/
theorem frame_adjoint_constant_smooth (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : FloerPerturbations.SmoothConnection K) (i : Fin 3)
    (w : HilbertSU2) :
    ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞
      (fun q => adjoint (tangentFormToSU2 (𝓡 3) A.val A.property.1 q
        (patchedConeFrame K n 1 q i)) w) := by
  have hD := (hilbertNativeAdjointConnection_evaluation_contMDiff
    (𝓡 3) A.val A.property.1 A.property.2 (fun _ => w) contMDiff_const).comp
      (patchedConeFrame_contMDiff K hn (1 : Circle) i)
  convert hD using 1
  funext q
  simp only [Function.comp_apply, hilbertNativeAdjointConnection_apply, mvfderiv_const,
    zero_apply, zero_add]

/-- An individual ordered component is controlled by the full original
weighted jet readout; no full jet coefficient is measured in an invented
Euclidean or cone volume. -/
theorem actual_component_le_full_jet
    (a : ConeSmoothOneForm K HilbertSU2) (m : ℕ) (β : JetIndex m)
    (q : Complement K) :
    ‖nativeComponent K n hn A a m β q‖ ≤
      ‖BoundaryOrbifoldSobolev.oneJet K n hn A.val A.property.1 a m q‖ := by
  classical
  let W := BoundaryOrbifoldSobolev.oneAsExtended K a
  let T := oneJetTensor K n hn A.val A.property.1 A.property.2 W m
  let k := Module.finrank ℝ HilbertSU2
  let R := nativeReadout K (n : ℝ) hn T q
  have hs :
      ‖R‖ ^ 2 = ∑ γ : JetIndex m, ‖nativeComponent K n hn A a m γ q‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro γ _
    simpa only [R, T, nativeReadout_full_value, PiLp.toLp_apply,
      nativeComponent, component_full_value] using
        (OrthonormalBasis.sum_sq_norm_inner_left
          KnotHolonomy.ProofExecution20261113.SourceTensorBorelReadout.coefficientONB
          (nativeComponent K n hn A a m γ q))
  have ho : ‖R‖ = ‖BoundaryOrbifoldSobolev.oneJet K n hn A.val A.property.1 a m q‖ := by
    rw [nativeReadout_point_norm K n hn (tensorRank 1 m) T q]
    have hz := weightedJet_eq_smul_originalTensorReadout HilbertSU2
      (BoundaryConeMetric.metric K (n : ℝ) hn) (BoundaryOrbifoldSobolev.normConnection K A.val A.property.1)
      BoundaryOrbifoldSobolev.coefficientBasis (fun _ => 1) (BoundaryOrbifoldSobolev.oneTensor K a) m q
      (T q) (oneJetTensor_full_value K n hn A.val A.property.1 A.property.2 W m q).symm
    rw [show BoundaryOrbifoldSobolev.oneJet K n hn A.val A.property.1 a m q = _ from hz]
    simp only [one_pow,one_smul]
  have hb : ‖nativeComponent K n hn A a m β q‖ ^ 2 ≤ ‖R‖ ^ 2 := by
    rw [hs]
    exact Finset.single_le_sum
      (f := fun γ : JetIndex m => ‖nativeComponent K n hn A a m γ q‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ β)
  rw [ho] at hb
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hb


end KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates
#print axioms KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates.frame_derivative_actual_native_component
#print axioms KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates.coordinate_derivative_actual_native_component
#print axioms KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates.actual_coordinate_density_compact_bounds
#print axioms KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates.frame_adjoint_constant_smooth
#print axioms KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates.actual_component_le_full_jet

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates

example :
  ∀ (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : FloerPerturbations.SmoothConnection K) (z₀ : Circle)
    (d : SphereIntegration.R3) (a : ConeSmoothOneForm K HilbertSU2)
    (m : ℕ) (β : JetIndex m) (q : Complement K),
    mvfderiv (𝓡 3) (nativeComponent K n hn A a m β) q (complementCoordinateFrame K z₀ q d) =
    ∑ i : Fin 3, coordinateFrameRead K n z₀ q d i •
      (nativeComponent K n hn A a (m+1) (Fin.cons i β) q +
      (∑ j : Fin (tensorRank 1 m), ∑ l : Fin 3,
        correctionCoefficient K n hn i (β j) l q •
          nativeComponent K n hn A a m (Function.update β j l) q) -
      adjoint (tangentFormToSU2 (𝓡 3) A.val A.property.1 q
        (patchedConeFrame K n 1 q i)) (nativeComponent K n hn A a m β q)) :=
  coordinate_derivative_actual_native_component

example :
  ∀ (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (z₀ : Circle)
    (C : Set (complementCoordinateOpen K z₀)), IsCompact C →
    ∃ (c M : ℝ), 0 < c ∧ c ≤ M ∧ ∀ y ∈ C,
      ENNReal.ofReal c ≤ patchedConeCoordinateVolumeDensity K n z₀ y.1 ∧
      patchedConeCoordinateVolumeDensity K n z₀ y.1 ≤ ENNReal.ofReal M :=
  actual_coordinate_density_compact_bounds

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates




noncomputable section
open Set Filter Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ManifoldConnections
open scoped Manifold ContDiff Topology

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryFixedObserverCutoff

abbrev X := SphereIntegration.R3

/-- One compact neighborhood of the fixed genuine image, with no closure
of the knot axis added and no smoothness demanded of the torus outside its disk. -/
theorem actual_compact_chart_cutoff (U : TopologicalSpace.Opens X)
    (Q : Set X) (hQ : IsCompact Q) (hQU : Q ⊆ U) :
    ∃ (S : Set X) (χ : X → ℝ), IsCompact S ∧ S ⊆ U ∧
      ContDiff ℝ ∞ χ ∧ (∀ x ∈ Q, χ x = 1) ∧
      (∀ x ∉ S, χ x = 0) ∧ ∀ x, χ x ∈ Icc 0 1 := by
  obtain ⟨δ,hδ,hS⟩ := hQ.exists_cthickening_subset_open U.isOpen hQU
  let S := Metric.cthickening δ Q
  have hSQ : Q ⊆ interior S :=
    (Metric.self_subset_thickening hδ Q).trans
      (Metric.thickening_subset_interior_cthickening δ Q)
  obtain ⟨χ,h1,h0,h01⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior
      (𝓘(ℝ,X)) (n := (⊤ : ℕ∞)) hQ.isClosed hSQ
  exact ⟨S,χ,hQ.cthickening,hS,χ.contMDiff.contDiff,
    fun x hx => h1.self_of_nhdsSet _ hx,h0,h01⟩

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def readInObserver (K : Representative) (z₀ : Circle) (s : Complement K → Y)
    (x : X) : Y := by
  classical
  exact if h : x ∈ complementCoordinateOpen K z₀ then
    s ((complementCoordinateDiffeomorph K z₀).symm ⟨x,h⟩) else 0

@[simp] theorem readInObserver_onSubtype (K : Representative) (z₀ : Circle)
    (s : Complement K → Y) (x : complementCoordinateOpen K z₀) :
    readInObserver K z₀ s (x : X) = s ((complementCoordinateDiffeomorph K z₀).symm x) := by
  simp only [readInObserver,dif_pos x.property]

@[simp] theorem readInObserver_chart (K : Representative) (z₀ : Circle)
    (s : Complement K → Y) (q : Complement K) :
    readInObserver K z₀ s (complementCoordinates K z₀ q) = s q := by
  simpa only [complementCoordinateDiffeomorph_apply,
    Diffeomorph.symm_apply_apply] using
      readInObserver_onSubtype K z₀ s (complementCoordinateDiffeomorph K z₀ q)

theorem readInObserver_smoothOn (K : Representative) (z₀ : Circle)
    (s : Complement K → Y) (hs : ContMDiff (𝓡 3) 𝓘(ℝ,Y) ∞ s) :
    ContDiffOn ℝ ∞ (readInObserver K z₀ s) (complementCoordinateOpen K z₀) := by
  intro x hx
  let x' : complementCoordinateOpen K z₀ := ⟨x,hx⟩
  have he : (fun y : complementCoordinateOpen K z₀ => readInObserver K z₀ s y.1) =
      s ∘ (complementCoordinateDiffeomorph K z₀).symm :=
    funext (readInObserver_onSubtype K z₀ s)
  have hSub : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞
      (fun y : complementCoordinateOpen K z₀ => readInObserver K z₀ s y.1) x' := by
    rw [he]
    exact (hs.comp (complementCoordinateDiffeomorph K z₀).symm.contMDiff).contMDiffAt
  exact ((contMDiffAt_subtype_iff (U := complementCoordinateOpen K z₀)).mp
    hSub).contDiffAt.contDiffWithinAt

theorem fderiv_readInObserver_actual (K : Representative) (z₀ : Circle)
    (s : Complement K → Y) (hs : ContMDiff (𝓡 3) 𝓘(ℝ,Y) ∞ s)
    (q : Complement K) (d : X) :
    fderiv ℝ (readInObserver K z₀ s) (complementCoordinates K z₀ q) d =
      mvfderiv (𝓡 3) s q (complementCoordinateFrame K z₀ q d) := by
  have hread := readInObserver_smoothOn K z₀ s hs
  have hO : (complementCoordinateOpen K z₀ : Set X) ∈
      𝓝 (complementCoordinates K z₀ q) :=
    (complementCoordinateOpen K z₀).isOpen.mem_nhds (complementCoordinates_mem K z₀ q)
  have hDiff := ((hread.contDiffAt hO).differentiableAt (by simp)).mdifferentiableAt
  have hCoord := (complementCoordinates_contMDiff K z₀).mdifferentiable (by simp) q
  have he : readInObserver K z₀ s ∘ complementCoordinates K z₀ = s :=
    funext (readInObserver_chart K z₀ s)
  have h := mvfderiv_comp_apply q hDiff hCoord (complementCoordinateFrame K z₀ q d)
  rw [he, mvfderiv_eq_fderiv] at h
  change mvfderiv (𝓡 3) s q (complementCoordinateFrame K z₀ q d) =
    fderiv ℝ (readInObserver K z₀ s) (complementCoordinates K z₀ q)
      (mvfderiv (𝓡 3) (complementCoordinates K z₀) q
        (complementCoordinateFrame K z₀ q d)) at h
  rw [complementCoordinateFrame_velocity] at h
  exact h.symm

theorem cutoff_readInObserver_smooth (K : Representative) (z₀ : Circle)
    (s : Complement K → Y) (hs : ContMDiff (𝓡 3) 𝓘(ℝ,Y) ∞ s)
    (S : Set X) (hS : IsClosed S) (hsub : S ⊆ complementCoordinateOpen K z₀)
    (χ : X → ℝ) (hχ : ContDiff ℝ ∞ χ) (hzero : ∀ x ∉ S, χ x = 0) :
    ContDiff ℝ ∞ (fun x => χ x • readInObserver K z₀ s x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ (complementCoordinateOpen K z₀ : Set X)
  · have hS' : (complementCoordinateOpen K z₀ : Set X) ∈ 𝓝 x :=
      (complementCoordinateOpen K z₀).isOpen.mem_nhds hx
    exact hχ.contDiffAt.smul ((readInObserver_smoothOn K z₀ s hs).contDiffAt hS')
  · have hNear : ∀ᶠ y in 𝓝 x, y ∉ S :=
      hS.isOpen_compl.mem_nhds (fun h => hx (hsub h))
    have hEq : (fun _ : X => (0 : Y)) =ᶠ[𝓝 x] (fun y => χ y • readInObserver K z₀ s y) :=
      hNear.mono (fun y hy => by
        change (0 : Y) = χ y • readInObserver K z₀ s y
        rw [hzero y hy,zero_smul])
    exact contDiffAt_const.congr_of_eventuallyEq hEq.symm

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryFixedObserverCutoff


noncomputable section
open Set Function Filter
open scoped ContDiff Topology

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactNativeJetExpressions

variable {X E C : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : ℕ → Type*} (V : ∀ m, I m → C → X → E)

def dir {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (d : X) (f : X → Y) : X → Y :=
  fun x => fderiv ℝ f x d

def familyDir (d : X) (f : C → X → E) : C → X → E :=
  fun c => dir d (f c)

/-- The operator-valued coefficients in these finite local expressions
are common to the entire family C, not chosen separately for each field.
Equality is local only on the genuine coordinate open. -/
inductive LocalJetSpan (Ω : Set X) (r : ℕ) : (C → X → E) → Prop
  | zero : LocalJetSpan Ω r (fun _ _ => 0)
  | atom {m} (hm : m ≤ r) (i : I m) : LocalJetSpan Ω r (V m i)
  | plus {f g} (hf : LocalJetSpan Ω r f) (hg : LocalJetSpan Ω r g) :
      LocalJetSpan Ω r (fun a x => f a x + g a x)
  | applyOperator {f} (c : X → E →L[ℝ] E) (hc : ContDiffOn ℝ ∞ c Ω)
      (hf : LocalJetSpan Ω r f) : LocalJetSpan Ω r (fun a x => c x (f a x))
  | congrOn {f g} (hf : LocalJetSpan Ω r f) (h : ∀ a, EqOn (f a) (g a) Ω) :
      LocalJetSpan Ω r g

namespace LocalJetSpan

variable {V} {Ω : Set X} {r u : ℕ} {f : C → X → E}

theorem raise (h : LocalJetSpan V Ω r f) (hr : r ≤ u) :
    LocalJetSpan V Ω u f := by
  induction h with
  | zero => exact .zero
  | atom hm i => exact .atom (hm.trans hr) i
  | plus _ _ h1 h2 => exact .plus h1 h2
  | applyOperator c hc _ h1 => exact .applyOperator c hc h1
  | congrOn _ e h1 => exact .congrOn h1 e

theorem smooth (h : LocalJetSpan V Ω r f)
    (hs : ∀ m ≤ r, ∀ i a, ContDiffOn ℝ ∞ (V m i a) Ω) (a : C) :
    ContDiffOn ℝ ∞ (f a) Ω := by
  induction h with
  | zero => exact contDiffOn_const
  | atom hm i => exact hs _ hm i a
  | plus _ _ h1 h2 => exact h1.add h2
  | applyOperator _ hc _ h1 => exact hc.clm_apply h1
  | congrOn _ e h1 => exact h1.congr (e a).symm

private theorem dirSmooth {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hΩ : IsOpen Ω) (d : X) {c : X → Y} (hc : ContDiffOn ℝ ∞ c Ω) :
    ContDiffOn ℝ ∞ (dir d c) Ω := by
  intro x hx
  exact (((hc.contDiffAt (hΩ.mem_nhds hx)).fderiv_right
    (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)).clm_apply contDiffAt_const).contDiffWithinAt

theorem takeDirectionalDerivative (hΩ : IsOpen Ω) (d : X)
    (h : LocalJetSpan V Ω r f)
    (hs : ∀ m ≤ r, ∀ i a, ContDiffOn ℝ ∞ (V m i a) Ω)
    (hd : ∀ m ≤ r, ∀ i, LocalJetSpan V Ω (m+1) (familyDir d (V m i))) :
    LocalJetSpan V Ω (r+1) (familyDir d f) := by
  induction h with
  | zero =>
    apply LocalJetSpan.congrOn (f := fun _ _ => 0) .zero
    intro a x hx
    simp [familyDir,dir]
  | atom hm i => exact (hd _ hm i).raise (Nat.add_le_add_right hm 1)
  | @plus f g hf hg h1 h2 =>
    apply LocalJetSpan.congrOn (.plus h1 h2)
    intro a x hx
    have hF := ((hf.smooth hs a).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    have hG := ((hg.smooth hs a).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    change (fderiv ℝ (f a) x) d + (fderiv ℝ (g a) x) d =
      (fderiv ℝ (f a + g a) x) d
    rw [fderiv_add hF hG, ContinuousLinearMap.add_apply]
  | @applyOperator f c hc hf h1 =>
    have h2 : LocalJetSpan V Ω (r+1) (fun a x => (dir d c x) (f a x)) :=
      .applyOperator (dir d c) (dirSmooth hΩ d hc) (hf.raise (Nat.le_succ r))
    apply LocalJetSpan.congrOn (.plus (.applyOperator c hc h1) h2)
    intro a x hx
    have hC := (hc.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    have hF := ((hf.smooth hs a).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    simp only [familyDir,dir]
    rw [fderiv_clm_apply hC hF, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  | @congrOn f g hf e h1 =>
    apply LocalJetSpan.congrOn h1
    intro a x hx
    apply congrArg (fun L : X →L[ℝ] E => L d)
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ Ω := hΩ.mem_nhds hx
    have he : f a =ᶠ[𝓝 x] g a := hNear.mono (fun y hy => e a hy)
    exact he.fderiv_eq

theorem compactPointwiseControl (h : LocalJetSpan V Ω r f) (S : Set X)
    (hS : IsCompact S) (hsub : S ⊆ Ω)
    (G : C → X → ℝ)
    (hV : ∀ m ≤ r, ∀ i a x, x ∈ S → ‖V m i a x‖ ≤ G a x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a x, x ∈ S → ‖f a x‖ ≤ M * G a x := by
  induction h with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | atom hm i => exact ⟨1,zero_le_one,fun a x hx => by simpa using hV _ hm i a x hx⟩
  | @plus f g hf hg h1 h2 =>
    obtain ⟨M,hM,hMf⟩ := h1
    obtain ⟨N,hN,hNg⟩ := h2
    refine ⟨M+N,add_nonneg hM hN,?_⟩
    intro a x hx
    exact (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (hMf a x hx) (hNg a x hx))
  | @applyOperator f c hc hf h1 =>
    obtain ⟨M,hM,hMf⟩ := h1
    by_cases hne : S.Nonempty
    · have hcN : ContinuousOn (fun x => ‖c x‖) S := (hc.continuousOn.mono hsub).norm
      obtain ⟨y,hy,hmax⟩ := hS.exists_isMaxOn hne hcN
      refine ⟨‖c y‖ * M, mul_nonneg (norm_nonneg _) hM,?_⟩
      intro a x hx
      calc
        ‖c x (f a x)‖ ≤ ‖c x‖ * ‖f a x‖ := (c x).le_opNorm _
        _ ≤ ‖c y‖ * (M * G a x) :=
          mul_le_mul (hmax hx) (hMf a x hx) (norm_nonneg _) (norm_nonneg _)
        _ = _ := (mul_assoc _ _ _).symm
    · refine ⟨0,le_rfl,?_⟩
      intro a x hx
      exact (hne ⟨x,hx⟩).elim
  | congrOn hf he h1 =>
    obtain ⟨M,hM,hMf⟩ := h1
    refine ⟨M,hM,?_⟩
    intro a x hx
    rw [← he a (hsub hx)]
    exact hMf a x hx


/-- Only finite sums of actual rows are used. -/
theorem finsetSum {J : Type*} (s : Finset J) (g : J → C → X → E)
    (hg : ∀ i ∈ s, LocalJetSpan V Ω r (g i)) :
    LocalJetSpan V Ω r (fun a x => ∑ i ∈ s, g i a x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (LocalJetSpan.zero (V := V) (Ω := Ω) (r := r))
  | @insert i s hi hs =>
    apply LocalJetSpan.congrOn (.plus (hg i (Finset.mem_insert_self i s))
      (hs (fun j hj => hg j (Finset.mem_insert_of_mem hj))))
    intro a x hx
    simp [Finset.sum_insert hi]

theorem scalarMultiply (c : X → ℝ) (hc : ContDiffOn ℝ ∞ c Ω)
    (hf : LocalJetSpan V Ω r f) :
    LocalJetSpan V Ω r (fun a x => c x • f a x) := by
  let COp := fun x => c x • (ContinuousLinearMap.id ℝ E)
  have hC : ContDiffOn ℝ ∞ COp Ω := hc.smul contDiffOn_const
  apply LocalJetSpan.congrOn (.applyOperator COp hC hf)
  intro a x hx
  simp [COp]

end LocalJetSpan

end KnotHolonomy.ProofExecution20261113.OriginalCompactNativeJetExpressions

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryFixedObserverCutoff
example :
  ∀ (U : TopologicalSpace.Opens SphereIntegration.R3)
    (Q : Set SphereIntegration.R3), IsCompact Q → Q ⊆ U →
    ∃ (S : Set SphereIntegration.R3) (χ : SphereIntegration.R3 → ℝ),
      IsCompact S ∧ S ⊆ U ∧ ContDiff ℝ ∞ χ ∧
      (∀ x ∈ Q, χ x = 1) ∧ (∀ x ∉ S, χ x = 0) ∧ ∀ x, χ x ∈ Icc 0 1 :=
  actual_compact_chart_cutoff
#print axioms actual_compact_chart_cutoff
#print axioms fderiv_readInObserver_actual
#print axioms cutoff_readInObserver_smooth
end KnotHolonomy.ProofExecution20261113.OriginalBoundaryFixedObserverCutoff
#print axioms KnotHolonomy.ProofExecution20261113.OriginalCompactNativeJetExpressions.LocalJetSpan.takeDirectionalDerivative
#print axioms KnotHolonomy.ProofExecution20261113.OriginalCompactNativeJetExpressions.LocalJetSpan.compactPointwiseControl

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactNativeJetExpressions

example :
  ∀ {X E C : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : ℕ → Type} {V : ∀ m, I m → C → X → E}
    {Ω : Set X} {r : ℕ} {f : C → X → E},
    LocalJetSpan V Ω r f →
    ∀ (S : Set X), IsCompact S → S ⊆ Ω →
    ∀ (G : C → X → ℝ),
      (∀ m ≤ r, ∀ i a x, x ∈ S → ‖V m i a x‖ ≤ G a x) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ a x, x ∈ S → ‖f a x‖ ≤ M * G a x :=
    fun h S hS hsub G hV => h.compactPointwiseControl S hS hsub G hV

end KnotHolonomy.ProofExecution20261113.OriginalCompactNativeJetExpressions

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryFixedObserverCutoff

example :
  ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : Representative) (z₀ : Circle) (s : Complement K → Y),
    ContMDiff (𝓡 3) 𝓘(ℝ,Y) ∞ s →
    ∀ (q : Complement K) (d : SphereIntegration.R3),
      fderiv ℝ (readInObserver K z₀ s) (complementCoordinates K z₀ q) d =
        mvfderiv (𝓡 3) s q (complementCoordinateFrame K z₀ q d) :=
  fderiv_readInObserver_actual

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryFixedObserverCutoff


namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates

open KnotHolonomy.ProofExecution20261113.OriginalCompactNativeJetExpressions
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryFixedObserverCutoff
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.SourceNativeJetReadout
open KnotHolonomy.ProofExecution20261113.SourceTensorBorelReadout

variable (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
  (R : FloerPerturbations.SmoothConnection K) (k : ℕ) (z₀ : Circle)

private theorem nativeComponent_value_contMDiff (m : ℕ) (b : JetIndex m)
    (a : ConeSmoothOneForm K HilbertSU2) :
    ContMDiff (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ (nativeComponent K n hn R a m b) := by
  intro q
  exact (Bundle.contMDiffAt_totalSpace.mp
    ((nativeComponent K n hn R a m b).contMDiff q)).2

def observerBank (m : ℕ) (b : JetIndex m)
    (a : Core K n ell hn R k) : SphereIntegration.R3 → HilbertSU2 :=
  readInObserver K z₀ (nativeComponent K n hn R a.val m b)

theorem observerBank_smoothOn (m : ℕ) (b : JetIndex m)
    (a : Core K n ell hn R k) :
    ContDiffOn ℝ ∞ (observerBank K n ell hn R k z₀ m b a)
      (complementCoordinateOpen K z₀) :=
  readInObserver_smoothOn K z₀ _ (nativeComponent_value_contMDiff K n hn R m b a.val)

/-- Represent the actual adjoint coefficient as a sum of rank-one maps on
the fixed real trace Hilbert fiber. -/
def observerReferenceAdjoint (i : Fin 3) (x : SphereIntegration.R3) :
    HilbertSU2 →L[ℝ] HilbertSU2 :=
  ∑ j : Fin (Module.finrank ℝ HilbertSU2),
    ContinuousLinearMap.smulRightL ℝ HilbertSU2 HilbertSU2
      (coefficientONB.toBasis.coord j).toContinuousLinearMap
      (readInObserver K z₀
        (fun q => adjoint (tangentFormToSU2 (𝓡 3) R.val R.property.1 q
            (patchedConeFrame K n 1 q i)) (coefficientONB j)) x)

include hn in
theorem observerReferenceAdjoint_smoothOn (i : Fin 3) :
    ContDiffOn ℝ ∞ (observerReferenceAdjoint K n R z₀ i)
      (complementCoordinateOpen K z₀) := by
  classical
  unfold observerReferenceAdjoint
  apply ContDiffOn.sum
  intro j _
  exact (ContinuousLinearMap.smulRightL ℝ HilbertSU2 HilbertSU2
        (coefficientONB.toBasis.coord j).toContinuousLinearMap).contDiff.comp_contDiffOn
    (readInObserver_smoothOn K z₀ _ (frame_adjoint_constant_smooth K n hn R i (coefficientONB j)))

theorem observerReferenceAdjoint_exact (i : Fin 3) (q : Complement K) (w : HilbertSU2) :
    observerReferenceAdjoint K n R z₀ i (complementCoordinates K z₀ q) w =
      adjoint (tangentFormToSU2 (𝓡 3) R.val R.property.1 q (patchedConeFrame K n 1 q i)) w := by
  classical
  let L : HilbertSU2 →L[ℝ] HilbertSU2 :=
    adjoint (tangentFormToSU2 (𝓡 3) R.val R.property.1 q (patchedConeFrame K n 1 q i))
  simp only [observerReferenceAdjoint, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
    readInObserver_chart]
  change (∑ j, coefficientONB.toBasis.repr w j • L (coefficientONB j)) = L w
  calc
    _ = ∑ j, L (coefficientONB.toBasis.repr w j • coefficientONB j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
    _ = L (∑ j, coefficientONB.toBasis.repr w j • coefficientONB j) :=
      (map_sum L _ _).symm
    _ = L w := congrArg L (coefficientONB.toBasis.sum_repr w)

theorem observerBank_actual_derivative_in_span (d : SphereIntegration.R3)
    (m : ℕ) (b : JetIndex m) :
    LocalJetSpan (observerBank K n ell hn R k z₀) (complementCoordinateOpen K z₀) (m+1)
      (familyDir d (observerBank K n ell hn R k z₀ m b)) := by
  classical
  let V := observerBank K n ell hn R k z₀
  let Ω := complementCoordinateOpen K z₀
  let c := fun i => readInObserver K z₀ (fun q => coordinateFrameRead K n z₀ q d i)
  let θ := fun i j l => readInObserver K z₀ (correctionCoefficient K n hn i (b j) l)
  have hC (i : Fin 3) : ContDiffOn ℝ ∞ (c i) Ω :=
    readInObserver_smoothOn K z₀ _ (coordinateFrameRead_smooth K n hn z₀ d i)
  have hθ (i : Fin 3) (j : Fin (tensorRank 1 m)) (l : Fin 3) : ContDiffOn ℝ ∞ (θ i j l) Ω :=
    readInObserver_smoothOn K z₀ _ (correctionCoefficient_smooth K n hn i (b j) l)
  have hLead (i : Fin 3) : LocalJetSpan V Ω (m+1) (V (m+1) (Fin.cons i b)) :=
    .atom le_rfl _
  have hCorr (i : Fin 3) : LocalJetSpan V Ω (m+1)
      (fun a x => ∑ j, ∑ l, θ i j l x • V m (Function.update b j l) a x) := by
    apply LocalJetSpan.finsetSum Finset.univ
    intro j _
    apply LocalJetSpan.finsetSum Finset.univ
    intro l _
    exact (.atom (Nat.le_succ m) _ : LocalJetSpan V Ω (m+1)
      (V m (Function.update b j l))).scalarMultiply (θ i j l) (hθ i j l)
  have hRef (i : Fin 3) : LocalJetSpan V Ω (m+1)
      (fun a x => observerReferenceAdjoint K n R z₀ i x (V m b a x)) :=
    .applyOperator _ (observerReferenceAdjoint_smoothOn K n hn R z₀ i) (.atom (Nat.le_succ m) _)
  have hNeg (i : Fin 3) : LocalJetSpan V Ω (m+1)
      (fun a x => -observerReferenceAdjoint K n R z₀ i x (V m b a x)) := by
    apply LocalJetSpan.congrOn ((hRef i).scalarMultiply (fun _ => (-1 : ℝ)) contDiffOn_const)
    intro a x hx
    simp
  have hTerms (i : Fin 3) : LocalJetSpan V Ω (m+1)
      (fun a x => c i x •
        (V (m+1) (Fin.cons i b) a x + (∑ j, ∑ l, θ i j l x • V m (Function.update b j l) a x) +
          -observerReferenceAdjoint K n R z₀ i x (V m b a x))) :=
    ((hLead i).plus (hCorr i) |>.plus (hNeg i)).scalarMultiply (c i) (hC i)
  apply LocalJetSpan.congrOn (LocalJetSpan.finsetSum Finset.univ _ (fun i _ => hTerms i))
  intro a x hx
  let y : complementCoordinateOpen K z₀ := ⟨x,hx⟩
  let q : Complement K := (complementCoordinateDiffeomorph K z₀).symm y
  have hq : complementCoordinates K z₀ q = x := by
    exact congrArg Subtype.val ((complementCoordinateDiffeomorph K z₀).apply_symm_apply y)
  rw [← hq]
  simp only [c, θ, V, observerBank, readInObserver_chart, familyDir, dir,
    observerReferenceAdjoint_exact, ← sub_eq_add_neg]
  rw [fderiv_readInObserver_actual K z₀ _ (nativeComponent_value_contMDiff K n hn R m b a.val)]
  exact (coordinate_derivative_actual_native_component K n hn R z₀ d a.val m b q).symm

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalCompactNativeJetExpressions
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts

example :
  ∀ (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (R : FloerPerturbations.SmoothConnection K) (k : ℕ) (z₀ : Circle)
    (d : SphereIntegration.R3) (m : ℕ) (b : JetIndex m),
    LocalJetSpan (observerBank K n ell hn R k z₀) (complementCoordinateOpen K z₀) (m+1)
      (familyDir d (observerBank K n ell hn R k z₀ m b)) :=
  observerBank_actual_derivative_in_span

#print axioms observerBank_smoothOn
#print axioms observerReferenceAdjoint_smoothOn
#print axioms observerReferenceAdjoint_exact
#print axioms observerBank_actual_derivative_in_span

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates


namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalCompactNativeJetExpressions
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryFixedObserverCutoff
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts

variable (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
  (R : FloerPerturbations.SmoothConnection K) (k : ℕ) (z₀ : Circle)

def actualJetControl (a : Core K n ell hn R k) (q : Complement K) : ℝ :=
  ‖fieldCoordinates K n 1
      (smoothNativeField K (BoundaryOrbifoldSobolev.oneAsExtended K a.val)) q‖ +
    ∑ j : Fin 3, ‖BoundaryOrbifoldSobolev.oneJet K n hn R.val R.property.1 a.val (j.val+1) q‖

set_option maxHeartbeats 250000 in
theorem pointwise_actual_bank_zero_order (a : Core K n ell hn R k)
    (b : JetIndex 0) (q : Complement K) :
    ‖nativeComponent K n hn R a.val 0 b q‖ ≤
      ‖fieldCoordinates K n 1
          (smoothNativeField K (BoundaryOrbifoldSobolev.oneAsExtended K a.val)) q‖ := by
  let A := fieldCoordinates K n 1
    (smoothNativeField K (BoundaryOrbifoldSobolev.oneAsExtended K a.val)) q
  let j₀ : Fin (tensorRank 1 0) := ⟨0, by decide⟩
  have hh : nativeComponent K n hn R a.val 0 b q = A ((b j₀).succ) := by
    change a.val q (patchedConeFrame K n 1 q (b j₀)) = _
    unfold A
    generalize b j₀ = i
    fin_cases i <;> rfl
  rw [hh]
  exact PiLp.norm_apply_le A _

set_option maxHeartbeats 250000 in
theorem actual_bank_le_control (a : Core K n ell hn R k)
    {m : ℕ} (hm : m ≤ 3) (b : JetIndex m) (q : Complement K) :
    ‖nativeComponent K n hn R a.val m b q‖ ≤ actualJetControl K n ell hn R k a q := by
  rcases m with _|m
  · apply (pointwise_actual_bank_zero_order K n ell hn R k a b q).trans
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  · let F : Fin 3 → ℝ := fun j =>
      ‖BoundaryOrbifoldSobolev.oneJet K n hn R.val R.property.1 a.val (j.val+1) q‖
    let j : Fin 3 := ⟨m,Nat.lt_of_succ_le hm⟩
    have hslot : ‖nativeComponent K n hn R a.val (m+1) b q‖ ≤ F j :=
      actual_component_le_full_jet K n hn R a.val (m+1) b q
    have hF (i : Fin 3) : 0 ≤ F i := norm_nonneg _
    have hsum : F j ≤ ∑ i : Fin 3, F i :=
      Finset.single_le_sum (f := F) (fun i _ => hF i) (Finset.mem_univ j)
    let Z : ℝ :=
      ‖fieldCoordinates K n 1
        (smoothNativeField K (BoundaryOrbifoldSobolev.oneAsExtended K a.val)) q‖
    have hZ : 0 ≤ Z := norm_nonneg _
    change ‖nativeComponent K n hn R a.val (m+1) b q‖ ≤ Z + ∑ i : Fin 3, F i
    exact hslot.trans (hsum.trans (le_add_of_nonneg_left hZ))

set_option maxHeartbeats 160000 in
private theorem four_real_rows_L2_control {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (g₀ : X → ℝ) (g : Fin 3 → X → ℝ) (Z : ℝ)
    (h₀ : MemLp g₀ 2 μ) (h : ∀ j, MemLp (g j) 2 μ)
    (hZ₀ : (eLpNorm g₀ 2 μ).toReal ≤ Z) (hZ : ∀ j, (eLpNorm (g j) 2 μ).toReal ≤ Z) :
    MemLp (g₀ + ∑ j : Fin 3, g j) 2 μ ∧
      (eLpNorm (g₀ + ∑ j : Fin 3, g j) 2 μ).toReal ≤ 4 * Z := by
  have hsum : MemLp (∑ j : Fin 3, g j) 2 μ :=
    memLp_finsetSum' Finset.univ (fun j _ => h j)
  refine ⟨h₀.add hsum,?_⟩
  have hp : (1 : ENNReal) ≤ 2 := by norm_num
  have heAdd := eLpNorm_add_le (f := g₀) (g := ∑ j : Fin 3, g j) (μ := μ) hp
  have heSum := eLpNorm_sum_le (f := g) (s := Finset.univ) (μ := μ) hp
  have he : eLpNorm (g₀ + ∑ j : Fin 3, g j) 2 μ ≤
      eLpNorm g₀ 2 μ + ∑ j : Fin 3, eLpNorm (g j) 2 μ :=
    heAdd.trans (add_le_add (le_refl (eLpNorm g₀ 2 μ)) heSum)
  have hn0 : eLpNorm g₀ 2 μ ≠ ⊤ := h₀.eLpNorm_ne_top
  have hns : (∑ j : Fin 3, eLpNorm (g j) 2 μ) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j _ => (h j).eLpNorm_ne_top
  have hfinite : eLpNorm g₀ 2 μ + ∑ j : Fin 3, eLpNorm (g j) 2 μ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hn0,hns⟩
  refine (ENNReal.toReal_mono hfinite he).trans ?_
  rw [ENNReal.toReal_add hn0 hns, ENNReal.toReal_sum (fun j _ => (h j).eLpNorm_ne_top)]
  calc
    _ ≤ Z + ∑ _j : Fin 3, Z := add_le_add hZ₀ (Finset.sum_le_sum fun j _ => hZ j)
    _ = 4 * Z := by
      simp only [Finset.sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul]
      ring

set_option maxHeartbeats 250000 in
/-- The lower three slots are literally the first three entries of the
original k-jet product, for every original k ≥ 3. -/
theorem actualJetControl_physical_L2_bound (hk : 3 ≤ k) (a : Core K n ell hn R k) :
    MemLp (actualJetControl K n ell hn R k a) 2 (patchedConeMeasure K n) ∧
    (eLpNorm (actualJetControl K n ell hn R k a) 2 (patchedConeMeasure K n)).toReal ≤
      4 * ‖coreToBanach K n ell hn R k a‖ := by
  let μ := patchedConeMeasure K n
  let f₀ := fieldCoordinates K n 1
    (smoothNativeField K (BoundaryOrbifoldSobolev.oneAsExtended K a.val))
  let f := fun (j : Fin 3) =>
    BoundaryOrbifoldSobolev.oneJet K n hn R.val R.property.1 a.val (j.val+1)
  have hf₀ : MemLp f₀ 2 μ :=
    regularCoverSmooth_memL2 K (by exact_mod_cast hn) ell 1
      (BoundaryOrbifoldSobolev.oneAsExtended K a.val) a.property.1
  have hf (j : Fin 3) : MemLp (f j) 2 μ := a.property.2 (Fin.castLE hk j)
  let z := (coreToBanach K n ell hn R k a).val
  have h0 : (eLpNorm f₀ 2 μ).toReal ≤ ‖z‖ := by
    rw [← Lp.norm_toLp f₀ hf₀]
    change ‖z.fst‖ ≤ ‖z‖
    exact WithLp.norm_fst_le (H K (n : ℝ)) z
  have hj (j : Fin 3) : (eLpNorm (f j) 2 μ).toReal ≤ ‖z‖ := by
    rw [← Lp.norm_toLp (f j) (hf j)]
    change ‖z.snd (Fin.castLE hk j)‖ ≤ ‖z‖
    exact (PiLp.norm_apply_le z.snd (Fin.castLE hk j)).trans (WithLp.norm_snd_le (H K (n : ℝ)) z)
  let g₀ : Complement K → ℝ := fun q => ‖f₀ q‖
  let g (j : Fin 3) : Complement K → ℝ := fun q => ‖f j q‖
  have hZ₀ : (eLpNorm g₀ 2 μ).toReal ≤ ‖z‖ := by
    simpa only [g₀,eLpNorm_norm f₀ hf₀.aestronglyMeasurable] using h0
  have hZ (j : Fin 3) : (eLpNorm (g j) 2 μ).toReal ≤ ‖z‖ := by
    simpa only [g,eLpNorm_norm (f j) (hf j).aestronglyMeasurable] using hj j
  have hEq : actualJetControl K n ell hn R k a = g₀ + ∑ j : Fin 3, g j := by
    funext p
    simp only [actualJetControl,g₀,g,f₀,f,Pi.add_apply,Finset.sum_apply]
  rw [hEq]
  exact four_real_rows_L2_control g₀ g ‖z‖ hf₀.norm (fun j => (hf j).norm) hZ₀ hZ

example :
  ∀ (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (R : FloerPerturbations.SmoothConnection K) (k : ℕ), 3 ≤ k →
    ∀ (a : Core K n ell hn R k),
      MemLp (actualJetControl K n ell hn R k a) 2 (patchedConeMeasure K n) ∧
      (eLpNorm (actualJetControl K n ell hn R k a) 2 (patchedConeMeasure K n)).toReal ≤
        4 * ‖coreToBanach K n ell hn R k a‖ :=
  actualJetControl_physical_L2_bound

#print axioms pointwise_actual_bank_zero_order
#print axioms actual_bank_le_control
#print axioms actualJetControl_physical_L2_bound

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates


namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalCompactNativeJetExpressions
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryFixedObserverCutoff
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts

variable (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
  (R : FloerPerturbations.SmoothConnection K) (k : ℕ) (z₀ : Circle)

set_option maxHeartbeats 280000 in
theorem actual_cutoff_mixed_row_in_span (χ : SphereIntegration.R3 → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (b : JetIndex 0)
    (d₀ d₁ d₂ : SphereIntegration.R3) :
    LocalJetSpan (observerBank K n ell hn R k z₀) (complementCoordinateOpen K z₀) 3
      (familyDir d₂ (familyDir d₁ (familyDir d₀
        (fun a x => χ x • observerBank K n ell hn R k z₀ 0 b a x)))) := by
  let V := observerBank K n ell hn R k z₀
  let Ω := complementCoordinateOpen K z₀
  have hS (r : ℕ) : ∀ m ≤ r, ∀ i a, ContDiffOn ℝ ∞ (V m i a) Ω :=
    fun m _ i a => observerBank_smoothOn K n ell hn R k z₀ m i a
  have hA (d : SphereIntegration.R3) (r : ℕ) :
      ∀ m ≤ r, ∀ i, LocalJetSpan V Ω (m+1) (familyDir d (V m i)) :=
    fun m _ i => observerBank_actual_derivative_in_span K n ell hn R k z₀ d m i
  have h0 : LocalJetSpan V Ω 0 (fun a x => χ x • V 0 b a x) :=
    (LocalJetSpan.atom (V:=V) (Ω:=Ω) (r:=0) le_rfl b).scalarMultiply χ hχ.contDiffOn
  have h1 := h0.takeDirectionalDerivative Ω.isOpen d₀ (hS _) (hA d₀ _)
  have h2 := h1.takeDirectionalDerivative Ω.isOpen d₁ (hS _) (hA d₁ _)
  exact h2.takeDirectionalDerivative Ω.isOpen d₂ (hS _) (hA d₂ _)

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalCompactNativeJetExpressions
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryFixedObserverCutoff
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts

variable (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
  (R : FloerPerturbations.SmoothConnection K) (k : ℕ) (z₀ : Circle)

def cutoffObserverComponent (χ : SphereIntegration.R3 → ℝ)
    (b : JetIndex 0) (a : Core K n ell hn R k) : SphereIntegration.R3 → HilbertSU2 :=
  fun x => χ x • observerBank K n ell hn R k z₀ 0 b a x

theorem cutoffObserverComponent_smooth_compact
    (S : Set SphereIntegration.R3) (hS : IsCompact S) (hsub : S ⊆ complementCoordinateOpen K z₀)
    (χ : SphereIntegration.R3 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (h0 : ∀ x ∉ S, χ x = 0) (b : JetIndex 0) (a : Core K n ell hn R k) :
    ContDiff ℝ ∞ (cutoffObserverComponent K n ell hn R k z₀ χ b a) ∧
      tsupport (cutoffObserverComponent K n ell hn R k z₀ χ b a) ⊆ S := by
  refine ⟨cutoff_readInObserver_smooth K z₀ _
    (nativeComponent_value_contMDiff K n hn R 0 b a.val) S hS.isClosed hsub χ hχ h0,?_⟩
  apply closure_minimal _ hS.isClosed
  intro x hx
  by_contra h
  exact hx (by simp [cutoffObserverComponent,h0 x h])

include hn in
private theorem actual_coordinate_volume_lower (S : Set SphereIntegration.R3)
    (hS : IsCompact S) (hsub : S ⊆ complementCoordinateOpen K z₀) :
    ∃ c : ℝ, 0 < c ∧
      ENNReal.ofReal c • (volume : Measure SphereIntegration.R3).restrict S ≤
        Measure.map (complementCoordinates K z₀) (patchedConeMeasure K n) := by
  let U := complementCoordinateOpen K z₀
  let T : Set U := Subtype.val ⁻¹' S
  have hST : S ⊆ Set.range (Subtype.val : U → SphereIntegration.R3) := by
    intro x hx
    exact ⟨⟨x,hsub hx⟩,rfl⟩
  have ht : IsCompact T := Topology.IsInducing.subtypeVal.isCompact_preimage' hS hST
  obtain ⟨c,M,hc,_,hD⟩ := actual_coordinate_density_compact_bounds K n hn z₀ T ht
  refine ⟨c,hc,?_⟩
  rw [patchedConeMeasure_map_coordinates K n z₀]
  have he : (volume : Measure SphereIntegration.R3).withDensity
        (S.indicator (fun _ => ENNReal.ofReal c)) =
      ENNReal.ofReal c • volume.restrict S := by
    rw [withDensity_indicator hS.measurableSet,withDensity_const]
  rw [← he]
  apply withDensity_mono
  filter_upwards with x
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    exact (hD ⟨x,hsub hx⟩ hx).1
  · simp [Set.indicator_of_notMem hx]


example :
  ∀ (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (z₀ : Circle)
    (S : Set SphereIntegration.R3), IsCompact S → S ⊆ complementCoordinateOpen K z₀ →
    ∃ c : ℝ, 0 < c ∧
      ENNReal.ofReal c • (volume : Measure SphereIntegration.R3).restrict S ≤
        Measure.map (complementCoordinates K z₀) (patchedConeMeasure K n) :=
  actual_coordinate_volume_lower

example :
  ∀ (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (R : FloerPerturbations.SmoothConnection K) (k : ℕ) (z₀ : Circle)
    (χ : SphereIntegration.R3 → ℝ), ContDiff ℝ ∞ χ →
    ∀ (b : JetIndex 0) (d₀ d₁ d₂ : SphereIntegration.R3),
      LocalJetSpan (observerBank K n ell hn R k z₀) (complementCoordinateOpen K z₀) 3
        (familyDir d₂ (familyDir d₁ (familyDir d₀
          (fun a x => χ x • observerBank K n ell hn R k z₀ 0 b a x)))) :=
  actual_cutoff_mixed_row_in_span

#print axioms cutoffObserverComponent_smooth_compact
#print axioms actual_coordinate_volume_lower
#print axioms actual_cutoff_mixed_row_in_span

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates


namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalCompactNativeJetExpressions
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryFixedObserverCutoff
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts

variable (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
  (R : FloerPerturbations.SmoothConnection K) (k : ℕ) (z₀ : Circle)

private theorem localized_density_L2_compare {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set SphereIntegration.R3)
    (ν : Measure SphereIntegration.R3) (c : ℝ) (hc : 0 < c)
    (hν : ENNReal.ofReal c • (volume : Measure SphereIntegration.R3).restrict S ≤ ν)
    (f : SphereIntegration.R3 → E) (hVol : MemLp f 2 volume) (hνL : MemLp f 2 ν)
    (hS : Function.support f ⊆ S) :
    Real.sqrt c * (eLpNorm f 2 volume).toReal ≤ (eLpNorm f 2 ν).toReal := by
  have hexp : ((1 / (2 : ENNReal)).toReal : ℝ) = (1 : ℝ) / 2 := by
    norm_num [ENNReal.toReal_div]
  have h := eLpNorm_mono_measure (p := (2 : ENNReal)) f hν
  rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top (p := (2 : ENNReal))
      (by norm_num) (by norm_num) (ENNReal.ofReal c),
    eLpNorm_restrict_eq_of_support_subset (p := (2 : ENNReal)) hVol.aestronglyMeasurable hS,
    hexp, smul_eq_mul] at h
  have hr := ENNReal.toReal_mono hνL.eLpNorm_ne_top h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hc.le,
    ← Real.sqrt_eq_rpow] at hr
  exact hr

set_option maxHeartbeats 420000 in
theorem actual_cutoff_mixed_physical_L2
    (hk : 3 ≤ k) (S : Set SphereIntegration.R3) (hS : IsCompact S)
    (hsub : S ⊆ complementCoordinateOpen K z₀)
    (χ : SphereIntegration.R3 → ℝ) (hχ : ContDiff ℝ ∞ χ) (h0 : ∀ x ∉ S, χ x = 0)
    (b : JetIndex 0) (d₀ d₁ d₂ : SphereIntegration.R3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : Core K n ell hn R k,
      let F := cutoffObserverComponent K n ell hn R k z₀ χ b a
      let D := dir d₂ (dir d₁ (dir d₀ F))
      ContDiff ℝ ∞ F ∧ tsupport F ⊆ S ∧
        MemLp D 2 volume ∧
        (eLpNorm D 2 volume).toReal ≤ M * ‖coreToBanach K n ell hn R k a‖ := by
  let μ := patchedConeMeasure K n
  let e := complementCoordinates K z₀
  let ν := Measure.map e μ
  let G := fun a => readInObserver K z₀ (actualJetControl K n ell hn R k a)
  let D := familyDir d₂ (familyDir d₁ (familyDir d₀
    (cutoffObserverComponent K n ell hn R k z₀ χ b)))
  have hD := actual_cutoff_mixed_row_in_span K n ell hn R k z₀ χ hχ b d₀ d₁ d₂
  change LocalJetSpan (observerBank K n ell hn R k z₀) (complementCoordinateOpen K z₀) 3 D at hD
  have hv (m : ℕ) (hm : m ≤ 3) (i : JetIndex m) (a : Core K n ell hn R k)
      (x : SphereIntegration.R3) (hx : x ∈ S) :
      ‖observerBank K n ell hn R k z₀ m i a x‖ ≤ G a x := by
    let y : complementCoordinateOpen K z₀ := ⟨x,hsub hx⟩
    have hbank := actual_bank_le_control K n ell hn R k a hm i
      ((complementCoordinateDiffeomorph K z₀).symm y)
    change ‖readInObserver K z₀ (nativeComponent K n hn R a.val m i) y.1‖ ≤
      readInObserver K z₀ (actualJetControl K n ell hn R k a) y.1
    simpa only [readInObserver_onSubtype] using hbank
  obtain ⟨B,hB,hbound⟩ := hD.compactPointwiseControl S hS hsub G hv
  obtain ⟨c,hc,hmass⟩ := actual_coordinate_volume_lower K n hn z₀ S hS hsub
  have hcpos := Real.sqrt_pos.2 hc
  refine ⟨4*B/Real.sqrt c,div_nonneg (mul_nonneg (by norm_num) hB) hcpos.le,?_⟩
  intro a
  let F := cutoffObserverComponent K n ell hn R k z₀ χ b a
  have hF := cutoffObserverComponent_smooth_compact K n ell hn R k z₀ S hS hsub χ hχ h0 b a
  have hFc : HasCompactSupport F := hS.of_isClosed_subset (isClosed_tsupport F) hF.2
  have first : ContDiff ℝ ∞ (dir d₀ F) :=
    (hF.1.fderiv_right (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)).clm_apply contDiff_const
  have second : ContDiff ℝ ∞ (dir d₁ (dir d₀ F)) :=
    (first.fderiv_right (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)).clm_apply contDiff_const
  have hDd : ContDiff ℝ ∞ (D a) :=
    (second.fderiv_right (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)).clm_apply contDiff_const
  have hDC : HasCompactSupport (D a) :=
    ((hFc.fderiv_apply ℝ d₀).fderiv_apply ℝ d₁).fderiv_apply ℝ d₂
  have hDa : MemLp (D a) 2 volume := hDd.continuous.memLp_of_hasCompactSupport hDC
  have dz (g : SphereIntegration.R3 → HilbertSU2) (u : SphereIntegration.R3)
      (hz : ∀ x ∉ S, g x = 0) : ∀ x ∉ S, dir u g x = 0 := by
    intro x hx
    have hNear : ∀ᶠ y in 𝓝 x, y ∉ S := hS.isClosed.isOpen_compl.mem_nhds hx
    have he : g =ᶠ[𝓝 x] (fun _ => 0) := hNear.mono hz
    simp [dir,he.fderiv_eq]
  have hzero : ∀ x ∉ S, D a x = 0 :=
    dz _ d₂ (dz _ d₁ (dz _ d₀ (fun x hx => by simp [F,cutoffObserverComponent,h0 x hx])))
  have hsup : Function.support (D a) ⊆ S :=
    fun x hx => by by_contra hh; exact hx (hzero x hh)
  have hnorm (p : Complement K) :
      ‖D a (e p)‖ ≤ B * ‖actualJetControl K n ell hn R k a p‖ := by
    have hpos : 0 ≤ actualJetControl K n ell hn R k a p := by
      unfold actualJetControl
      exact add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg hpos]
    by_cases h : e p ∈ S
    · simpa only [G,e,readInObserver_chart] using hbound a (e p) h
    · rw [hzero _ h,norm_zero]
      exact mul_nonneg hB hpos
  obtain ⟨hG,hGbound⟩ := actualJetControl_physical_L2_bound K n ell hn R k hk a
  have he : Measurable e := (complementCoordinates_contMDiff K z₀).continuous.measurable
  have hDM : AEStronglyMeasurable (D a) ν := hDd.continuous.aestronglyMeasurable
  have hDMe : AEStronglyMeasurable (D a ∘ e) μ :=
    (hDd.continuous.comp (complementCoordinates_contMDiff K z₀).continuous).aestronglyMeasurable
  have hEp :
      eLpNorm (D a) 2 ν ≤ ENNReal.ofReal B * eLpNorm (actualJetControl K n ell hn R k a) 2 μ := by
    rw [eLpNorm_map_measure hDM he.aemeasurable]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hDMe
      (Filter.Eventually.of_forall (fun p => hnorm p)) 2
  have hfin :
      ENNReal.ofReal B * eLpNorm (actualJetControl K n ell hn R k a) 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.eLpNorm_ne_top
  have hDν : MemLp (D a) 2 ν :=
    memLp_iff.mpr (hEp.trans_lt (lt_top_iff_ne_top.mpr hfin))
  have hl2 := localized_density_L2_compare S ν c hc hmass (D a) hDa hDν hsup
  have hu : (eLpNorm (D a) 2 ν).toReal ≤ B * (eLpNorm (actualJetControl K n ell hn R k a) 2 μ).toReal := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono hfin hEp
  refine ⟨hF.1,hF.2,hDa,?_⟩
  change (eLpNorm (D a) 2 volume).toReal ≤ _
  rw [div_mul_eq_mul_div₀]
  apply (le_div_iff₀ hcpos).2
  calc
    _ = Real.sqrt c * (eLpNorm (D a) 2 volume).toReal := mul_comm _ _
    _ ≤ (eLpNorm (D a) 2 ν).toReal := hl2
    _ ≤ B * (4 * ‖coreToBanach K n ell hn R k a‖) := hu.trans (mul_le_mul_of_nonneg_left hGbound hB)
    _ = _ := by ring

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryFixedObserverCutoff
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts

example :
  ∀ (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (R : FloerPerturbations.SmoothConnection K) (k : ℕ) (z₀ : Circle),
    3 ≤ k →
    ∀ (S : Set SphereIntegration.R3), IsCompact S → S ⊆ complementCoordinateOpen K z₀ →
    ∀ (χ : SphereIntegration.R3 → ℝ), ContDiff ℝ ∞ χ → (∀ x ∉ S, χ x = 0) →
    ∀ (b : JetIndex 0) (d₀ d₁ d₂ : SphereIntegration.R3),
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : Core K n ell hn R k,
      let F := fun x => χ x • readInObserver K z₀ (nativeComponent K n hn R a.val 0 b) x
      let D := fun x => fderiv ℝ
        (fun y => fderiv ℝ (fun u => fderiv ℝ F u d₀) y d₁) x d₂
      ContDiff ℝ ∞ F ∧ tsupport F ⊆ S ∧
        MemLp D 2 volume ∧
        (eLpNorm D 2 volume).toReal ≤ M * ‖coreToBanach K n ell hn R k a‖ :=
   actual_cutoff_mixed_physical_L2

#print axioms localized_density_L2_compare
#print axioms actual_cutoff_mixed_physical_L2
end KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates

end

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
open Set Filter Function Bundle Manifold MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts
open KnotHolonomy.FullContracts20261013.FloerCriticalContracts
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactHolonomyBoxFTC
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryFixedObserverCutoff
open KnotHolonomy.ProofExecution20261113.OriginalCompactNativeJetExpressions
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace

private def boxToR3 : RBox ≃L[ℝ] SphereIntegration.R3 where
  toFun u := ![u.1,u.2.1,u.2.2]
  invFun x := (x 0,x 1,x 2)
  left_inv u := by cases u with | mk x yz => cases yz; rfl
  right_inv x := by ext j; fin_cases j <;> rfl
  map_add' u v := by ext j; fin_cases j <;> rfl
  map_smul' r u := by ext j; fin_cases j <;> rfl
  continuous_toFun := continuous_pi (fun j => by
    fin_cases j
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd)
  continuous_invFun :=
    (continuous_apply (0 : Fin 3)).prodMk
      ((continuous_apply (1 : Fin 3)).prodMk (continuous_apply (2 : Fin 3)))

private theorem boxToR3_measurePreserving :
    MeasurePreserving boxToR3
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))
      (volume : Measure SphereIntegration.R3) := by
  have h : ⇑piThreeBox.symm = ⇑boxToR3 := by
    funext u
    apply piThreeBox.injective
    rw [MeasurableEquiv.apply_symm_apply,piThreeBox_values]
    cases u with | mk x yz => cases yz; rfl
  rw [← h]
  exact MeasurePreserving.symm piThreeBox piThreeBox_measurePreserving

private theorem dir_comp_box_map (F : SphereIntegration.R3 → HilbertSU2)
    (hF : Differentiable ℝ F) (d x : RBox) :
    dir d (F ∘ boxToR3) x = dir (boxToR3 d) F (boxToR3 x) := by
  let e := boxToR3.toContinuousLinearMap
  change (fderiv ℝ (F ∘ e) x) d = (fderiv ℝ F (e x)) (e d)
  have he := fderiv_comp x (hF (e x)) e.differentiable.differentiableAt
  simp only [he, e.fderiv, ContinuousLinearMap.comp_apply]

private theorem boxed_mixed_exact (F : SphereIntegration.R3 → HilbertSU2)
    (hF : ContDiff ℝ ∞ F) :
    partial2 (partial1 (partial0 (F ∘ boxToR3))) =
      dir (boxToR3 (0,0,1)) (dir (boxToR3 (0,1,0)) (dir (boxToR3 (1,0,0)) F)) ∘ boxToR3 := by
  have h (f : SphereIntegration.R3 → HilbertSU2) (s : ContDiff ℝ ∞ f) (v : SphereIntegration.R3) :
      ContDiff ℝ ∞ (dir v f) :=
    (s.fderiv_right (show ∞ + 1 ≤ (∞ : ℕ∞ω) from by simp)).clm_apply contDiff_const
  have ha : partial0 (F ∘ boxToR3) = dir (boxToR3 (1,0,0)) F ∘ boxToR3 :=
    funext (dir_comp_box_map F (hF.differentiable (by simp)) (1,0,0))
  have hb : partial1 (partial0 (F ∘ boxToR3)) =
      dir (boxToR3 (0,1,0)) (dir (boxToR3 (1,0,0)) F) ∘ boxToR3 := by
    rw [ha]
    exact funext (dir_comp_box_map _
      ((h F hF _).differentiable (by simp)) (0,1,0))
  rw [hb]
  exact funext (dir_comp_box_map _
    ((h _ (h F hF _) _).differentiable (by simp)) (0,0,1))

private theorem boxed_mixed_eLpNorm_transfer
    (F : SphereIntegration.R3 → HilbertSU2) (hF : ContDiff ℝ ∞ F)
    (hD : MemLp (dir (boxToR3 (0,0,1)) (dir (boxToR3 (0,1,0)) (dir (boxToR3 (1,0,0)) F))) 2 volume) :
    MemLp (partial2 (partial1 (partial0 (F ∘ boxToR3)))) 2
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) ∧
    Real.sqrt (∫ v, ‖partial2 (partial1 (partial0 (F ∘ boxToR3))) v‖ ^ 2
      ∂ ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))) =
      (eLpNorm (dir (boxToR3 (0,0,1)) (dir (boxToR3 (0,1,0)) (dir (boxToR3 (1,0,0)) F))) 2 volume).toReal := by
  let g := dir (boxToR3 (0,0,1)) (dir (boxToR3 (0,1,0)) (dir (boxToR3 (1,0,0)) F))
  rw [boxed_mixed_exact F hF]
  refine ⟨hD.comp_measurePreserving boxToR3_measurePreserving,?_⟩
  let μ := (volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))
  have he : MeasurableEmbedding boxToR3 := boxToR3.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have hi := boxToR3_measurePreserving.integral_comp he (fun v => ‖g v‖ ^ 2)
  rw [show (∫ v, ‖(g ∘ boxToR3) v‖ ^ 2 ∂μ) = ∫ v, ‖g v‖ ^ 2 ∂volume from hi]
  rw [hD.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  rw [ENNReal.toReal_ofReal]
  · norm_num [g, Real.sqrt_eq_rpow, Real.rpow_two, one_div]
  · positivity

private theorem actual_local_core_frame_sup (K : Representative) (n ell : ℕ)
    (hn : (n : ℝ) ≠ 0) (A : SmoothConnection K) (k : ℕ) (hk : 3 ≤ k) (z₀ : Circle)
    (Q : Set (Complement K)) (hQ : IsCompact Q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : Core K n ell hn A k) (q : Complement K), q ∈ Q → ∀ i : Fin 3,
      ‖a.val q (patchedConeFrame K n 1 q i)‖ ≤ M * ‖coreToBanach K n ell hn A k a‖ := by
  let e := complementCoordinates K z₀
  let Ω := complementCoordinateOpen K z₀
  let Qc := e '' Q
  obtain ⟨S,χ,hS,hSsub,hχ,hχQ,hχ0,_⟩ :=
    actual_compact_chart_cutoff Ω Qc (complementCoordinates_image_compact K z₀ hQ)
      (fun x hx => by rcases hx with ⟨q,hq,rfl⟩; exact complementCoordinates_mem K z₀ q)
  obtain ⟨R0,hR0⟩ := (Metric.isBounded_iff_subset_closedBall (0 : SphereIntegration.R3)).mp hS.isBounded
  let R := max R0 0
  have hR : 0 ≤ R := le_max_right _ _
  have hj (x : SphereIntegration.R3) (hx : x ∈ S) (j : Fin 3) : |x j| ≤ R := by
    have hh : ‖x‖ ≤ R0 := by simpa [Metric.mem_closedBall,dist_zero_right] using hR0 hx
    exact (norm_le_pi_norm x j).trans (hh.trans (le_max_left _ _))
  have hQS : Qc ⊆ S := by
    intro x hx
    by_contra h
    have := hχQ x hx
    rw [hχ0 x h] at this
    norm_num at this
  let left : RBox := (-(R+1),-(R+1),-(R+1))
  let hM (i : Fin 3) := actual_cutoff_mixed_physical_L2 K n ell hn A k z₀ hk
    S hS hSsub χ hχ hχ0 (fun _ => i) (boxToR3 (1,0,0)) (boxToR3 (0,1,0)) (boxToR3 (0,0,1))
  choose M hM0 hMb using hM
  refine ⟨Real.sqrt ((2*R+1)^3) * (∑ i, M i),
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun i _ => hM0 i),?_⟩
  intro a q hq i
  let FF := cutoffObserverComponent K n ell hn A k z₀ χ (fun _ => i) a
  let bb := boxToR3.symm (e q)
  have qin : e q ∈ S := hQS ⟨q,hq,rfl⟩
  have h0 : left.1 ≤ bb.1 := by
    have h := (abs_le.mp (hj (e q) qin 0)).1
    change -(R+1) ≤ (e q) 0
    linarith
  have h1 : left.2.1 ≤ bb.2.1 := by
    have h := (abs_le.mp (hj (e q) qin 1)).1
    change -(R+1) ≤ (e q) 1
    linarith
  have h2 : left.2.2 ≤ bb.2.2 := by
    have h := (abs_le.mp (hj (e q) qin 2)).1
    change -(R+1) ≤ (e q) 2
    linarith
  have hl (x : RBox) (j : Fin 3) (hh : boxToR3 x j = -(R+1)) :
      FF (boxToR3 x) = 0 := by
    have hns : boxToR3 x ∉ S := by
      intro hx
      have hp := (abs_le.mp (hj _ hx j)).1
      rw [hh] at hp
      linarith
    simp [FF,cutoffObserverComponent,hχ0 _ hns]
  obtain ⟨hF,hFS,hD,hDnorm⟩ := hMb i a
  obtain ⟨hbD,hint⟩ := boxed_mixed_eLpNorm_transfer FF hF hD
  have hFder := boxFTC_smooth_mixed_point_bound (FF ∘ boxToR3)
    (hF.comp boxToR3.toContinuousLinearMap.contDiff) left bb h0 h1 h2
    (fun y z => hl (left.1,y,z) 0 rfl)
    (fun x z => hl (x,left.2.1,z) 1 rfl)
    (fun x y => hl (x,y,left.2.2) 2 rfl) hbD
  have he : (FF ∘ boxToR3) bb = a.val q (patchedConeFrame K n 1 q i) := by
    rw [Function.comp_apply,boxToR3.apply_symm_apply]
    have hcut : χ (complementCoordinates K z₀ q) = 1 := hχQ _ ⟨q,hq,rfl⟩
    change χ (complementCoordinates K z₀ q) •
      readInObserver K z₀ (nativeComponent K n hn A a.val 0 (fun _ => i))
        (complementCoordinates K z₀ q) = _
    calc
      _ = nativeComponent K n hn A a.val 0 (fun _ => i) q := by
        rw [hcut,readInObserver_chart,one_smul]
      _ = _ := rfl
  have hvol : (bb.1-left.1)*((bb.2.1-left.2.1)*(bb.2.2-left.2.2)) ≤ (2*R+1)^3 := by
    have h00 : bb.1 - left.1 ≤ 2*R+1 := by
      have h := (abs_le.mp (hj (e q) qin 0)).2
      change (e q) 0 - (-(R+1)) ≤ _
      linarith
    have h11 : bb.2.1 - left.2.1 ≤ 2*R+1 := by
      have h := (abs_le.mp (hj (e q) qin 1)).2
      change (e q) 1 - (-(R+1)) ≤ _
      linarith
    have h22 : bb.2.2 - left.2.2 ≤ 2*R+1 := by
      have h := (abs_le.mp (hj (e q) qin 2)).2
      change (e q) 2 - (-(R+1)) ≤ _
      linarith
    rw [pow_succ,pow_two,mul_assoc]
    exact mul_le_mul h00 (mul_le_mul h11 h22 (sub_nonneg.2 h2) (by positivity))
      (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (by positivity)
  rw [← he]
  rw [hint] at hFder
  refine hFder.trans ?_
  calc
    _ ≤ Real.sqrt ((2*R+1)^3) * (M i * ‖coreToBanach K n ell hn A k a‖) := by
      apply mul_le_mul (Real.sqrt_le_sqrt hvol) hDnorm
      · exact ENNReal.toReal_nonneg
      · exact Real.sqrt_nonneg _
    _ ≤ Real.sqrt ((2*R+1)^3) * ((∑ j, M j) * ‖coreToBanach K n ell hn A k a‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := M) (fun j _ => hM0 j) (Finset.mem_univ i))
        (norm_nonneg _)) (Real.sqrt_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm



/-- The actual original absolute compact-atom trace. The private completion
continuation receives precisely the assembled H1/native H2 theorem. -/
theorem the_same_original_holonomy_atoms_have_their_bounded_native_Sobolev_coefficient_trace :
    ExpectedB2838 := by
  apply nativeTrace_of_exact_original_frame_sup
  intro K n ell hn A k hk z₀ Q hQ
  exact actual_local_core_frame_sup K n ell hn A k hk z₀ Q hQ

example :
  ∀ (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (A : SmoothConnection K) (k : ℕ), 3 ≤ k →
    BanachModelComparisonGoal K n ell hn.ne' A k →
    ∀ (P : IntrinsicGenerator K) (z₀ : Circle),
      let Disk := {z : ℂ // ‖z‖ ≤ 1}
      let Time := Set.Icc (0 : ℝ) 1
      let J := Disk × Time
      let U := BanachConfiguration K n ell hn.ne' A k
      ∃ (L : Fin P.arity → U →L[ℝ] C(J, Matrix2)) (C : ℝ),
        0 ≤ C ∧ (∀ i, ‖L i‖ ≤ C) ∧
        (∀ (a : Core K n ell hn.ne' A k) (i : Fin P.arity) (z : Disk) (t : Time),
          L i (coreToBanach K n ell hn.ne' A k a) (z,t) =
            matrixOneForm a.val (P.tori.curve i z.val t.val)
              (realCurveTangent (𝓡 3) (P.tori.curve i z.val) t.val) ∧
          actualOriginalDiskCurve K P (coreConnection A a.val) i z t =
            actualOriginalDiskCurve K P A i z t +
              L i (coreToBanach K n ell hn.ne' A k a) (z,t)) ∧
        (∀ (R : ℝ), 0 ≤ R →
          ∃ M : ℝ, 0 ≤ M ∧
            ∀ (u : U), ‖u‖ ≤ R → ∀ (i : Fin P.arity) (z : Disk),
                ‖matrixMultiplicationPathCLM
                  (actualOriginalDiskCurve K P A i z +
                    ⟨fun t : Time => L i u (z,t),
                      (L i u).continuous.comp (continuous_const.prodMk continuous_id)⟩)‖ ≤ M) :=
  the_same_original_holonomy_atoms_have_their_bounded_native_Sobolev_coefficient_trace

#print axioms boxToR3_measurePreserving
#print axioms boxed_mixed_exact
#print axioms boxed_mixed_eLpNorm_transfer
#print axioms actual_local_core_frame_sup
#print axioms the_same_original_holonomy_atoms_have_their_bounded_native_Sobolev_coefficient_trace

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace
end

end
