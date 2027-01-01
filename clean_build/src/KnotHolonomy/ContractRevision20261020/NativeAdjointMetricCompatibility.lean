import KnotHolonomy.ContractRevision20261020.NativeAdjointChartConnection

/-!
Intrinsic metric compatibility of the SAME original induced Dref.
The metric defect is tensorial in the two section arguments. Its value on
actual fixed-chart constant sections vanishes by the derived chart-operator
skewness. Tensoriality then supplies the original identity for every pair
of genuinely differentiable sections, with no extra connection hypothesis.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeAdjointChartIsometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

/-- The actual fiber inner product is differentiable on actual
differentiable sections. This uses the proved original chart isometry. -/
theorem nativeAdjointInner_mdifferentiableAt
    (T S : Section E) (q : ASDGeometry.Complement G)
    (hT : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel))
        (fun x => (⟨x,T x⟩ : TotalSpace AdjointModel (Fiber E))) q)
    (hS : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel))
        (fun x => (⟨x,S x⟩ : TotalSpace AdjointModel (Fiber E))) q) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) (fun x => ⟪T x,S x⟫_ℝ) q := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let e := trivializationAt AdjointModel (Fiber E) q
  have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt AdjointModel (Fiber E) q
  have hTc := (e.mdifferentiableAt_section_iff (𝓡 4) T hq).mp hT
  have hSc := (e.mdifferentiableAt_section_iff (𝓡 4) S hq).mp hS
  have hb : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ)
      (fun x => ⟪(e ⟨x,T x⟩).2,(e ⟨x,S x⟩).2⟫_ℝ) q :=
    ((innerSL ℝ).mdifferentiableAt.comp q hTc).clm_apply hSc
  apply hb.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
  exact (continuousLinearEquivAt_inner E J q x hx (T x) (S x)).symm

variable (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

def nativeAdjointMetricDefect (q : ASDGeometry.Complement G)
    (v : TangentSpace (𝓡 4) q) (T S : Section E) : ℝ :=
  mvfderiv (𝓡 4) (fun x => ⟪T x,S x⟫_ℝ) q v -
    ⟪Dref.val T q v,S q⟫_ℝ - ⟪T q,Dref.val S q v⟫_ℝ

theorem nativeAdjointMetricDefect_symm (q : ASDGeometry.Complement G)
    (v : TangentSpace (𝓡 4) q) (T S : Section E) :
    nativeAdjointMetricDefect E J Aref Dref q v T S =
      nativeAdjointMetricDefect E J Aref Dref q v S T := by
  have hf : (fun x => ⟪T x,S x⟫_ℝ) = (fun x => ⟪S x,T x⟫_ℝ) := by
    funext x
    exact real_inner_comm _ _
  unfold nativeAdjointMetricDefect
  rw [hf,real_inner_comm (Dref.val T q v) (S q),
    real_inner_comm (T q) (Dref.val S q v)]
  ring

theorem nativeAdjointMetricDefect_tensorial_left
    (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) (S : Section E)
    (hS : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel))
        (fun x => (⟨x,S x⟩ : TotalSpace AdjointModel (Fiber E))) q) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    TensorialAt (𝓡 4) AdjointModel (fun T => nativeAdjointMetricDefect E J Aref Dref q v T S) q := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  refine { smul := ?_, add := ?_ }
  · intro phi T hphi hT
    have hf : (fun x => ⟪(phi • T) x,S x⟫_ℝ) =
        (fun x => phi x * ⟪T x,S x⟫_ℝ) := by
      funext x
      exact real_inner_smul_left _ _ _
    unfold nativeAdjointMetricDefect
    rw [hf,mvfderiv_fun_mul hphi (nativeAdjointInner_mdifferentiableAt E J T S q hT hS),
      Dref.val.isCovariantDerivativeOnUniv.leibniz hT hphi]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply,Pi.smul_apply',inner_add_left,
      real_inner_smul_left,real_inner_smul_right,smul_eq_mul]
    ring
  · intro T R hT hR
    have hf : (fun x => ⟪(T+R) x,S x⟫_ℝ) =
        (fun x => ⟪T x,S x⟫_ℝ + ⟪R x,S x⟫_ℝ) := by
      funext x
      exact inner_add_left _ _ _
    unfold nativeAdjointMetricDefect
    rw [hf,mvfderiv_fun_add (nativeAdjointInner_mdifferentiableAt E J T S q hT hS)
      (nativeAdjointInner_mdifferentiableAt E J R S q hR hS),
      Dref.val.isCovariantDerivativeOnUniv.add hT hR]
    simp only [ContinuousLinearMap.add_apply,Pi.add_apply,inner_add_left]
    ring

theorem nativeAdjointMetricDefect_tensorial_right
    (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) (T : Section E)
    (hT : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel))
        (fun x => (⟨x,T x⟩ : TotalSpace AdjointModel (Fiber E))) q) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    TensorialAt (𝓡 4) AdjointModel (fun S => nativeAdjointMetricDefect E J Aref Dref q v T S) q := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  refine { smul := ?_, add := ?_ }
  · intro phi S hphi hS
    rw [nativeAdjointMetricDefect_symm,
      (nativeAdjointMetricDefect_tensorial_left E J Aref Dref q v T hT).smul hphi hS,
      nativeAdjointMetricDefect_symm E J Aref Dref q v S T]
  · intro S R hS hR
    rw [nativeAdjointMetricDefect_symm,
      (nativeAdjointMetricDefect_tensorial_left E J Aref Dref q v T hT).add hS hR,
      nativeAdjointMetricDefect_symm E J Aref Dref q v S T,
      nativeAdjointMetricDefect_symm E J Aref Dref q v R T]

/-- The metric defect vanishes on the actual chart's constant sections;
their scalar inner product is constant on the actual open base set. -/
theorem nativeAdjointMetricDefect_on_frame (a q : ASDGeometry.Complement G) :
    letI := J.fiberBundle; letI := J.vectorBundle
    ∀ (hq : q ∈ (trivializationAt AdjointModel (Fiber E) a).baseSet)
      (v : TangentSpace (𝓡 4) q) (T S : AdjointModel),
      nativeAdjointMetricDefect E J Aref Dref q v
        (nativeAdjointFrameSection E J a T) (nativeAdjointFrameSection E J a S) = 0 := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hq v T S
  let e := trivializationAt AdjointModel (Fiber E) a
  let f := nativeAdjointFrameSection E J a
  have he : (fun x => ⟪f T x,f S x⟫_ℝ) =ᶠ[𝓝 q]
      (fun _ => ⟪T,S⟫_ℝ) := by
    filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
    have h := continuousLinearEquivAt_inner E J a x hx (f T x) (f S x)
    rw [nativeAdjointFrameSection_coordinate,nativeAdjointFrameSection_coordinate] at h
    exact h.symm
  have hh : HasMFDerivAt (𝓡 4) 𝓘(ℝ,ℝ) (fun x => ⟪f T x,f S x⟫_ℝ) q 0 := by
    simpa only [ContinuousLinearMap.comp_zero] using
      (hasMFDerivAt_const (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ)) ⟪T,S⟫_ℝ q).congr_of_eventuallyEq he
  have hzero : mvfderiv (𝓡 4) (fun x => ⟪f T x,f S x⟫_ℝ) q v = 0 := by
    simp only [mvfderiv,hh.mfderiv,ContinuousLinearMap.comp_zero,ContinuousLinearMap.zero_apply]
  have hk := nativeAdjointChartConnection_skew E J Aref Dref a q hq v T S
  simp only [nativeAdjointChartConnection_apply] at hk
  have hi1 := continuousLinearEquivAt_inner E J a q hq (Dref.val (f T) q v) (f S q)
  have hi2 := continuousLinearEquivAt_inner E J a q hq (f T q) (Dref.val (f S) q v)
  rw [nativeAdjointFrameSection_coordinate] at hi1 hi2
  rw [hi1,hi2] at hk
  change mvfderiv (𝓡 4) (fun x => ⟪f T x,f S x⟫_ℝ) q v -
    ⟪Dref.val (f T) q v,f S q⟫_ℝ - ⟪f T q,Dref.val (f S) q v⟫_ℝ = 0
  rw [hzero]
  linarith

/-- Full original Dref metric compatibility, now as a derived theorem.
Both arbitrary sections and their original native derivatives stay fixed. -/
theorem nativeAdjoint_metricCompatibility
    (T S : Section E) (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q)
    (hT : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel))
        (fun x => (⟨x,T x⟩ : TotalSpace AdjointModel (Fiber E))) q)
    (hS : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel))
        (fun x => (⟨x,S x⟩ : TotalSpace AdjointModel (Fiber E))) q) :
    mvfderiv (𝓡 4) (fun x => ⟪T x,S x⟫_ℝ) q v =
      ⟪Dref.val T q v,S q⟫_ℝ + ⟪T q,Dref.val S q v⟫_ℝ := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let e := trivializationAt AdjointModel (Fiber E) q
  have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt AdjointModel (Fiber E) q
  let U := e.continuousLinearEquivAt ℝ q hq
  let T' := nativeAdjointFrameSection E J q (U (T q))
  let S' := nativeAdjointFrameSection E J q (U (S q))
  have hf (R : AdjointModel) :=
    (((nativeAdjointFrameSection_contMDiffOn E J q R) q hq).contMDiffAt
      (e.open_baseSet.mem_nhds hq)).mdifferentiableAt (by simp)
  have heq := TensorialAt.pointwise₂
    (nativeAdjointMetricDefect_tensorial_left E J Aref Dref q v)
    (nativeAdjointMetricDefect_tensorial_right E J Aref Dref q v)
    hT (hf (U (T q))) hS (hf (U (S q)))
    (nativeAdjointFrameSection_value E J q q hq (T q)).symm
    (nativeAdjointFrameSection_value E J q q hq (S q)).symm
  have hz : nativeAdjointMetricDefect E J Aref Dref q v T S = 0 :=
    heq.trans (nativeAdjointMetricDefect_on_frame E J Aref Dref q q hq v (U (T q)) (U (S q)))
  unfold nativeAdjointMetricDefect at hz
  linarith

/-- Exact scalar energy derivative in the original fiber metric. -/
theorem nativeAdjoint_norm_sq_derivative
    (T : Section E) (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q)
    (hT : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel))
        (fun x => (⟨x,T x⟩ : TotalSpace AdjointModel (Fiber E))) q) :
    mvfderiv (𝓡 4) (fun x => ‖T x‖^2) q v = 2 * ⟪Dref.val T q v,T q⟫_ℝ := by
  have h := nativeAdjoint_metricCompatibility E J Aref Dref T T q v hT hT
  rw [real_inner_comm (Dref.val T q v) (T q)] at h
  simpa only [real_inner_self_eq_norm_sq,two_mul] using h

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
