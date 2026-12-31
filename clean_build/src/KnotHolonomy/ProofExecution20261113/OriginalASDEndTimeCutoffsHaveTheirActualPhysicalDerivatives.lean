import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalReducibleEndHasInfiniteTailAndUniqueScalarConstant

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1004:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f04cadac0e64_B1004_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

private theorem incoming_off_axis_point {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) :
    ∃ p : UnitS3, ∀ t : Completion.PositiveTime,
      ASDGeometry.openEndMap (d := disk) false (p,t) ∉ range (Completion.surfaceMap disk) := by
  let p : UnitS3 := ⟨PiLp.single 2 (2 : Fin 4) (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right]
    simp⟩
  refine ⟨p, fun t h => ?_⟩
  have hp : (p,t) ∈ Completion.innerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk) := h
  rw [G.innerOpenEnd_surface_preimage] at hp
  obtain ⟨z,hz⟩ := hp
  have h₂ := congrArg (fun w : UnitS3 => (w.val : EuclideanSpace ℝ (Fin 4)) 2) hz
  norm_num [p, unknotRepresentative, TauCeti.coe_unknot_apply, EuclideanSpace.single] at h₂

private theorem closed_original_ambient_tail {K : Representative} {disk : ImmersedDisk K}
    (e : Bool) (a : ℝ) (ha : 0 < a) :
    IsClosed (ASDGeometry.openEndMap (d := disk) e ''
      {z : UnitS3 × Completion.PositiveTime | a ≤ z.2.val}) := by
  let b : UnitS3 → Completion.AmbientBoundary disk :=
    if e then Completion.outerBoundary disk else Completion.innerBoundary disk
  have hb : IsCompact (range b) := by
    cases e
    · exact incomingBoundary_isCompact
    · apply isCompact_range
      exact ((globalOuterCollar_smooth disk).continuous.comp
        (continuous_id.prodMk continuous_const)).subtype_mk _
  let inc (z : UnitS3 × Completion.PositiveTime) := (b z.1, Completion.positiveTimeToEndTime z.2)
  have hmap : ASDGeometry.openEndMap (d := disk) e = Completion.ambientEnd disk ∘ inc := by
    cases e <;> rfl
  have himage : inc '' {z : UnitS3 × Completion.PositiveTime | a ≤ z.2.val} =
      range b ×ˢ {t : Completion.EndTime | a ≤ t.val} := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z.1,rfl⟩,hz⟩
    · rintro ⟨⟨z,hz⟩,ht⟩
      refine ⟨(z,⟨x.2.val,ha.trans_le ht⟩),ht,Prod.ext hz ?_⟩
      exact Subtype.ext rfl
  rw [hmap]
  change IsClosed ((fun z => Completion.ambientEnd disk (inc z)) ''
    {z : UnitS3 × Completion.PositiveTime | a ≤ z.2.val})
  rw [← Set.image_image (Completion.ambientEnd disk) inc _, himage]
  exact positiveEnd_isClosed_image _ _
    (hb.isClosed.prod (isClosed_le continuous_const continuous_subtype_val))
    (fun _ hp => ha.trans_le hp.2)

private theorem ambient_end_transition_profiles {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (p : UnitS3 × Completion.PositiveTime) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∃ Λ : Bool → ℝ → Completion.Ambient disk → ℝ,
      (∀ e a x, 0 ≤ Λ e a x ∧ Λ e a x ≤ 1) ∧
      ∀ e a, 0 < a →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (Λ e a) ∧
        (∀ (z : UnitS3 × Completion.PositiveTime),
          Λ e a (ASDGeometry.openEndMap (d := disk) e z) = Real.smoothTransition (z.2.val-a)) ∧
        tsupport (Λ e a) ⊆ (ASDGeometry.openEndMap (d := disk) e ''
          {z : UnitS3 × Completion.PositiveTime | a ≤ z.2.val}) := by
  let := G.ambientCharts
  let := G.ambientManifold
  classical
  choose E hValue hSource _ hSmooth using
    (fun e => original_actual_open_end_has_smooth_inverse_coordinates G e p)
  let Λ (e : Bool) (a : ℝ) := (E e).target.indicator
    (fun x => Real.smoothTransition (((E e).symm x).2.val-a))
  refine ⟨Λ, ?_, ?_⟩
  · intro e a x
    by_cases h : x ∈ (E e).target
    · simp only [Λ, indicator_of_mem h]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · simp only [Λ, indicator_of_notMem h]
      exact ⟨le_rfl,zero_le_one⟩
  · intro e a ha
    have hSrc (z : UnitS3 × Completion.PositiveTime) : z ∈ (E e).source := by
      rw [hSource e]
      exact mem_univ z
    have hRead (z : UnitS3 × Completion.PositiveTime) :
        Λ e a (ASDGeometry.openEndMap (d := disk) e z) = Real.smoothTransition (z.2.val-a) := by
      rw [← hValue e z]
      simp only [Λ, indicator_of_mem ((E e).map_source (hSrc z)), (E e).left_inv (hSrc z)]
    let tail := ASDGeometry.openEndMap (d := disk) e ''
      {z : UnitS3 × Completion.PositiveTime | a ≤ z.2.val}
    have hClosed : IsClosed tail := closed_original_ambient_tail e a ha
    have hZero (x : Completion.Ambient disk) (hx : x ∉ tail) : Λ e a x = 0 := by
      by_cases ht : x ∈ (E e).target
      · have hx' : ¬ a ≤ ((E e).symm x).2.val := by
          intro h
          exact hx ⟨(E e).symm x,h,(hValue e _).symm.trans ((E e).right_inv ht)⟩
        simp only [Λ, indicator_of_mem ht]
        exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_not_ge hx'))
      · exact indicator_of_notMem ht _
    refine ⟨?_, hRead, closure_minimal ?_ hClosed⟩
    · intro x
      by_cases ht : x ∈ (E e).target
      · have htime : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞
            (fun z : UnitS3 × Completion.PositiveTime => z.2.val) :=
          (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := Completion.positiveTimeOpen)).comp contMDiff_snd
        have harg := (htime.contMDiffAt.comp x (hSmooth e x ht)).sub (contMDiffAt_const (c := a))
        have hstep := Real.smoothTransition.contDiff.contMDiff.contMDiffAt.comp x harg
        apply hstep.congr_of_eventuallyEq
        have hnear : ∀ᶠ y in 𝓝 x, y ∈ (E e).target := (E e).open_target.mem_nhds ht
        exact hnear.mono fun y hy => indicator_of_mem hy _
      · have hxt : x ∉ tail := by
          rintro ⟨z,_,rfl⟩
          exact ht ((hValue e z) ▸ (E e).map_source (hSrc z))
        have hnear : ∀ᶠ y in 𝓝 x, y ∉ tail := hClosed.isOpen_compl.mem_nhds hxt
        exact contMDiffAt_const.congr_of_eventuallyEq (hnear.mono hZero)
    · intro x hx
      by_contra hn
      exact (mem_support.mp hx) (hZero x hn)

run_cmd recordBoundary "ACTUAL_AMBIENT_PROFILES_DECL_DONE"

private theorem cylinder_step_derivative (a : ℝ)
    (p : UnitS3 × Completion.PositiveTime) (v : TangentSpace Completion.ambientEndModel p) :
    mvfderiv Completion.ambientEndModel
        (fun z : UnitS3 × Completion.PositiveTime => Real.smoothTransition (z.2.val-a)) p v =
      deriv Real.smoothTransition (p.2.val-a) * v.2 := by
  have ht := (original_open_real_inclusion_has_native_derivative Completion.positiveTimeOpen p.2).comp p
    (hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ)) p)
  have hSmooth : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hDiff : Differentiable ℝ Real.smoothTransition := hSmooth.differentiable (by simp)
  have hstep := ((hDiff (p.2.val-a)).hasDerivAt).comp p.2.val ((hasDerivAt_id p.2.val).sub_const a)
  have hd := (hstep.hasFDerivAt.hasMFDerivAt.comp p ht).mfderiv
  have he := congrArg (fun L => NormedSpace.fromTangentSpace (𝕜 := ℝ)
    (Real.smoothTransition (p.2.val-a)) (L v)) hd
  change _ = v.2 * (deriv Real.smoothTransition (p.2.val-a) * 1) at he
  exact he.trans (by ring)

private theorem physical_step_derivative {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (φ : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ∀ (e : Bool) (a : ℝ),
    (∀ (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),
      φ (ASDGeometry.endPoint G e z hz) = Real.smoothTransition (z.2.val-a)) →
    ∀ (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) e p ∉ range (Completion.surfaceMap disk))
      (v : TangentSpace Completion.ambientEndModel p),
      mvfderiv (𝓡 4) φ (ASDGeometry.endPoint G e p hp) (ASDGeometry.endVector G e p hp v) =
      deriv Real.smoothTransition (p.2.val-a) * v.2 := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro φ hφ e a hValue p hp v
  obtain ⟨U,f,hU,hpU,hval,hf,hdf⟩ := original_actual_end_has_same_complement_smooth_local_map G e p hp
  have hgerm : φ ∘ f =ᶠ[𝓝 p] fun z : UnitS3 × Completion.PositiveTime =>
      Real.smoothTransition (z.2.val-a) := by
    have hnear : ∀ᶠ z in 𝓝 p, z ∈ U := hU.mem_nhds hpU
    filter_upwards [hnear] with z hz
    have hpz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk) := by
      rw [← hval z hz]
      exact (f z).property
    have hpoint : f z = ASDGeometry.endPoint G e z hpz := Subtype.ext (hval z hz)
    change φ (f z) = _
    rw [hpoint]
    exact hValue z hpz
  have hpoint : f p = ASDGeometry.endPoint G e p hp := Subtype.ext (hval p hpU)
  have hchain := mvfderiv_comp_apply p (hφ.contMDiffAt.mdifferentiableAt (by simp))
    ((hf p hpU).mdifferentiableAt (by simp)) v
  have hder := DFunLike.congr_fun (original_cylinder_mvfderiv_eq_of_scalar_germ hgerm) v
  have htransport := congrArg (fun q : ASDGeometry.Complement G =>
      mvfderiv (𝓡 4) φ q (show Model 4 from ASDGeometry.endVector G e p hp v)) hpoint
  calc
    _ = mvfderiv (𝓡 4) φ (f p) (ASDGeometry.endVector G e p hp v) := htransport.symm
    _ = mvfderiv Completion.ambientEndModel (φ ∘ f) p v := by
      simpa only [hdf v] using hchain.symm
    _ = mvfderiv Completion.ambientEndModel
        (fun z : UnitS3 × Completion.PositiveTime => Real.smoothTransition (z.2.val-a)) p v := hder
    _ = _ := cylinder_step_derivative a p v

private theorem scalar_mvfderiv_zero_of_germ {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] (φ : M → ℝ) (q : M)
    (h : φ =ᶠ[𝓝 q] fun _ => (0 : ℝ)) : mvfderiv (𝓡 4) φ q = 0 := by
  have he := h.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ))
  have hv : mvfderiv (𝓡 4) φ q = mvfderiv (𝓡 4) (fun _ : M => (0 : ℝ)) q := by
    ext u
    exact DFunLike.congr_fun he u
  exact hv.trans (mvfderiv_const 0)

run_cmd recordBoundary "ACTUAL_END_DERIVATIVES_DECL_DONE"

private theorem cartan_cutoff_jet {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))
      (region : Set (ASDGeometry.Complement G)) (φ : ASDGeometry.Complement G → ℝ),
      IsOpen region → ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → tsupport φ ⊆ region →
      ∀ ζ : ASDAdjoint.CovariantTensor E 0,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) region →
      (∀ q ∈ region, ∀ i : Fin 4,
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D ζ 1 q
          ![CovariantSobolev.tangentFrame q i] = 0) →
      let T : ASDAdjoint.CovariantTensor E 0 := fun q => φ q • ζ q;
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T ∧
      (∀ q ∉ region, ∀ᶠ x in 𝓝 q, T x = 0) ∧
      ∀ q : ASDGeometry.Complement G, ∀ v : TangentSpace (𝓡 4) q,
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D T 1 q ![v] = mvfderiv (𝓡 4) φ q v • ζ q 0 := by
  let := G.ambientCharts
  let := G.ambientManifold
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro g D region φ hOpen hφ hSupp ζ hζ hPar T
  have hSmooth : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T :=
    cutoff_zero_tensor_smooth region hOpen φ hφ hSupp ζ hζ
  have hCutGerm (q : ASDGeometry.Complement G) (hq : q ∉ region) : φ =ᶠ[𝓝 q] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun hm => hq (hSupp hm))
  have hGerm (q : ASDGeometry.Complement G) (hq : q ∉ region) : ∀ᶠ x in 𝓝 q, T x = 0 := by
    filter_upwards [hCutGerm q hq] with x hx
    apply ContinuousMultilinearMap.ext
    intro v
    change φ x • ζ x v = (0 : ASDAdjoint.Fiber E x)
    rw [show φ x = 0 from hx]
    exact zero_smul ℝ _
  refine ⟨hSmooth, hGerm, ?_⟩
  have hJet (B : ASDAdjoint.CovariantTensor E 0) (q : ASDGeometry.Complement G)
      (v : TangentSpace (𝓡 4) q) :
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D B 1 q ![v] = D (fun x => B x 0) q v := by
    have he : (![v] : Fin 1 → TangentSpace (𝓡 4) q) = fun _ => v := by
      funext i
      have hi := Fin.eq_zero i
      subst i
      rfl
    rw [he]
    exact original_adjoint_scalar_first_native_jet_value E J g D B q v
  intro q v
  rw [hJet]
  by_cases hq : q ∈ region
  · have hζAt := ((hζ q hq).contMDiffAt (hOpen.mem_nhds hq)).mdifferentiableAt (by simp)
    have hφAt := (hφ q).mdifferentiableAt (by simp)
    have hD := D.isCovariantDerivativeOnUniv.leibniz (σ := fun x => ζ x 0) (g := φ) hζAt hφAt
    let basis := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
      (CovariantSobolev.tangentCoordinates q).symm.toLinearEquiv
    have hD0 : (D (fun x => ζ x 0) q).toLinearMap = 0 := by
      apply basis.ext
      intro i
      change D (fun x => ζ x 0) q (CovariantSobolev.tangentFrame q i) = 0
      exact (hJet ζ q (CovariantSobolev.tangentFrame q i)).symm.trans (hPar q hq i)
    have hv := DFunLike.congr_fun hD v
    change D (fun x => T x 0) q v = _ at hv
    rw [hv]
    have hv0 : D (fun x => ζ x 0) q v = 0 := DFunLike.congr_fun hD0 v
    change φ q • D (fun x => ζ x 0) q v + (mvfderiv (𝓡 4) φ q v) • ζ q 0 = _
    rw [hv0, smul_zero, zero_add]
  · have h0 : ∀ᶠ x in 𝓝 q, T x 0 = (0 : ASDAdjoint.Section E) x :=
      (hGerm q hq).mono fun x hx => by rw [hx]; rfl
    have hTAt := (original_smooth_scalar_tensor_has_smooth_native_section E J T hSmooth q).mdifferentiableAt (by simp)
    have hZeroAt : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
        (fun x => (⟨x, (0 : ASDAdjoint.Section E) x⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q :=
      mdifferentiableAt_zeroSection ℝ (ASDAdjoint.Fiber E)
    have hDiffer : D (fun x => T x 0) q = D 0 q :=
      D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hTAt hZeroAt univ_mem h0
    rw [hDiffer, D.isCovariantDerivativeOnUniv.zero, scalar_mvfderiv_zero_of_germ φ q (hCutGerm q hq)]
    simp

run_cmd recordBoundary "ORIGINAL_CARTAN_JET_DECL_DONE"

theorem both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column :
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
  let ab := Completion.Ambient disk;
  let cyl := UnitS3 × Completion.PositiveTime;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  let φstep := Real.smoothTransition;
  let d := fun (u : P → ℝ) (q : P) => mvfderiv (𝓡 4) u q;
  let off := fun e z => endMap e z ∉ Set.range (Completion.surfaceMap disk);
  S.GeometryConditions →
  ∀ (region : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
      (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∃ Λ : Bool → ℝ → ab → ℝ,
      (∃ p₀ : UnitS3, ∀ t : Completion.PositiveTime, off false (p₀,t)) ∧
      (∀ e a, 1 < a →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (Λ e a) ∧
        (∀ (z : cyl), Λ e a (endMap e z) = φstep (z.2.val-a)) ∧
        tsupport (Λ e a) ⊆ (endMap e '' {z : cyl | a ≤ z.2.val})) ∧
      let cut := fun e a (q : P) => Λ e a q.val;
      let χ := fun (n : ℕ) (q : P) => 1 - cut false (3+(n : ℝ)) q - cut true (3+(n : ℝ)) q;
      (∀ e a, 1 < a →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (cut e a) ∧ tsupport (cut e a) ⊆ region e ∧
        (∀ q, 0 ≤ cut e a q ∧ cut e a q ≤ 1) ∧
        (∀ q ∈ region e, r e q ≤ a → cut e a q = 0) ∧
        (∀ q ∈ region e, a+1 ≤ r e q → cut e a q = 1) ∧
        ∀ (z : cyl) (hz : off e z), 1 < z.2.val →
          ∀ v : TangentSpace Completion.ambientEndModel z,
            d (cut e a) (ASDGeometry.endPoint G e z hz) (ASDGeometry.endVector G e z hz v) =
              deriv φstep (z.2.val-a) * v.2) ∧
      (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ n) ∧
        (∀ q, 0 ≤ χ n q ∧ χ n q ≤ 1) ∧
        (∀ e q, q ∈ region e → r e q ≤ 3+(n : ℝ) → χ n q = 1) ∧
        (∀ e q, q ∈ region e → 4+(n : ℝ) ≤ r e q → χ n q = 0) ∧
        (∀ q, (∀ e, ¬ (q ∈ region e ∧ r e q ∈ Set.Icc (3+(n : ℝ)) (4+(n : ℝ)))) →
          d (χ n) q = 0)) ∧
      (∀ q, ∀ᶠ n in atTop, χ n =ᶠ[𝓝 q] (fun _ => 1)) ∧
      (∃ B > (0 : ℝ), ∀ n q (v : TangentSpace (𝓡 4) q),
        g.tensor q v v = 1 → |d (χ n) q v| ≤ B) ∧
      ∀ ζ : ASDAdjoint.CovariantTensor S.bundle 0,
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
          (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) (region false) →
        (∀ q ∈ region false, ∀ i : Fin 4,
          CovariantSobolev.jetAt ad g S.nativeAdjoint.val ζ 1 q
            ![CovariantSobolev.tangentFrame q i] = 0) →
        let cR := fun q : P => cut false 2 q • ζ q;
        CovariantSobolev.SmoothTensor ad cR ∧
        (∀ q ∉ region false, ∀ᶠ x in 𝓝 q, cR x = 0) ∧
        (∀ q ∈ region false, 3 ≤ r false q → cR q = ζ q) ∧
        ∀ q : P, ∀ v : TangentSpace (𝓡 4) q,
          CovariantSobolev.jetAt ad g S.nativeAdjoint.val cR 1 q ![v] =
            d (cut false 2) q v • ζ q 0 := by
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
  let : MeasurableSpace P := borel P
  intro ab cyl endMap g ad φstep d off hGeom region r hOpen hDisj hRegion hTime
  obtain ⟨p₀, hp₀⟩ := incoming_off_axis_point G
  let z₀ : cyl := (p₀, ⟨2, by change (0 : ℝ) < 2; norm_num⟩)
  obtain ⟨Λ, hΛBounds, hΛ⟩ := ambient_end_transition_profiles G z₀
  refine ⟨Λ, ⟨p₀, hp₀⟩, fun e a ha => hΛ e a (zero_lt_one.trans ha), ?_⟩
  intro cut χ
  have cutValue (e : Bool) (a : ℝ) (ha : 1 < a) (z : cyl) (hz : off e z) :
      cut e a (ASDGeometry.endPoint G e z hz) = φstep (z.2.val-a) :=
    (hΛ e a (zero_lt_one.trans ha)).2.1 z
  have cutSmooth (e : Bool) (a : ℝ) (ha : 1 < a) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (cut e a) :=
    (hΛ e a (zero_lt_one.trans ha)).1.comp
      (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  have tailRead (e : Bool) (a : ℝ) (ha : 1 < a) (q : P)
      (hq : q ∈ tsupport (cut e a)) : q ∈ region e ∧ a ≤ r e q := by
    have hi : q.val ∈ tsupport (Λ e a) :=
      tsupport_comp_subset_preimage (f := (Subtype.val : P → ab)) (Λ e a) continuous_subtype_val hq
    obtain ⟨z,hz,he⟩ := (hΛ e a (zero_lt_one.trans ha)).2.2 hi
    have hOff : off e z := by
      change ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)
      rw [he]
      exact q.property
    have ht : 1 < z.2.val := ha.trans_le hz
    have hEq : ASDGeometry.endPoint G e z hOff = q := Subtype.ext he
    refine ⟨(hRegion e q).mpr ⟨z,hOff,ht,hEq⟩, ?_⟩
    rw [← hEq, hTime e z hOff ht]
    exact hz
  have cutSupport (e : Bool) (a : ℝ) (ha : 1 < a) : tsupport (cut e a) ⊆ region e :=
    fun _ hq => (tailRead e a ha _ hq).1
  have cutGerm (e : Bool) (a : ℝ) (ha : 1 < a) (q : P) (hq : q ∉ region e) : cut e a =ᶠ[𝓝 q] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun hs => hq (cutSupport e a ha hs))
  have cutOutside (e : Bool) (a : ℝ) (ha : 1 < a) (q : P) (hq : q ∉ region e) : cut e a q = 0 :=
    notMem_support.mp (fun hs => hq (cutSupport e a ha (subset_tsupport _ hs)))
  have cutZero (e : Bool) (a : ℝ) (ha : 1 < a) (q : P) (hq : q ∈ region e) (ht : r e q ≤ a) :
      cut e a q = 0 := by
    obtain ⟨z,hz,htz,rfl⟩ := (hRegion e q).mp hq
    rw [hTime e z hz htz] at ht
    rw [cutValue e a ha z hz]
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)
  have cutOne (e : Bool) (a : ℝ) (ha : 1 < a) (q : P) (hq : q ∈ region e) (ht : a+1 ≤ r e q) :
      cut e a q = 1 := by
    obtain ⟨z,hz,htz,rfl⟩ := (hRegion e q).mp hq
    rw [hTime e z hz htz] at ht
    rw [cutValue e a ha z hz]
    exact Real.smoothTransition.one_of_one_le (by linarith)
  have cutD (e : Bool) (a : ℝ) (ha : 1 < a) (z : cyl) (hz : off e z)
      (v : TangentSpace Completion.ambientEndModel z) :
      d (cut e a) (ASDGeometry.endPoint G e z hz) (ASDGeometry.endVector G e z hz v) =
        deriv φstep (z.2.val-a) * v.2 :=
    physical_step_derivative G (cut e a) (cutSmooth e a ha) e a (cutValue e a ha) z hz v
  let a (n : ℕ) : ℝ := 3+(n:ℝ)
  have ha (n : ℕ) : 1 < a n := by
    dsimp [a]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hstep : KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay.tailCutoff 0 = φstep := by
    funext t
    simp [KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay.tailCutoff, φstep]
  have hStepSupport : tsupport (deriv φstep) ⊆ Icc (0 : ℝ) 1 := by
    simpa only [hstep, zero_add] using
      KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay.tailCutoff_deriv_tsupport 0
  obtain ⟨B,hB,hStepBound⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay.tailCutoff_deriv_bounded 0
  rw [hstep] at hStepBound
  have hχD (n : ℕ) (q : P) (v : TangentSpace (𝓡 4) q) :
      d (χ n) q v = -(d (cut false (a n)) q v) - d (cut true (a n)) q v := by
    have hf := (cutSmooth false (a n) (ha n) q).mdifferentiableAt (by simp)
    have ht := (cutSmooth true (a n) (ha n) q).mdifferentiableAt (by simp)
    have hc : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) (fun _ : P => (1 : ℝ)) q :=
      mdifferentiableAt_const
    change mvfderiv (𝓡 4) (((fun _ : P => (1 : ℝ)) - cut false (a n)) - cut true (a n)) q v = _
    rw [mvfderiv_sub (hc.sub hf) ht, mvfderiv_sub hc hf, mvfderiv_const]
    change (0 : ℝ) - d (cut false (a n)) q v - d (cut true (a n)) q v = _
    rw [zero_sub]
  have cutDZero (e : Bool) (n : ℕ) (q : P) (v : TangentSpace (𝓡 4) q)
      (h : ¬ (q ∈ region e ∧ r e q ∈ Icc (a n) (a n+1))) : d (cut e (a n)) q v = 0 := by
    by_cases hq : q ∈ region e
    · obtain ⟨z,hz,ht,rfl⟩ := (hRegion e q).mp hq
      obtain ⟨L,hL⟩ := original_actual_endVector_is_continuous_linear_equivalence G e z hz
      have hv : ASDGeometry.endVector G e z hz (L.symm v) = v :=
        (hL _).symm.trans (L.apply_symm_apply v)
      rw [← hv, cutD e (a n) (ha n)]
      have hc : deriv φstep (z.2.val-a n) = 0 := by
        apply notMem_support.mp
        intro hs
        have hc := hStepSupport (subset_tsupport _ hs)
        apply h
        refine ⟨hq, ?_⟩
        rw [hTime e z hz ht]
        exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
      rw [hc, zero_mul]
    · have hz := scalar_mvfderiv_zero_of_germ (cut e (a n)) q (cutGerm e (a n) (ha n) q hq)
      exact DFunLike.congr_fun hz v
  refine ⟨fun e a ha => ⟨cutSmooth e a ha, cutSupport e a ha,
    fun q => hΛBounds e a q.val, cutZero e a ha, cutOne e a ha,
    fun z hz _ v => cutD e a ha z hz v⟩, ?_, ?_, ?_, ?_⟩
  · intro n
    have hf := cutSmooth false (a n) (ha n)
    have ht := cutSmooth true (a n) (ha n)
    refine ⟨(contMDiff_const.sub hf).sub ht, ?_, ?_, ?_, ?_⟩
    · intro q
      have hb₁ := hΛBounds false (a n) q.val
      have hb₂ := hΛBounds true (a n) q.val
      change 0 ≤ 1-cut false (a n) q-cut true (a n) q ∧
        1-cut false (a n) q-cut true (a n) q ≤ 1
      change 0 ≤ cut false (a n) q ∧ cut false (a n) q ≤ 1 at hb₁
      change 0 ≤ cut true (a n) q ∧ cut true (a n) q ≤ 1 at hb₂
      by_cases hq : q ∈ region false
      · have hz := cutOutside true (a n) (ha n) q (Set.disjoint_left.mp hDisj hq)
        constructor <;> linarith [hb₁.1, hb₁.2]
      · have hz := cutOutside false (a n) (ha n) q hq
        constructor <;> linarith [hb₂.1, hb₂.2]
    · intro e q hq htime
      change 1-cut false (a n) q-cut true (a n) q = 1
      cases e
      · rw [cutZero false (a n) (ha n) q hq htime,
          cutOutside true (a n) (ha n) q (Set.disjoint_left.mp hDisj hq)]
        norm_num
      · rw [cutZero true (a n) (ha n) q hq htime,
          cutOutside false (a n) (ha n) q (Set.disjoint_left.mp hDisj.symm hq)]
        norm_num
    · intro e q hq htime
      have htime' : a n+1 ≤ r e q := by dsimp [a]; linarith
      change 1-cut false (a n) q-cut true (a n) q = 0
      cases e
      · rw [cutOne false (a n) (ha n) q hq htime',
          cutOutside true (a n) (ha n) q (Set.disjoint_left.mp hDisj hq)]
        norm_num
      · rw [cutOne true (a n) (ha n) q hq htime',
          cutOutside false (a n) (ha n) q (Set.disjoint_left.mp hDisj.symm hq)]
        norm_num
    · intro q hq
      apply ContinuousLinearMap.ext
      intro v
      have hf' : ¬ (q ∈ region false ∧ r false q ∈ Icc (a n) (a n+1)) := by
        simpa only [a, show ∀ t : ℝ, 3+t+1 = 4+t from fun t => by ring] using hq false
      have ht' : ¬ (q ∈ region true ∧ r true q ∈ Icc (a n) (a n+1)) := by
        simpa only [a, show ∀ t : ℝ, 3+t+1 = 4+t from fun t => by ring] using hq true
      rw [hχD, cutDZero false n q v hf', cutDZero true n q v ht']
      simp
  · intro q
    obtain ⟨N,hN⟩ := exists_nat_gt (max (r false q) (r true q))
    have hLarge : ∀ᶠ n in atTop, r false q < a n ∧ r true q < a n := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hf := (le_max_left (r false q) (r true q)).trans_lt hN
      have ht := (le_max_right (r false q) (r true q)).trans_lt hN
      dsimp [a]
      constructor <;> linarith
    filter_upwards [hLarge] with n hn
    have he₀ : cut false (a n) =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp
      (fun hs => (not_le.mpr hn.1) (tailRead false (a n) (ha n) q hs).2)
    have he₁ : cut true (a n) =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp
      (fun hs => (not_le.mpr hn.2) (tailRead true (a n) (ha n) q hs).2)
    filter_upwards [he₀, he₁] with x hz₀ hz₁
    change 1-cut false (a n) x-cut true (a n) x = 1
    rw [show cut false (a n) x = 0 from hz₀, show cut true (a n) x = 0 from hz₁]
    norm_num
  · have cutBound (e : Bool) (n : ℕ) (q : P) (v : TangentSpace (𝓡 4) q)
        (hv : g.tensor q v v = 1) : |d (cut e (a n)) q v| ≤ B := by
      by_cases hq : q ∈ region e
      · obtain ⟨z,hz,ht,rfl⟩ := (hRegion e q).mp hq
        obtain ⟨u,hu,huTime⟩ := original_actual_end_native_unit_vector_has_unit_time_lift
          G ν S.metricData hGeom.metric e z ht hz v (le_of_eq hv)
        rw [← hu, cutD e (a n) (ha n), abs_mul]
        exact (mul_le_mul_of_nonneg_left huTime (abs_nonneg _)).trans
          (by simpa only [mul_one] using hStepBound (z.2.val-a n))
      · rw [cutDZero e n q v (fun h => hq h.1), abs_zero]
        exact hB.le
    refine ⟨B+B, add_pos hB hB, ?_⟩
    intro n q v hv
    rw [hχD]
    exact (abs_sub _ _).trans (by rw [abs_neg]; exact add_le_add (cutBound false n q v hv) (cutBound true n q v hv))
  · intro ζ hζ hPar cR
    obtain ⟨hs, hg, hd⟩ := cartan_cutoff_jet S.bundle S.adjoint g S.nativeAdjoint.val
      (region false) (cut false 2) (hOpen false) (cutSmooth false 2 (by norm_num))
      (cutSupport false 2 (by norm_num)) ζ hζ hPar
    refine ⟨hs, hg, ?_, hd⟩
    intro q hq htime
    have he := cutOne false 2 (by norm_num) q hq (by norm_num; exact htime)
    apply ContinuousMultilinearMap.ext
    intro v
    change cut false 2 q • ζ q v = ζ q v
    rw [he, one_smul]

run_cmd recordBoundary "ORIGINAL_TWO_END_CUTOFF_AND_JET_DECL_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
