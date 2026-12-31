import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarHasItsLiteralTimeDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarSpatialJetHasItsActualBoundaryConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDBothActualEndsHaveInfiniteVolumeTails

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactEndCoreSuppliesActualTimeJetEnvelopes

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1085:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_deb41ca1cfc2_B1085_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem joint_time_derivative_smooth
    {B C : Type} [TopologicalSpace B] [ChartedSpace (Model 3) B] [IsManifold (𝓡 3) ∞ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {f : B × ℝ → C}
    (hf : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞ f {z | 1 < z.2}) :
    ContMDiffOn ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞
      (fun z : B × ℝ => deriv (fun t => f (z.1,t)) z.2) {z | 1 < z.2} := by
  intro x hx
  have hOpen : IsOpen {z : B × ℝ | 1 < z.2} := isOpen_lt continuous_const continuous_snd
  have hfAt := (hf x hx).contMDiffAt (hOpen.mem_nhds hx)
  let I := (𝓡 3).prod 𝓘(ℝ,ℝ)
  have hMove : ContMDiff (I.prod 𝓘(ℝ,ℝ)) I ∞
      (fun p : (B × ℝ) × ℝ => (p.1.1,p.2)) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  let family := fun (z : B × ℝ) (t : ℝ) => f (z.1,t)
  have hParam : ContMDiffAt (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞ (Function.uncurry family) (x,x.2) :=
    hfAt.comp (x,x.2) hMove.contMDiffAt
  have hDeriv := ContMDiffAt.mfderiv_apply (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,C))
    (J := I) (J' := I) (m := ∞) family Prod.snd id (fun _ => (1 : ℝ))
    hParam contMDiffAt_snd contMDiffAt_id contMDiffAt_const (by simp)
  rw [inTangentCoordinates_model_space] at hDeriv
  have hd : ContMDiffAt I 𝓘(ℝ,C) ∞
      (fun y : B × ℝ => mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,C) (family y) y.2 1) x := hDeriv
  have hRead : (fun y : B × ℝ => mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,C) (family y) y.2 1) =
      (fun y : B × ℝ => deriv (fun t => f (y.1,t)) y.2) := by
    funext y
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hRead] at hd
  exact hd.contMDiffWithinAt

private def selectedEndTime (fallback : Completion.PositiveTime) (t : ℝ) : Completion.PositiveTime :=
  if ht : 0 < t then ⟨t,ht⟩ else fallback

private theorem selectedEndTime_smooth (fallback : Completion.PositiveTime) {t : ℝ} (ht : 0 < t) :
    ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (selectedEndTime fallback) t := by
  have hg : (Subtype.val ∘ selectedEndTime fallback : ℝ → ℝ) =ᶠ[𝓝 t] id := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    change 0 < r at hr
    change (selectedEndTime fallback r).val = r
    rw [show selectedEndTime fallback r = ⟨r,hr⟩ from dite_eq_left hr]
  exact (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen (selectedEndTime fallback) t).mp
    (contMDiffAt_id.congr_of_eventuallyEq hg)

private theorem actual_boundary_input_off {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool)
    (y : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e))
    (t : Completion.PositiveTime) :
    ASDGeometry.openEndMap (d := disk) e (y.val,t) ∉ range (Completion.surfaceMap disk) := by
  cases e
  · change (y.val,t) ∉ Completion.innerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk)
    rw [G.innerOpenEnd_surface_preimage]
    exact y.property
  · change (y.val,t) ∉ Completion.outerOpenEnd disk ⁻¹' range (Completion.surfaceMap disk)
    rw [G.outerOpenEnd_surface_preimage]
    exact y.property

private def nativeColorProjection : (SU2Model →L[ℝ] SU2Model) →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
  AdjointModelIdentification.modelIdentification.val.toLinearIsometry.toContinuousLinearMap.comp
    originalModelAdjointCoefficientRetraction

private theorem deriv_zero_on_the_same_open_tail {C : Type} [NormedAddCommGroup C]
    [NormedSpace ℝ C] {f : ℝ → C} (hf : ∀ t > 1, f t = 0) :
    ∀ t > 1, deriv f t = 0 := by
  intro t ht
  have hg : f =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact hf r hr
  exact hg.deriv_eq.trans (deriv_const _ _)

run_cmd recordBoundary "ACTUAL_JOINT_TIME_DIFFERENTIATION_AND_OFF_AXIS_INPUT"

private theorem native_color_zero_at_end_point
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (e : Bool) (σ : ASDAdjoint.Section E)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := disk) e p ∉ range (Completion.surfaceMap disk))
    (h : σ (ASDGeometry.endPoint G e p hp) = 0) :
    nativeColorProjection (originalActualAdjointEndSection E e σ p) = 0 := by
  rw [← original_actual_end_adjoint_coefficient_recovers_endSection E e σ p hp, h,
    ← original_actual_adjoint_end_coefficient_linear_full_value, map_zero, map_zero, map_zero]

private theorem compact_projected_cylinder_support
    {B Time P : Type} [TopologicalSpace B] [TopologicalSpace Time] [TopologicalSpace P]
    {U K : Set P} (cyl : B × Time ≃ₜ U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ L : Set B, IsCompact L ∧ ∀ p : B × Time, (cyl p).val ∈ K → p.1 ∈ L := by
  let A := (Subtype.val : U → P) ⁻¹' K
  have ha : IsCompact A := by
    apply Topology.IsInducing.subtypeVal.isCompact_preimage' hK
    intro p hp
    exact ⟨⟨p,hKU hp⟩,rfl⟩
  let Bc := cyl ⁻¹' A
  have hb : IsCompact Bc := cyl.isCompact_preimage.mpr ha
  exact ⟨Prod.fst '' Bc, hb.image continuous_fst, fun p hp => ⟨p,hp,rfl⟩⟩

private theorem compact_profile_envelope
    {B C A : Type*} [TopologicalSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
    [NormedAddCommGroup C] {μ : Measure B} [IsFiniteMeasure μ]
    {L : Set B} (hL : IsCompact L) (a b : ℝ) (F G : A)
    (f₀ f₁ f₂ : A → B × ℝ → C)
    (hcont : ∀ T ∈ ({F,G} : Set A),
      ContinuousOn (f₀ T) (L ×ˢ Set.Icc a b) ∧
      ContinuousOn (f₁ T) (L ×ˢ Set.Icc a b) ∧
      ContinuousOn (f₂ T) (L ×ˢ Set.Icc a b))
    (hzero : ∀ T ∈ ({F,G} : Set A), ∀ y ∉ L, ∀ t ∈ Set.Ioo a b,
      f₀ T (y,t) = 0 ∧ f₁ T (y,t) = 0 ∧ f₂ T (y,t) = 0) :
    ∃ m : B → ℝ, MemLp m 2 μ ∧
      ∀ᵐ y ∂μ, ∀ t ∈ Set.Ioo a b, ∀ T ∈ ({F,G} : Set A),
        ‖f₀ T (y,t)‖ ≤ m y ∧ ‖f₁ T (y,t)‖ ≤ m y ∧ ‖f₂ T (y,t)‖ ≤ m y := by
  let box := L ×ˢ Set.Icc a b
  have hBox : IsCompact box := hL.prod isCompact_Icc
  let sumNorms := fun (T : A) (z : B × ℝ) => ‖f₀ T z‖ + ‖f₁ T z‖ + ‖f₂ T z‖
  have hFMem : F ∈ ({F,G} : Set A) := Set.mem_insert F _
  have hGMem : G ∈ ({F,G} : Set A) := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hSumCont (T : A) (hT : T ∈ ({F,G} : Set A)) : ContinuousOn (sumNorms T) box := by
    obtain ⟨h0,h1,h2⟩ := hcont T hT
    exact (h0.norm.add h1.norm).add h2.norm
  have hSumNonneg (T : A) (z : B × ℝ) : 0 ≤ sumNorms T z :=
    add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  let both := fun z : B × ℝ => sumNorms F z + sumNorms G z
  have hBothCont : ContinuousOn both box := (hSumCont F hFMem).add (hSumCont G hGMem)
  obtain ⟨Amax,hA⟩ := hBox.bddAbove_image hBothCont
  let M := max 0 Amax
  let m := L.indicator (fun _ : B => M)
  have hm : MemLp m 2 μ :=
    (memLp_indicator_iff_restrict hL.isClosed.measurableSet).mpr (memLp_const M)
  refine ⟨m,hm,Eventually.of_forall ?_⟩
  intro y t ht T hT
  by_cases hy : y ∈ L
  · have hzt : (y,t) ∈ box := ⟨hy, ht.1.le, ht.2.le⟩
    have hA' : both (y,t) ≤ M := (hA ⟨(y,t),hzt,rfl⟩).trans (le_max_right 0 Amax)
    have hCases : T = F ∨ T = G := by
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hT
    have hBound : sumNorms T (y,t) ≤ M := by
      rcases hCases with rfl | rfl
      · exact (le_add_of_nonneg_right (hSumNonneg G (y,t))).trans hA'
      · exact (le_add_of_nonneg_left (hSumNonneg F (y,t))).trans hA'
    rw [show m y = M from indicator_of_mem hy _]
    change ‖f₀ T (y,t)‖ + ‖f₁ T (y,t)‖ + ‖f₂ T (y,t)‖ ≤ M at hBound
    have h0 := norm_nonneg (f₀ T (y,t))
    have h1 := norm_nonneg (f₁ T (y,t))
    have h2 := norm_nonneg (f₂ T (y,t))
    exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨h0,h1,h2⟩ := hzero T hT y hy t ht
    simp only [m, indicator_of_notMem hy, h0, h1, h2, norm_zero, le_refl, and_self]

private theorem compact_time_slice
    {B C : Type*} [TopologicalSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
    [NormedAddCommGroup C] [SecondCountableTopology C] {μ : Measure B}
    {L : Set B} (hL : IsCompact L) {f : B × ℝ → C}
    (hf : ContinuousOn f {z | 1 < z.2}) (t : ℝ) (ht : 1 < t)
    (hZero : ∀ y ∉ L, f (y,t) = 0) :
    tsupport (fun y : B => f (y,t)) ⊆ L ∧ AEStronglyMeasurable (fun y : B => f (y,t)) μ := by
  constructor
  · apply closure_minimal _ hL.isClosed
    intro y hy
    by_contra hn
    exact hy (hZero y hn)
  · exact (hf.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ht)).aestronglyMeasurable

run_cmd recordBoundary "ACTUAL_COMPACT_SUPPORT_SLICE_AND_ENVELOPE_HELPERS"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem same_actual_compact_end_core_has_a_common_time_jet_envelope :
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
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      (∀ e, Measurable (readTime e)) →
      let E := S.bundle;
      let ad := ASDAdjoint.AdjointModel;
      let C := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
      let idColor := AdjointModelIdentification.modelIdentification.val;
      let Tensor₀ := ASDAdjoint.CovariantTensor E 0;
      ∀ (e : Bool),
        let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
        let μ := baseVol e;
        ∀ (fallback : Completion.PositiveTime) (F G₀ : Tensor₀),
          CovariantSobolev.SmoothTensor ad F → CovariantSobolev.SmoothTensor ad G₀ →
          (∀ T ∈ ({F,G₀} : Set Tensor₀),
            IsCompact (closure {q : P | T q 0 ≠ 0}) ∧
            closure {q : P | T q 0 ≠ 0} ⊆ region e) →
          let coeff := fun (T : Tensor₀) (y : B) (t : ℝ) => (idColor
            (OriginalASDDataToCoulombQuotient.originalModelAdjointCoefficientRetraction
              ((OriginalASDDataToCoulombQuotient.originalActualAdjointEndSection E e
                (fun q => T q 0) (y.val, if hs : 0 < t then (⟨t,hs⟩ : Completion.PositiveTime) else fallback)).restrictScalars ℝ)) : C);
          let f₀ := fun (T : Tensor₀) (t : ℝ) (y : B) => coeff T y t;
          let f₁ := fun (T : Tensor₀) (t : ℝ) (y : B) => deriv (coeff T y) t;
          let f₂ := fun (T : Tensor₀) (t : ℝ) (y : B) => deriv (deriv (coeff T y)) t;
          (∀ T ∈ ({F,G₀} : Set Tensor₀),
            let D := {z : B × ℝ | 1 < z.2};
            ContMDiffOn ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞ (fun z : B × ℝ => f₀ T z.2 z.1) D ∧
            ContMDiffOn ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞ (fun z : B × ℝ => f₁ T z.2 z.1) D ∧
            ContMDiffOn ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞ (fun z : B × ℝ => f₂ T z.2 z.1) D) ∧
          ∃ L : Set B, IsCompact L ∧
            (∀ t : ℝ, 1 < t → ∀ T ∈ ({F,G₀} : Set Tensor₀),
              tsupport (f₀ T t) ⊆ L ∧ tsupport (f₁ T t) ⊆ L ∧ tsupport (f₂ T t) ⊆ L ∧
              AEStronglyMeasurable (f₀ T t) μ ∧ AEStronglyMeasurable (f₁ T t) μ ∧ AEStronglyMeasurable (f₂ T t) μ) ∧
            ∀ a b : ℝ, 1 < a → a < b →
              ∃ m : B → ℝ, MemLp m 2 μ ∧
                ∀ᵐ y ∂μ, ∀ t ∈ Set.Ioo a b, ∀ T ∈ ({F,G₀} : Set Tensor₀),
                  ‖f₀ T t y‖ ≤ m y ∧ ‖f₁ T t y‖ ≤ m y ∧ ‖f₂ T t y‖ ≤ m y
:= by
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
  intro baseVol endMap hGeom region readTime hOpen hRegion hTime hTimeM E ad C idColor Tensor₀ e B μ
    fallback F G₀ hF hG₀ hSupport coeff f₀ f₁ f₂
  let Fields : Set Tensor₀ := {F,G₀}
  let Kb := ASDGeometry.endKnot (K := K) e
  let Time := ↥(Set.Ioi (1 : ℝ))
  let input : B × ℝ → UnitS3 × Completion.PositiveTime :=
    fun z => (z.1.val, selectedEndTime fallback z.2)
  have hOff (z : B × ℝ) :
      ASDGeometry.openEndMap (d := disk) e (input z) ∉ range (Completion.surfaceMap disk) :=
    actual_boundary_input_off G e z.1 (selectedEndTime fallback z.2)
  let D : Set (B × ℝ) := {z | 1 < z.2}
  have hInput (z : B × ℝ) (hz : z ∈ D) :
      ContMDiffAt ((𝓡 3).prod 𝓘(ℝ,ℝ)) Completion.ambientEndModel ∞ input z := by
    have hi : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y : B => (y.val : UnitS3)) :=
      contMDiff_subtype_val (U := KnotHolonomy.Family.KnotComplement.complementOpen Kb)
    have ht := selectedEndTime_smooth fallback (lt_trans zero_lt_one (show 1 < z.2 from hz))
    exact (hi.contMDiffAt.comp z contMDiffAt_fst).prodMk (ht.comp z contMDiffAt_snd)
  have hFields (T : Tensor₀) (hT : T ∈ Fields) : T = F ∨ T = G₀ := by
    simpa only [Fields, Set.mem_insert_iff, Set.mem_singleton_iff] using hT
  have hSmooth (T : Tensor₀) (hT : T ∈ Fields) :
      ContMDiffOn ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞ (fun z : B × ℝ => f₀ T z.2 z.1) D ∧
      ContMDiffOn ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞ (fun z : B × ℝ => f₁ T z.2 z.1) D ∧
      ContMDiffOn ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞ (fun z : B × ℝ => f₂ T z.2 z.1) D := by
    have hT₀ : CovariantSobolev.SmoothTensor ad T := by
      rcases hFields T hT with rfl | rfl
      · exact hF
      · exact hG₀
    have hσ := original_smooth_scalar_tensor_section E S.adjoint T hT₀
    have h₀ : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞
        (fun z : B × ℝ => f₀ T z.2 z.1) D := by
      intro z hz
      have hEnd := original_actual_adjoint_endSection_smooth E S.adjoint e (fun q => T q 0) hσ
        (input z) (hOff z)
      change ContMDiffWithinAt ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞
        (fun p : B × ℝ => nativeColorProjection
          (originalActualAdjointEndSection E e (fun q => T q 0) (input p))) D z
      exact (nativeColorProjection.contDiff.contMDiff.contMDiffAt.comp z
        (hEnd.comp z (hInput z hz))).contMDiffWithinAt
    have h₁ : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞
        (fun z : B × ℝ => f₁ T z.2 z.1) D :=
      joint_time_derivative_smooth h₀
    have h₂ : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞
        (fun z : B × ℝ => f₂ T z.2 z.1) D :=
      joint_time_derivative_smooth h₁
    exact ⟨h₀,h₁,h₂⟩
  refine ⟨hSmooth, ?_⟩
  run_tac liftM (recordBoundary "SAME_LITERAL_ALL_THREE_TIME_JETS_ARE_JOINTLY_SMOOTH")
  obtain ⟨cyl,hCyl,_,_,_,_⟩ :=
    OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct.same_physical_end_measure_is_the_actual_boundary_cone_times_Lebesgue
      S hGeom region readTime hOpen hRegion hTime
  run_tac liftM (recordBoundary "ACTUAL_B1005_CYLINDER_DATA_SELECTED")
  obtain ⟨hBase,_⟩ :=
    OriginalASDBothActualEndsHaveInfiniteVolumeTails.each_same_original_physical_end_tail_has_infinite_volume
      S hGeom region readTime hOpen hRegion hTime hTimeM
  letI : IsFiniteMeasure μ := ⟨(hBase e).2⟩
  run_tac liftM (recordBoundary "ACTUAL_B1073_FINITE_ANGULAR_MASS")
  let Kfield := fun (T : Tensor₀) => closure {q : P | T q 0 ≠ 0}
  let Kphysical := Kfield F ∪ Kfield G₀
  have hFMem : F ∈ Fields := Set.mem_insert F _
  have hGMem : G₀ ∈ Fields := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hKfield (T : Tensor₀) (hT : T ∈ Fields) : Kfield T ⊆ Kphysical := by
    rcases hFields T hT with rfl | rfl
    · exact subset_union_left
    · exact subset_union_right
  have hKComp : IsCompact Kphysical := (hSupport F hFMem).1.union (hSupport G₀ hGMem).1
  have hKRegion : Kphysical ⊆ region e :=
    union_subset (hSupport F hFMem).2 (hSupport G₀ hGMem).2
  obtain ⟨L,hL,hSpatialSupport⟩ := compact_projected_cylinder_support (cyl e) hKComp hKRegion
  run_tac liftM (recordBoundary "ACTUAL_B1005_HOMEOMORPHISM_AND_COMPACT_SPATIAL_PROJECTION")
  have hZero (T : Tensor₀) (hT : T ∈ Fields) (y : B) (hy : y ∉ L) (t : ℝ) (ht : 1 < t) :
      coeff T y t = 0 := by
    let p : B × Time := (y,⟨t,ht⟩)
    have hTzero : T (cyl e p).val 0 = 0 := by
      by_contra h
      exact hy (hSpatialSupport p (hKfield T hT (subset_closure h)))
    have ht₀ : 0 < t := lt_trans zero_lt_one ht
    run_tac liftM (recordBoundary "ACTUAL_ORIGINAL_FIELD_ZERO_ON_THE_PROJECTED_COMPLEMENT")
    have hPoint : ASDGeometry.endPoint G e (input (y,t)) (hOff (y,t)) = (cyl e p).val := by
      apply Subtype.ext
      change ASDGeometry.openEndMap (d := disk) e (y.val,selectedEndTime fallback t) =
        ((cyl e p).val : P).val
      rw [show selectedEndTime fallback t = ⟨t,ht₀⟩ from dite_eq_left ht₀]
      exact (hCyl e p).symm
    change nativeColorProjection (originalActualAdjointEndSection E e (fun q => T q 0) (input (y,t))) = 0
    apply native_color_zero_at_end_point E e (fun q => T q 0) (input (y,t)) (hOff (y,t))
    change T (ASDGeometry.endPoint G e (input (y,t)) (hOff (y,t))) 0 = 0
    exact hPoint.symm ▸ hTzero
  run_tac liftM (recordBoundary "SAME_COLOR_VANISHES_OUTSIDE_THE_ORIGINAL_SPATIAL_SUPPORT")
  have hAllZero (T : Tensor₀) (hT : T ∈ Fields) (y : B) (hy : y ∉ L) (t : ℝ) (ht : 1 < t) :
      f₀ T t y = 0 ∧ f₁ T t y = 0 ∧ f₂ T t y = 0 := by
    have hd : ∀ r > 1, deriv (coeff T y) r = 0 :=
      deriv_zero_on_the_same_open_tail (f := coeff T y) (hZero T hT y hy)
    change coeff T y t = 0 ∧ deriv (coeff T y) t = 0 ∧ deriv (deriv (coeff T y)) t = 0
    exact ⟨hZero T hT y hy t ht, hd t ht, deriv_zero_on_the_same_open_tail
      (f := deriv (coeff T y)) hd t ht⟩
  run_tac liftM (recordBoundary "EXACT_FIRST_AND_SECOND_ACTUAL_JETS_VANISH_OFF_COMPACT_SET")
  have hSliceData (T : Tensor₀) (hT : T ∈ Fields) (t : ℝ) (ht : 1 < t) :
      tsupport (f₀ T t) ⊆ L ∧ tsupport (f₁ T t) ⊆ L ∧ tsupport (f₂ T t) ⊆ L ∧
      AEStronglyMeasurable (f₀ T t) μ ∧ AEStronglyMeasurable (f₁ T t) μ ∧
      AEStronglyMeasurable (f₂ T t) μ := by
    obtain ⟨h0,h1,h2⟩ := hSmooth T hT
    have h0' := compact_time_slice (μ := μ) hL (f := fun z => f₀ T z.2 z.1) h0.continuousOn t ht
      (fun y hy => (hAllZero T hT y hy t ht).1)
    have h1' := compact_time_slice (μ := μ) hL (f := fun z => f₁ T z.2 z.1) h1.continuousOn t ht
      (fun y hy => (hAllZero T hT y hy t ht).2.1)
    have h2' := compact_time_slice (μ := μ) hL (f := fun z => f₂ T z.2 z.1) h2.continuousOn t ht
      (fun y hy => (hAllZero T hT y hy t ht).2.2)
    exact ⟨h0'.1,h1'.1,h2'.1,h0'.2,h1'.2,h2'.2⟩
  refine ⟨L,hL,fun t ht T hT => hSliceData T hT t ht,?_⟩
  run_tac liftM (recordBoundary "SAME_SUPPORT_UNDER_THE_ACTUAL_CYLINDER_HOMEOMORPHISM")
  intro a b ha _hab
  have hBoxD : L ×ˢ Set.Icc a b ⊆ D := fun _ hz => ha.trans_le hz.2.1
  apply compact_profile_envelope hL a b F G₀
    (fun T z => f₀ T z.2 z.1) (fun T z => f₁ T z.2 z.1) (fun T z => f₂ T z.2 z.1)
  · intro T hT
    obtain ⟨h0,h1,h2⟩ := hSmooth T hT
    exact ⟨h0.continuousOn.mono hBoxD, h1.continuousOn.mono hBoxD, h2.continuousOn.mono hBoxD⟩
  · intro T hT y hy t ht
    exact hAllZero T hT y hy t (ha.trans ht.1)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactEndCoreSuppliesActualTimeJetEnvelopes
