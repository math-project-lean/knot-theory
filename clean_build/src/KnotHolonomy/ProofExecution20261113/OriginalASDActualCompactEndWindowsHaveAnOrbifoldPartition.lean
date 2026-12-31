import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsHaveUniformFullAxisCovariantJets
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisDescentsEnterEveryMeasuredNativeCore
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedAtlasAndFredholm

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualCompactEndWindowsHaveAnOrbifoldPartition

universe u

def expectedType : Prop :=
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
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  0 < ν → S.GeometryConditions →
  let SmoothLift := fun (b : M → ℝ) =>
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let Φ := ASDGeometry.uniformizingMap G ν C.chart;
      ContDiffOn ℝ ∞ (b ∘ Φ) U ∧
        ∀ a : ℤ, Set.EqOn ((b ∘ Φ) ∘ ASDAdjoint.deckCoordinates ν a) (b ∘ Φ) U;
  ∀ (A : Set M), IsCompact A →
    ∀ (N : ℕ) (O : Fin N → Set M), (∀ i, IsOpen (O i)) → A ⊆ ⋃ i, O i →
      ∃ ρ : Fin N → M → ℝ,
        (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ρ i) ∧ HasCompactSupport (ρ i) ∧
          tsupport (ρ i) ⊆ O i ∧ (∀ q : M, 0 ≤ ρ i q ∧ ρ i q ≤ 1) ∧ SmoothLift (ρ i)) ∧
        (∀ q ∈ A, ∑ i, ρ i q = 1) ∧
        ∀ α : M → ℝ,
          ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ α → tsupport α ⊆ A →
          (∀ q : M, 0 ≤ α q ∧ α q ≤ 1) → SmoothLift α →
          let γ := fun i (q : M) => α q * ρ i q;
          (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (γ i) ∧ HasCompactSupport (γ i) ∧
            tsupport (γ i) ⊆ A ∩ O i ∧ (∀ q : M, 0 ≤ γ i q ∧ γ i q ≤ 1) ∧ SmoothLift (γ i)) ∧
          ∀ q : M, ∑ i, γ i q = α q

set_option linter.style.haveILetI false


section LocalBumps

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)

local notation "M" => Completion.Ambient disk
local notation "G" => ASDSetup.Raw.completion S
local notation "C(" s ")" => ASDAdjoint.OrbifoldChart.chart (ASDAdjoint.OrbifoldAtlas.charts (ASDSetup.Raw.atlas S) s)
local notation "U(" s ")" => ASDGeometry.uniformizingSource G ν C(s)
local notation "Φ(" s ")" => ASDGeometry.uniformizingMap G ν C(s)

private def AxisDiff (f : M → ℝ) : Prop :=
  ∀ s : Completion.Surface disk, ContDiffOn ℝ ∞ (f ∘ Φ(s)) U(s)

private theorem liftedContinuousAt (s : Completion.Surface disk) {z : Model 4}
    (hz : z ∈ U(s)) : ContinuousAt Φ(s) z :=
  ((C(s).chart.continuousOn _ hz).continuousAt (C(s).chart.open_source.mem_nhds hz)).comp
    (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousAt

private theorem locallyZeroOnLift (f : M → ℝ) (s : Completion.Surface disk)
    {z : Model 4} (hz : z ∈ U(s)) (hout : Φ(s) z ∉ tsupport f) :
    ContDiffAt ℝ ∞ (f ∘ Φ(s)) z := by
  have he := (liftedContinuousAt S s hz).eventually_mem
    ((isClosed_tsupport f).isOpen_compl.mem_nhds hout)
  exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    (he.mono fun q hq => image_eq_zero_of_notMem_tsupport (f := f) hq)

/-- A bump supported away from the surface has a zero germ at each lifted axis point. -/
private theorem ordinaryBump {x : M} {O : Set M} (hO : IsOpen O) (hx : x ∈ O)
    (hxOrd : x ∉ range (Completion.surfaceMap disk)) :
    letI := (G).ambientCharts;
    ∃ f : M → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ O ∧ (∀ q : M, 0 ≤ f q ∧ f q ≤ 1) ∧ f x = 1 ∧ AxisDiff S f := by
  classical
  letI := (G).ambientCharts
  letI := (G).ambientT2
  letI := (G).ambientManifold
  letI := (G).ambientSecondCountable
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Model 4) M
  let T := O ∩ (range (Completion.surfaceMap disk))ᶜ
  have hT : IsOpen T := hO.inter (G).surfaceClosed.isOpen_compl
  have hxT : ({x} : Set M) ⊆ T := singleton_subset_iff.mpr ⟨hx, hxOrd⟩
  obtain ⟨W, hW, hxW, hWT, hWc⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hT hxT
  obtain ⟨f, hf, hfRange, hSupp, hOne⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (𝓡 4) (n := (⊤ : ℕ∞))
      hW isClosed_singleton hxW
  have hts : tsupport f = closure W := by rw [tsupport, hSupp]
  have hfc : HasCompactSupport f := by
    change IsCompact (tsupport f)
    rw [hts]
    exact hWc
  have hsub : tsupport f ⊆ T := by rw [hts]; exact hWT
  refine ⟨f, hf, hfc, fun q hq => (hsub hq).1,
    fun q => hfRange (mem_range_self q), (hOne x).mp (mem_singleton x), ?_⟩
  intro s z hz
  by_cases hn : ASDGeometry.normalProjection z = 0
  · have hSurf : Φ(s) z ∈ range (Completion.surfaceMap disk) :=
      (C(s).surface_iff _ hz).mpr ((original_uniformizing_normal_axis_iff ν z).mpr hn)
    have hout : Φ(s) z ∉ tsupport f :=
      fun hq => (hsub hq).2 hSurf
    exact (locallyZeroOnLift S f s hz hout).contDiffWithinAt
  · exact (((hf.contMDiffAt (x := Φ(s) z)).comp z
      (ASDGeometry.uniformizingMap_contMDiffAt G ν C(s) hz hn)).contDiffAt).contDiffWithinAt

/-- In an adapted chart centered on the axis, distance to the center is preserved by
uniformization. Transport this smooth literal lift to every intersecting cover. -/
private theorem axisBump (hν : 0 < ν) (s : Completion.Surface disk) {O : Set M}
    (hO : IsOpen O) (hx : Completion.surfaceMap disk s ∈ O) :
    letI := (G).ambientCharts;
    ∃ f : M → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ O ∧ (∀ q : M, 0 ≤ f q ∧ f q ≤ 1) ∧
      f (Completion.surfaceMap disk s) = 1 ∧ AxisDiff S f := by
  classical
  letI := (G).ambientCharts
  letI := (G).ambientT2
  let x := Completion.surfaceMap disk s
  let C₀ := C(s)
  let a := C₀.chart.symm x
  have hxC : x ∈ C₀.chart.target := S.atlas.covers_surface s
  have haC : a ∈ C₀.chart.source := C₀.chart.symm.map_source hxC
  have hCa : C₀.chart a = x := C₀.chart.right_inv hxC
  have haAxis : ASDGeometry.normalProjection a = 0 := by
    apply (original_normal_projection_zero_iff a).mpr
    apply (C₀.surface_iff a haC).mp
    rw [hCa]
    exact mem_range_self s

  let T := C₀.chart.source ∩ C₀.chart ⁻¹' O
  have hT : IsOpen T := C₀.chart.isOpen_inter_preimage hO
  have haT : a ∈ T := ⟨haC, by change C₀.chart a ∈ O; rw [hCa]; exact hx⟩
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds haT)
  let R := r / 2
  have hR : 0 < R := half_pos hr
  have hBT : Metric.closedBall a R ⊆ T :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrT
  let g : Model 4 → ℝ := fun z => Real.smoothTransition (1 - ‖z - a‖ ^ 2 / R^2)
  have hgSmooth : ContDiff ℝ ∞ g := by
    have hn : ContDiff ℝ ∞ (fun z : Model 4 => ‖z - a‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
    exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (hn.div_const (R ^ 2)))
  have hgRange (z : Model 4) : 0 ≤ g z ∧ g z ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hgOne : g a = 1 := by simp [g, Real.smoothTransition.one]
  have hgZero (z : Model 4) (hz : z ∉ Metric.ball a R) : g z = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    have hd : R ≤ dist z a := le_of_not_gt hz
    have hp : R ^ 2 ≤ dist z a ^ 2 := pow_le_pow_left₀ hR.le hd 2
    exact sub_nonpos.mpr ((le_div_iff₀ (sq_pos_of_pos hR)).mpr (by simpa [dist_eq_norm] using hp))

  let f : M → ℝ := fun q => if q ∈ C₀.chart.target then g (C₀.chart.symm q) else 0
  let B := C₀.chart '' Metric.closedBall a R
  have hBcompact : IsCompact B :=
    (isCompact_closedBall a R).image_of_continuousOn
      (C₀.chart.continuousOn.mono fun _ hz => (hBT hz).1)
  have hBtarget : B ⊆ C₀.chart.target := by
    rintro q ⟨y, hy, rfl⟩
    exact C₀.chart.map_source (hBT hy).1
  have hBO : B ⊆ O := by
    rintro q ⟨y, hy, rfl⟩
    exact (hBT hy).2
  have hSupp : tsupport f ⊆ B := by
    apply closure_minimal _ hBcompact.isClosed
    intro q hq
    change f q ≠ 0 at hq
    by_cases hqC : q ∈ C₀.chart.target
    · have hqBall : C₀.chart.symm q ∈ Metric.ball a R := by
        by_contra hout
        exact hq (by simpa [f, hqC] using hgZero (C₀.chart.symm q) hout)
      exact ⟨C₀.chart.symm q, Metric.ball_subset_closedBall hqBall, C₀.chart.right_inv hqC⟩
    · exact (hq (by simp [f, hqC])).elim
  have hfSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f := by
    intro q
    by_cases hq : q ∈ C₀.chart.target
    · have hTarget : ∀ᶠ y in 𝓝 q, y ∈ C₀.chart.target :=
        C₀.chart.open_target.mem_nhds hq
      have he : f =ᶠ[𝓝 q] g ∘ C₀.chart.symm :=
        hTarget.mono fun y hy => by simp [f, hy]
      exact ((hgSmooth.contDiffAt.contMDiffAt).comp q
        (C₀.smooth_inverse.contMDiffAt (C₀.chart.open_target.mem_nhds hq))).congr_of_eventuallyEq he
    · have hout : q ∉ tsupport f := fun hqf => hq (hBtarget (hSupp hqf))
      have hOut : ∀ᶠ y in 𝓝 q, y ∉ tsupport f :=
        (isClosed_tsupport f).isOpen_compl.mem_nhds hout
      have he : f =ᶠ[𝓝 q] fun _ => 0 :=
        hOut.mono fun y hy => image_eq_zero_of_notMem_tsupport hy
      exact contMDiffAt_const.congr_of_eventuallyEq he
  have hfOwn : ContDiffOn ℝ ∞ (f ∘ Φ(s)) U(s) := by
    apply hgSmooth.contDiffOn.congr
    intro z hz
    change f (C₀.chart (ASDGeometry.normalUniformizingCoordinates ν z)) = g z
    have hqC := C₀.chart.map_source hz
    simp only [f, hqC, ite_true, C₀.chart.left_inv hz, g, ← dist_eq_norm,
      original_normal_uniformizing_dist_from_axis ν a z haAxis]

  refine ⟨f, hfSmooth, hBcompact.of_isClosed_subset (isClosed_tsupport f) hSupp,
    hSupp.trans hBO, ?_, ?_, ?_⟩
  · intro q
    by_cases hq : q ∈ C₀.chart.target
    · simpa [f, hq] using hgRange (C₀.chart.symm q)
    · simp [f, hq]
  · change f x = 1
    simpa [f, hxC, a] using hgOne
  · intro t z hz
    by_cases hq : Φ(t) z ∈ C₀.chart.target
    · obtain ⟨w, hw⟩ := original_normal_uniformizing_surjective (Nat.ne_of_gt hν)
        (C₀.chart.symm (Φ(t) z))
      have hwU : w ∈ U(s) := by
        change ASDGeometry.normalUniformizingCoordinates ν w ∈ C₀.chart.source
        rw [hw]
        exact C₀.chart.symm.map_source hq
      have hbase : Φ(t) z = Φ(s) w := by
        change Φ(t) z = C₀.chart (ASDGeometry.normalUniformizingCoordinates ν w)
        rw [hw, C₀.chart.right_inv hq]
      obtain ⟨F, hF, _⟩ := S.atlas.overlap t s z w hz hwU hbase
      have hFOpen : ∀ᶠ y in 𝓝 z, y ∈ F.change.source := F.change.open_source.mem_nhds hF
      have hFz : F.change z ∈ U(s) := F.target_subset (F.change.map_source hF)
      have hLoc := (hfOwn.contDiffAt ((ASDGeometry.uniformizingSource_isOpen G ν C(s)).mem_nhds hFz)).comp z
        (F.smooth.contDiffAt hFOpen)
      have he : (f ∘ Φ(t)) =ᶠ[𝓝 z] (f ∘ Φ(s)) ∘ F.change :=
        hFOpen.mono fun y hy => congrArg f (F.base_agreement y hy).symm
      exact (hLoc.congr_of_eventuallyEq he).contDiffWithinAt
    · exact (locallyZeroOnLift S f t hz (fun hqf => hq (hBtarget (hSupp hqf)))).contDiffWithinAt

private theorem localBump (hν : 0 < ν) {x : M} {O : Set M} (hO : IsOpen O) (hx : x ∈ O) :
    letI := (G).ambientCharts;
    ∃ f : M → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ O ∧ (∀ q : M, 0 ≤ f q ∧ f q ≤ 1) ∧ f x = 1 ∧ AxisDiff S f := by
  by_cases h : x ∈ range (Completion.surfaceMap disk)
  · obtain ⟨s, rfl⟩ := h
    exact axisBump S hν s hO hx
  · exact ordinaryBump S hO hx h


/-- Select a finite cover by positive bump loci and group the bumps by their
original window indices. -/
private theorem partition (hν : 0 < ν) {A : Set M} (hA : IsCompact A)
    {N : ℕ} (O : Fin N → Set M) (hO : ∀ i, IsOpen (O i)) (hCover : A ⊆ ⋃ i, O i) :
    letI := (G).ambientCharts;
    ∃ ρ : Fin N → M → ℝ,
      (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ρ i) ∧ HasCompactSupport (ρ i) ∧
        tsupport (ρ i) ⊆ O i ∧ (∀ q, 0 ≤ ρ i q ∧ ρ i q ≤ 1) ∧ AxisDiff S (ρ i)) ∧
      (∀ q ∈ A, ∑ i, ρ i q = 1) := by
  classical
  letI := (G).ambientCharts
  letI := (G).ambientT2
  have hindex (a : A) : ∃ i, a.val ∈ O i := mem_iUnion.mp (hCover a.property)
  choose index hindex using hindex
  have hcut (a : A) := localBump S hν (hO (index a)) (hindex a)
  choose localCut hcutSmooth hcutCompact hcutSupport hcutRange hcutOne hcutAxis using hcut
  let V (a : A) := {q | 0 < localCut a q}
  have hVopen (a : A) : IsOpen (V a) :=
    isOpen_lt continuous_const (hcutSmooth a).continuous
  have hVA : A ⊆ ⋃ a, V a := by
    intro q hq
    apply mem_iUnion.mpr
    refine ⟨⟨q, hq⟩, ?_⟩
    change 0 < localCut ⟨q, hq⟩ q
    rw [hcutOne ⟨q, hq⟩]
    exact zero_lt_one
  obtain ⟨F, hFcover⟩ := hA.elim_finite_subcover V hVopen hVA

  let Fᵢ (i : Fin N) := F.filter (fun a => index a = i)
  let g (i : Fin N) (q : M) := ∑ a ∈ Fᵢ i, localCut a q
  have hgSmooth (i : Fin N) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (g i) :=
    ContMDiff.sum fun a _ => hcutSmooth a
  have hgAxis (i : Fin N) : AxisDiff S (g i) := by
    intro s
    exact ContDiffOn.sum fun a _ => hcutAxis a s
  have hgNonneg (i : Fin N) (q : M) : 0 ≤ g i q :=
    Finset.sum_nonneg fun a _ => (hcutRange a q).1
  have hgSupport (i : Fin N) : HasCompactSupport (g i) ∧ tsupport (g i) ⊆ O i := by
    let B := ⋃ a ∈ Fᵢ i, tsupport (localCut a)
    have hBcompact : IsCompact B := (Fᵢ i).isCompact_biUnion fun a _ => hcutCompact a
    have hBO : B ⊆ O i := by
      intro q hq
      obtain ⟨a, ha, hq⟩ := mem_iUnion₂.mp hq
      have haIndex : index a = i := (Finset.mem_filter.mp ha).2
      simpa only [haIndex] using hcutSupport a hq
    have hBg : tsupport (g i) ⊆ B := by
      apply closure_minimal _ hBcompact.isClosed
      intro q hq
      by_contra hout
      apply hq
      exact Finset.sum_eq_zero fun a ha =>
        image_eq_zero_of_notMem_tsupport fun hqa => hout (mem_iUnion₂.mpr ⟨a, ha, hqa⟩)
    exact ⟨hBcompact.of_isClosed_subset (isClosed_tsupport _) hBg, hBg.trans hBO⟩

  let b (q : M) := ∑ i, g i q
  have hbSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ b :=
    ContMDiff.sum fun i _ => hgSmooth i
  have hbAxis : AxisDiff S b := by
    intro s
    exact ContDiffOn.sum fun i _ => hgAxis i s
  have hbNonneg (q : M) : 0 ≤ b q := Finset.sum_nonneg fun i _ => hgNonneg i q
  have hgb (i : Fin N) (q : M) : g i q ≤ b q :=
    Finset.single_le_sum (fun j _ => hgNonneg j q) (Finset.mem_univ i)
  have hbPos (q : M) (hq : q ∈ A) : 0 < b q := by
    obtain ⟨a, ha, hn⟩ := mem_iUnion₂.mp (hFcover hq)
    have haV : 0 < localCut a q := hn
    have haF : a ∈ Fᵢ (index a) := Finset.mem_filter.mpr ⟨ha, rfl⟩
    have hlocalg : localCut a q ≤ g (index a) q :=
      Finset.single_le_sum (fun j _ => (hcutRange j q).1) haF
    exact haV.trans_le (hlocalg.trans (hgb (index a) q))

  obtain ⟨ε, hε, hεb⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ A, ε < b q := by
    by_cases hne : A.Nonempty
    · obtain ⟨q₀, hq₀, hmin⟩ := hA.exists_isMinOn hne hbSmooth.continuous.continuousOn
      refine ⟨b q₀ / 2, half_pos (hbPos q₀ hq₀), fun q hq => ?_⟩
      exact (half_lt_self (hbPos q₀ hq₀)).trans_le (hmin hq)
    · exact ⟨1, zero_lt_one, fun q hq => (hne ⟨q, hq⟩).elim⟩

  -- The denominator stays positive everywhere and equals the total bump sum
  -- throughout the open neighborhood where the total exceeds ε.
  let d (t : ℝ) := t + ε * Real.smoothTransition (1 - t / ε)
  have hdSmooth : ContDiff ℝ ∞ d :=
    contDiff_id.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_id.div_const ε))))
  have hbd (t : ℝ) : t ≤ d t :=
    le_add_of_nonneg_right (mul_nonneg hε.le (Real.smoothTransition.nonneg _))
  have hdPos (t : ℝ) (ht : 0 ≤ t) : 0 < d t := by
    rcases ht.eq_or_lt with h | h
    · rw [← h]
      simpa [d, Real.smoothTransition.one] using hε
    · exact h.trans_le (hbd t)
  have hdEq (t : ℝ) (ht : ε ≤ t) : d t = t := by
    have hz : Real.smoothTransition (1 - t / ε) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr ((le_div_iff₀ hε).mpr (by simpa using ht)))
    simp [d, hz]
  let ρ (i : Fin N) (q : M) := g i q / d (b q)
  refine ⟨ρ, ?_, ?_⟩
  · intro i
    have hsub : tsupport (ρ i) ⊆ tsupport (g i) := by
      apply closure_mono
      intro q hq
      exact (div_ne_zero_iff.mp hq).1
    refine ⟨(hgSmooth i).div₀ (hdSmooth.contMDiff.comp hbSmooth)
      (fun q => (hdPos _ (hbNonneg q)).ne'), ?_, hsub.trans (hgSupport i).2, ?_, ?_⟩
    · exact (hgSupport i).1.of_isClosed_subset (isClosed_tsupport _) hsub
    · intro q
      exact ⟨div_nonneg (hgNonneg i q) (hdPos _ (hbNonneg q)).le,
        (div_le_one (hdPos _ (hbNonneg q))).mpr ((hgb i q).trans (hbd _))⟩
    · intro s
      exact (hgAxis i s).div (hdSmooth.comp_contDiffOn (hbAxis s))
        (fun z _ => (hdPos _ (hbNonneg (Φ(s) z))).ne')
  · intro q hq
    change (∑ i, g i q / d (b q)) = 1
    rw [← Finset.sum_div, hdEq _ (hεb q hq).le]
    exact div_self (hbPos q hq).ne'

end LocalBumps

theorem the_same_actual_compact_windows_admit_a_finite_partition_smooth_in_every_original_axis_cover :
    expectedType := by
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
  intro M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  intro hν _ SmoothLift A hA N O hO hCover

  have lift_of_axis (f : M → ℝ) (hf : AxisDiff S f) : SmoothLift f := by
    intro s
    refine ⟨hf s, ?_⟩
    intro a z hz
    exact congrArg f ((S.atlas.charts s).deck_base a z hz)

  obtain ⟨ρ, hρ, hsum⟩ := partition S hν hA O hO hCover
  refine ⟨ρ, ?_, hsum, ?_⟩
  · intro i
    obtain ⟨hs, hc, ho, hr, hl⟩ := hρ i
    exact ⟨hs, hc, ho, hr, lift_of_axis (ρ i) hl⟩
  · intro α hα hαA hαRange hαLift γ
    refine ⟨?_, ?_⟩
    · intro i
      obtain ⟨hs, _hc, ho, hr, hl⟩ := hρ i
      have hγ : tsupport (γ i) ⊆ A ∩ O i := fun q hq =>
        ⟨hαA (tsupport_mul_subset_left hq), ho (tsupport_mul_subset_right hq)⟩
      have hγc : HasCompactSupport (γ i) :=
        hA.of_isClosed_subset (isClosed_tsupport _) (hγ.trans inter_subset_left)
      refine ⟨hα.mul hs, hγc, hγ, ?_, lift_of_axis (γ i) ?_⟩
      · intro q
        exact ⟨mul_nonneg (hαRange q).1 (hr q).1,
          (mul_le_mul_of_nonneg_right (hαRange q).2 (hr q).1).trans (by simpa using (hr q).2)⟩
      · intro s
        exact (hαLift s).1.mul (hl s)
    · intro q
      change (∑ i, α q * ρ i q) = α q
      rw [← Finset.mul_sum]
      by_cases hq : q ∈ A
      · rw [hsum q hq, mul_one]
      · rw [image_eq_zero_of_notMem_tsupport (fun ht => hq (hαA ht)), zero_mul]





end KnotHolonomy.ProofExecution20261113.OriginalASDActualCompactEndWindowsHaveAnOrbifoldPartition
