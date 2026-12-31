import KnotHolonomy.ProofExecution20261113.OriginalASDActualCompactEndWindowsHaveAnOrbifoldPartition
import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndPlateausLocalizeTheNativeConnection

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndAnalyticWindowsCarryTheirActualFiniteCutoffCover

universe u

private def expectedType : Prop :=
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
  let V := Model 4;
  ∀ (A Ω : Set M), IsCompact A → IsOpen Ω → A ⊆ Ω →
    ∀ (L : P → V ≃L[ℝ] V) (rOrd : P → ℝ) (rAxis : Completion.Surface disk → ℝ),
      (∀ a : P, a.val ∈ Ω → 0 < rOrd a) →
      (∀ s : Completion.Surface disk, Completion.surfaceMap disk s ∈ Ω → 0 < rAxis s) →
      let RegularWindow := fun (W : Set M) =>
        ∃ (a : P) (r : ℝ), a.val ∈ Ω ∧ 0 < r ∧ r < rOrd a ∧
          let c := extChartAt (𝓡 4) a;
          let coord := fun z : V => c a + L a z;
          let qMap := fun z : V => c.symm (coord z);
          let shell := Metric.closedBall (0 : V) r;
          let ball := Metric.ball (0 : V) r;
          shell ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a ∧
          W = (Subtype.val : P → M) '' (qMap '' ball) ∧
          IsCompact ((Subtype.val : P → M) '' (qMap '' shell)) ∧
          (Subtype.val : P → M) '' (qMap '' shell) ⊆ Ω ∧
          ∀ (f : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f ⊆ W →
            let β := fun q : P => f q.val;
            ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ qMap '' ball;
      let AxisWindow := fun (W : Set M) =>
        ∃ (s : Completion.Surface disk) (r : ℝ), Completion.surfaceMap disk s ∈ Ω ∧
          0 < r ∧ r < rAxis s ∧
          let C := S.atlas.charts s;
          let U := ASDGeometry.uniformizingSource G ν C.chart;
          let Φ := ASDGeometry.uniformizingMap G ν C.chart;
          let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
          let shell := Metric.closedBall x₀ r;
          let ball := Metric.ball x₀ r;
          x₀ ∈ U ∧ Φ x₀ = Completion.surfaceMap disk s ∧
          (∀ j : ℤ, ASDAdjoint.deckCoordinates ν j x₀ = x₀) ∧
          shell ⊆ U ∧ W = Φ '' ball ∧ IsCompact (Φ '' shell) ∧ Φ '' shell ⊆ Ω ∧
          (∀ z ∈ U, Φ z ∈ Φ '' ball ↔ z ∈ ball) ∧
          (∀ z ∈ U, Φ z ∈ Φ '' shell ↔ z ∈ shell) ∧
          ∀ (f : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f ⊆ W →
            SmoothLift f →
            ∃ χ : V → ℝ,
              ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ shell ∧
              (∀ z ∈ U, χ z = f (Φ z)) ∧
              (∀ z ∉ U, χ z = 0) ∧
              (∀ (j : ℤ) (z : V), χ (ASDAdjoint.deckCoordinates ν j z) = χ z);
      ∃ (N : ℕ) (W : Fin N → Set M),
        (∀ i, IsOpen (W i) ∧ closure (W i) ⊆ Ω ∧ (RegularWindow (W i) ∨ AxisWindow (W i))) ∧
        A ⊆ ⋃ i, W i ∧
      ∃ ρ : Fin N → M → ℝ,
        (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ρ i) ∧ HasCompactSupport (ρ i) ∧
          tsupport (ρ i) ⊆ W i ∧ (∀ q : M, 0 ≤ ρ i q ∧ ρ i q ≤ 1) ∧ SmoothLift (ρ i)) ∧
        (∀ q ∈ A, ∑ i, ρ i q = 1) ∧
        ∀ α : M → ℝ,
          ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ α → tsupport α ⊆ A →
          (∀ q : M, 0 ≤ α q ∧ α q ≤ 1) → SmoothLift α →
          let γ := fun i (q : M) => α q * ρ i q;
          (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (γ i) ∧ HasCompactSupport (γ i) ∧
            tsupport (γ i) ⊆ A ∩ W i ∧ (∀ q : M, 0 ≤ γ i q ∧ γ i q ≤ 1) ∧ SmoothLift (γ i)) ∧
          ∀ q : M, ∑ i, γ i q = α q


private theorem smallerClosedBall {E : Type*} [PseudoMetricSpace E] {U : Set E}
    {x : E} {R : ℝ} (hU : IsOpen U) (hx : x ∈ U) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ Metric.closedBall x r ⊆ U := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let r := min (δ / 2) (R / 2)
  have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  have hrR : r < R := (min_le_right _ _).trans_lt (by linarith)
  exact ⟨r, lt_min (by positivity) (by positivity), hrR, fun z hz =>
    hδU (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt hrδ))⟩

private theorem compactImageWindow {E M : Type*} [PseudoMetricSpace E] [ProperSpace E]
    [TopologicalSpace M] [T2Space M] {x : E} {r : ℝ} {f : E → M} {Ω : Set M}
    (hf : ContinuousOn f (Metric.closedBall x r)) (hΩ : MapsTo f (Metric.closedBall x r) Ω) :
    IsCompact (f '' Metric.closedBall x r) ∧ closure (f '' Metric.ball x r) ⊆ Ω := by
  have hc := (isCompact_closedBall x r).image_of_continuousOn hf
  exact ⟨hc, (closure_minimal (image_mono Metric.ball_subset_closedBall) hc.isClosed).trans
    (by rintro _ ⟨y, hy, rfl⟩; exact hΩ hy)⟩

private theorem compactSupportPullback {P M : Type*} [TopologicalSpace P] [TopologicalSpace M]
    {ι : P → M} (hι : Topology.IsEmbedding ι) {f : M → ℝ} {W : Set P}
    (hf : HasCompactSupport f) (hW : tsupport f ⊆ ι '' W) :
    HasCompactSupport (f ∘ ι) ∧ tsupport (f ∘ ι) ⊆ W := by
  have hr : tsupport f ⊆ range ι := hW.trans (image_subset_range _ _)
  have hK : IsCompact (ι ⁻¹' tsupport f) :=
    (hι.isInducing.isCompact_preimage_iff hr).mpr hf
  have hsub := tsupport_comp_subset_preimage f hι.continuous
  refine ⟨hK.of_isClosed_subset (isClosed_tsupport _) hsub, ?_⟩
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hW (hsub hx)
  exact (hι.injective hyx) ▸ hy

private theorem finiteWindows {M : Type*} [TopologicalSpace M]
    {A : Set M} (hA : IsCompact A) {P : Set M → Prop}
    (hWindow : ∀ x ∈ A, ∃ W : Set M, x ∈ W ∧ IsOpen W ∧ P W) :
    ∃ (N : ℕ) (W : Fin N → Set M), (∀ i, IsOpen (W i) ∧ P (W i)) ∧ A ⊆ ⋃ i, W i := by
  classical
  have hLocal (x : A) := hWindow x.val x.property
  choose O hx hOpen hProps using hLocal
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover O hOpen fun x hxA =>
    mem_iUnion.mpr ⟨⟨x, hxA⟩, hx ⟨x, hxA⟩⟩
  let e := Fintype.equivFin (↥(↑t : Set A))
  refine ⟨_, fun i => O (e.symm i).val,
    fun i => ⟨hOpen (e.symm i).val, hProps (e.symm i).val⟩, ?_⟩
  intro x hxA
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hxA)
  obtain ⟨hit, hix⟩ := mem_iUnion.mp hi
  refine mem_iUnion.mpr ⟨e ⟨i, hit⟩, ?_⟩
  simpa only [Equiv.symm_apply_apply] using hix

private theorem extendSupportedLift {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U shell : Set V}
    {g : V → ℝ} {deck : ℤ → V → V}
    (hU : IsOpen U) (hShell : IsClosed shell) (hShellU : shell ⊆ U)
    (hg : ContDiffOn ℝ ∞ g U) (hzero : ∀ z ∈ U, z ∉ shell → g z = 0)
    (hdeckU : ∀ j z, deck j z ∈ U ↔ z ∈ U)
    (hdeckg : ∀ j z, z ∈ U → g (deck j z) = g z) :
    ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ shell ∧
      (∀ z ∈ U, χ z = g z) ∧ (∀ z ∉ U, χ z = 0) ∧
      (∀ j z, χ (deck j z) = χ z) := by
  classical
  let χ (z : V) : ℝ := if z ∈ U then g z else 0
  have hon (z : V) (hz : z ∈ U) : χ z = g z := by simp [χ, hz]
  have hoff (z : V) (hz : z ∉ U) : χ z = 0 := by simp [χ, hz]
  have hoffShell (z : V) (hz : z ∉ shell) : χ z = 0 := by
    by_cases hzu : z ∈ U
    · exact (hon z hzu).trans (hzero z hzu hz)
    · exact hoff z hzu
  refine ⟨χ, contDiff_iff_contDiffAt.mpr ?_, ?_, hon, hoff, ?_⟩
  · intro z
    by_cases hz : z ∈ U
    · apply ((hg z hz).contDiffAt (hU.mem_nhds hz)).congr_of_eventuallyEq
      filter_upwards [hU.mem_nhds hz] with y hy using hon y hy
    · have hs : z ∈ shellᶜ := fun h => hz (hShellU h)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hShell.isOpen_compl.mem_nhds hs] with y hy using hoffShell y hy
  · apply closure_minimal _ hShell
    intro z hz
    by_contra hout
    exact hz (hoffShell z hout)
  · intro j z
    by_cases hz : z ∈ U
    · rw [hon (deck j z) ((hdeckU j z).2 hz), hon z hz, hdeckg j z hz]
    · rw [hoff (deck j z) (fun h => hz ((hdeckU j z).1 h)), hoff z hz]

set_option linter.style.haveILetI false in
private theorem actualChartDomainContainsCenter
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    ∀ a : ASDGeometry.Complement G,
      (extChartAt (𝓡 4) a) a ∈ AdjointTensorChartReadout.chartDomain E J a := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  intro a
  let c := extChartAt (𝓡 4) a
  let t := J.fiberBundle.trivializationAt' a
  have ha : a ∈ c.source := mem_extChartAt_source (I := 𝓡 4) a
  have hat : a ∈ t.baseSet := J.fiberBundle.mem_baseSet_trivializationAt' a
  change c a ∈ c.target ∩ c.symm ⁻¹' t.baseSet
  refine ⟨c.map_source ha, ?_⟩
  change c.symm (c a) ∈ t.baseSet
  rw [c.left_inv ha]
  exact hat

set_option linter.style.haveILetI false in
private theorem actualRegularWindow :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  let V := Model 4;
  ∀ (Ω : Set M) (L : P → V ≃L[ℝ] V) (rOrd : P → ℝ),
    IsOpen Ω → (∀ a : P, a.val ∈ Ω → 0 < rOrd a) →
    let RegularWindow := fun (W : Set M) =>
      ∃ (a : P) (r : ℝ), a.val ∈ Ω ∧ 0 < r ∧ r < rOrd a ∧
        let c := extChartAt (𝓡 4) a;
        let coord := fun z : V => c a + L a z;
        let qMap := fun z : V => c.symm (coord z);
        let shell := Metric.closedBall (0 : V) r;
        let ball := Metric.ball (0 : V) r;
        shell ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a ∧
        W = (Subtype.val : P → M) '' (qMap '' ball) ∧
        IsCompact ((Subtype.val : P → M) '' (qMap '' shell)) ∧
        (Subtype.val : P → M) '' (qMap '' shell) ⊆ Ω ∧
        ∀ (f : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f ⊆ W →
          let β := fun q : P => f q.val;
          ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ qMap '' ball;
    ∀ (a : P), a.val ∈ Ω →
      ∃ W : Set M, a.val ∈ W ∧ IsOpen W ∧ closure W ⊆ Ω ∧ RegularWindow W := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro M
  letI := G.ambientT2
  intro V Ω L rOrd hΩ hOrdRadius RegularWindow a ha
  let ι : P → M := Subtype.val
  have hι : Topology.IsOpenEmbedding ι := G.complementOpen.isOpen.isOpenEmbedding_subtypeVal

  let c := extChartAt (𝓡 4) a
  let coord : V → V := fun z => c a + L a z
  let qMap : V → P := fun z => c.symm (coord z)
  let D := AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a
  have hDOpen : IsOpen D := AdjointTensorLocalOperator.chartDomain_isOpen S.bundle S.adjoint a
  have hDTarget : D ⊆ c.target := fun _ hz => hz.1
  have haD : c a ∈ D := actualChartDomainContainsCenter S.bundle S.adjoint a
  have hcoord0 : coord 0 = c a := by simp [coord]
  have hq0 : qMap 0 = a := by
    change c.symm (coord 0) = a
    rw [hcoord0, c.left_inv (mem_extChartAt_source (I := 𝓡 4) a)]
  let e : V ≃ₜ V := (L a).toHomeomorph.trans (Homeomorph.addLeft (c a))
  have hcoord : Continuous coord := e.continuous
  let U₀ := coord ⁻¹' D
  have hU₀ : IsOpen U₀ := hDOpen.preimage hcoord
  have hqCont : ContinuousOn qMap U₀ :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a).comp hcoord.continuousOn
      (fun _ hz => hDTarget hz)
  have hphysCont : ContinuousOn (ι ∘ qMap) U₀ := hι.continuous.comp_continuousOn hqCont
  let U := U₀ ∩ (ι ∘ qMap) ⁻¹' Ω
  have hU : IsOpen U := hphysCont.isOpen_inter_preimage hU₀ hΩ
  have h0 : (0 : V) ∈ U := by
    refine ⟨?_, ?_⟩
    · change coord 0 ∈ D
      rwa [hcoord0]
    · change ι (qMap 0) ∈ Ω
      rwa [hq0]
  obtain ⟨r, hr, hrBound, hShell⟩ := smallerClosedBall hU h0 (hOrdRadius a ha)
  let shell := Metric.closedBall (0 : V) r
  let ball := Metric.ball (0 : V) r
  have hShellD : shell ⊆ U₀ := hShell.trans inter_subset_left
  have hShellΩ : MapsTo (ι ∘ qMap) shell Ω := fun _ hz => (hShell hz).2
  have hBallTarget : coord '' ball ⊆ c.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact hDTarget (hShellD (Metric.ball_subset_closedBall hz))
  have hBallOpen : IsOpen (coord '' ball) := e.isOpenMap _ Metric.isOpen_ball
  have hqBallOpen : IsOpen (qMap '' ball) := by
    change IsOpen ((c.symm ∘ coord) '' ball)
    rw [image_comp (c.symm : V → P) coord ball,
      c.symm_image_eq_source_inter_preimage hBallTarget]
    exact isOpen_extChartAt_preimage' a hBallOpen
  let W := ι '' (qMap '' ball)
  have hWOpen : IsOpen W := hι.isOpenMap _ hqBallOpen
  have haW : a.val ∈ W := ⟨a, ⟨0, Metric.mem_ball_self hr, hq0⟩, rfl⟩
  obtain ⟨hCompact, hClosure⟩ := compactImageWindow
    (hphysCont.mono hShellD) hShellΩ
  rw [image_comp] at hCompact hClosure
  refine ⟨W, haW, hWOpen, hClosure, a, r, ha, hr, hrBound, hShellD, rfl,
    hCompact, ?_, ?_⟩
  · rintro _ ⟨p, ⟨z, hz, rfl⟩, rfl⟩
    exact hShellΩ hz
  · intro f hf hfCompact hfW
    have hSmooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (f ∘ ι) :=
      hf.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
    exact ⟨hSmooth, compactSupportPullback hι.isEmbedding hfCompact hfW⟩

set_option linter.style.haveILetI false in
private theorem actualAxisWindow :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  0 < ν →
  let SmoothLift := fun (b : M → ℝ) =>
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let Φ := ASDGeometry.uniformizingMap G ν C.chart;
      ContDiffOn ℝ ∞ (b ∘ Φ) U ∧
        ∀ a : ℤ, Set.EqOn ((b ∘ Φ) ∘ ASDAdjoint.deckCoordinates ν a) (b ∘ Φ) U;
  let V := Model 4;
  ∀ (Ω : Set M) (rAxis : Completion.Surface disk → ℝ),
    IsOpen Ω → (∀ s : Completion.Surface disk, Completion.surfaceMap disk s ∈ Ω → 0 < rAxis s) →
    let AxisWindow := fun (W : Set M) =>
      ∃ (s : Completion.Surface disk) (r : ℝ), Completion.surfaceMap disk s ∈ Ω ∧
        0 < r ∧ r < rAxis s ∧
        let C := S.atlas.charts s;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let Φ := ASDGeometry.uniformizingMap G ν C.chart;
        let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
        let shell := Metric.closedBall x₀ r;
        let ball := Metric.ball x₀ r;
        x₀ ∈ U ∧ Φ x₀ = Completion.surfaceMap disk s ∧
        (∀ j : ℤ, ASDAdjoint.deckCoordinates ν j x₀ = x₀) ∧
        shell ⊆ U ∧ W = Φ '' ball ∧ IsCompact (Φ '' shell) ∧ Φ '' shell ⊆ Ω ∧
        (∀ z ∈ U, Φ z ∈ Φ '' ball ↔ z ∈ ball) ∧
        (∀ z ∈ U, Φ z ∈ Φ '' shell ↔ z ∈ shell) ∧
        ∀ (f : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f ⊆ W →
          SmoothLift f →
          ∃ χ : V → ℝ,
            ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ shell ∧
            (∀ z ∈ U, χ z = f (Φ z)) ∧
            (∀ z ∉ U, χ z = 0) ∧
            (∀ (j : ℤ) (z : V), χ (ASDAdjoint.deckCoordinates ν j z) = χ z);
    ∀ (s : Completion.Surface disk), Completion.surfaceMap disk s ∈ Ω →
      ∃ W : Set M, Completion.surfaceMap disk s ∈ W ∧ IsOpen W ∧ closure W ⊆ Ω ∧
        AxisWindow W := by
  classical
  intro K disk ν omega S G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro M
  letI := G.ambientT2
  intro hν SmoothLift V Ω rAxis hΩ hAxisRadius AxisWindow s hs
  obtain ⟨hFCont, _, hFOpen, hFOrbit, _⟩ :=
    OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient.the_actual_radius_preserving_normal_uniformizer_is_the_same_open_integer_deck_quotient
      ν hν
  let C := S.atlas.charts s
  let c := C.chart.chart
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let Φ := ASDGeometry.uniformizingMap G ν C.chart
  let F := ASDGeometry.normalUniformizingCoordinates ν
  let x₀ := c.symm (Completion.surfaceMap disk s)
  let deck := ASDAdjoint.deckCoordinates ν
  obtain ⟨hx₀, _, hΦ₀, Γ, _, _, hj, hΓ, _, _⟩ :=
    OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck
      S s
  have hCenter : Φ x₀ = Completion.surfaceMap disk s := hΦ₀
  have hFixed (j : ℤ) : deck j x₀ = x₀ := by
    obtain ⟨γ, hγ, _⟩ := hj j
    exact (hγ x₀).symm.trans (hΓ γ).1
  have hDist (j : ℤ) (z : V) : dist (deck j z) x₀ = dist z x₀ := by
    obtain ⟨γ, hγ, _⟩ := hj j
    calc
      dist (deck j z) x₀ = dist (γ.val.1 z) (γ.val.1 x₀) :=
        congrArg₂ dist (hγ z).symm (hΓ γ).1.symm
      _ = dist z x₀ := γ.val.1.isometry.dist_eq z x₀
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
  have hFSource : MapsTo F U c.source := fun _ hz => hz
  have hΦCont : ContinuousOn Φ U :=
    c.continuousOn.comp hFCont.continuousOn hFSource
  let T := U ∩ Φ ⁻¹' Ω
  have hT : IsOpen T := hΦCont.isOpen_inter_preimage hU hΩ
  have hxT : x₀ ∈ T := by
    refine ⟨hx₀, ?_⟩
    change Φ x₀ ∈ Ω
    rwa [hCenter]
  obtain ⟨r, hr, hrBound, hShell⟩ := smallerClosedBall hT hxT (hAxisRadius s hs)
  let shell := Metric.closedBall x₀ r
  let ball := Metric.ball x₀ r
  have hShellU : shell ⊆ U := hShell.trans inter_subset_left
  have hShellΩ : MapsTo Φ shell Ω := fun _ hz => (hShell hz).2
  have hBallU : ball ⊆ U := Metric.ball_subset_closedBall.trans hShellU
  have hDistFiber (z y : V) (hz : z ∈ U) (hy : y ∈ U) (he : Φ y = Φ z) :
      dist z x₀ = dist y x₀ := by
    have hF : F y = F z := c.injOn (hFSource hy) (hFSource hz) he
    obtain ⟨j, hj⟩ := (hFOrbit z y).mp hF
    rw [hj, hDist]
  have hPreBall (z : V) (hz : z ∈ U) : Φ z ∈ Φ '' ball ↔ z ∈ ball := by
    constructor
    · rintro ⟨y, hy, he⟩
      exact Metric.mem_ball.mpr ((hDistFiber z y hz (hBallU hy) he).trans_lt
        (Metric.mem_ball.mp hy))
    · exact fun hz' => ⟨z, hz', rfl⟩
  have hPreShell (z : V) (hz : z ∈ U) : Φ z ∈ Φ '' shell ↔ z ∈ shell := by
    constructor
    · rintro ⟨y, hy, he⟩
      exact Metric.mem_closedBall.mpr ((hDistFiber z y hz (hShellU hy) he).trans_le
        (Metric.mem_closedBall.mp hy))
    · exact fun hz' => ⟨z, hz', rfl⟩
  have hWOpen : IsOpen (Φ '' ball) := by
    change IsOpen ((c ∘ F) '' ball)
    rw [image_comp (c : V → M) F ball]
    exact c.isOpen_image_of_subset_source (hFOpen _ Metric.isOpen_ball) (by
      rintro _ ⟨z, hz, rfl⟩
      exact hBallU hz)
  obtain ⟨hCompact, hClosure⟩ := compactImageWindow (hΦCont.mono hShellU) hShellΩ
  refine ⟨Φ '' ball, ⟨x₀, Metric.mem_ball_self hr, hΦ₀⟩, hWOpen, hClosure,
    s, r, hs, hr, hrBound, hx₀, hΦ₀, hFixed, hShellU, rfl, hCompact, ?_,
    hPreBall, hPreShell, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hShellΩ hz
  · intro f _ _ hfSupport hfLift
    have hDeckU (j : ℤ) (z : V) : deck j z ∈ U ↔ z ∈ U := by
      change F (deck j z) ∈ c.source ↔ F z ∈ c.source
      have hF : F (deck j z) = F z := (hFOrbit z (deck j z)).mpr ⟨j, rfl⟩
      rw [hF]
    refine extendSupportedLift hU Metric.isClosed_closedBall hShellU (hfLift s).1
      ?_ hDeckU (fun j z hz => (hfLift s).2 j hz)
    intro z hz hzShell
    apply image_eq_zero_of_notMem_tsupport
    intro hsupport
    exact hzShell (Metric.ball_subset_closedBall ((hPreBall z hz).mp (hfSupport hsupport)))

set_option linter.style.haveILetI false in
theorem the_actual_ordinary_and_axis_windows_cover_the_same_compact_strip_with_original_profiles :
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
  intro hν hGeom SmoothLift V A Ω hA hΩ hAΩ L rOrd rAxis hOrdRadius hAxisRadius
    RegularWindow AxisWindow
  have hLocal (x : M) (hx : x ∈ A) :
      ∃ W : Set M, x ∈ W ∧ IsOpen W ∧ closure W ⊆ Ω ∧
        (RegularWindow W ∨ AxisWindow W) := by
    by_cases hAxisPoint : x ∈ range (Completion.surfaceMap disk)
    · obtain ⟨s, rfl⟩ := hAxisPoint
      obtain ⟨W, hxW, hW, hClosure, hAxisW⟩ := actualAxisWindow S hν Ω rAxis hΩ hAxisRadius s (hAΩ hx)
      exact ⟨W, hxW, hW, hClosure, Or.inr hAxisW⟩
    · let a : P := ⟨x, hAxisPoint⟩
      obtain ⟨W, hxW, hW, hClosure, hRegularW⟩ := actualRegularWindow S Ω L rOrd hΩ hOrdRadius a (hAΩ hx)
      exact ⟨W, hxW, hW, hClosure, Or.inl hRegularW⟩
  obtain ⟨N, W, hWindows, hCover⟩ := finiteWindows hA hLocal
  exact ⟨N, W, hWindows, hCover,
    OriginalASDActualCompactEndWindowsHaveAnOrbifoldPartition.the_same_actual_compact_windows_admit_a_finite_partition_smooth_in_every_original_axis_cover
      S hν hGeom A hA N W (fun i => (hWindows i).1) hCover⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDEndAnalyticWindowsCarryTheirActualFiniteCutoffCover
