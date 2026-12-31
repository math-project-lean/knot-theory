import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCokernelHasItsActualFullAxisDistribution
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDMetricVolumeHasFullSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure

noncomputable section
open Filter Set Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry Bundle KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm MeasureTheory Function KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff Manifold _root_.Topology BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 480000
set_option maxHeartbeats 26000000
open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameLocalCokernelRepresentativesGlueAcrossTheActualAtlas

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1396:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_852ab60a5984_B1396_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"


private theorem ae_on_local_open_cover {P I : Type*} [TopologicalSpace P]
    [MeasurableSpace P] (m : Measure P) {U : Set P} (hU : IsLindelof U)
    (V : I → Set P) (hOpen : ∀ i, IsOpen (V i)) (hCover : U ⊆ ⋃ i, V i)
    (Q : P → Prop) (hQ : ∀ i, ∀ᵐ x ∂m.restrict (V i), Q x) :
    ∀ᵐ x ∂m.restrict U, Q x := by
  obtain ⟨s, hs, hSub⟩ := hU.elim_countable_subcover V hOpen hCover
  have hAll : ∀ᵐ x ∂m.restrict (⋃ i ∈ s, V i), Q x :=
    (ae_restrict_biUnion_iff V hs Q).2 fun i _ => hQ i
  exact hAll.filter_mono (ae_mono (Measure.restrict_mono_set m hSub))

private theorem native_sections_eqOn_of_ae {P A : Type*} {F : P → Type*}
    [TopologicalSpace P] [TopologicalSpace A] [T2Space A] [MeasurableSpace P]
    [TopologicalSpace (TotalSpace A F)] [∀ p, TopologicalSpace (F p)] [FiberBundle A F]
    (m : Measure P) [Measure.IsOpenPosMeasure m] {W : Set P} (hW : IsOpen W)
    {f g : ∀ p, F p}
    (hf : ContinuousOn (fun p => (⟨p,f p⟩ : TotalSpace A F)) W)
    (hg : ContinuousOn (fun p => (⟨p,g p⟩ : TotalSpace A F)) W)
    (heq : ∀ᵐ p ∂m.restrict W, f p = g p) :
    ∀ q ∈ W, f q = g q := by
  intro q hq
  let e := trivializationAt A F q
  let O := W ∩ e.baseSet
  have hO : IsOpen O := hW.inter e.open_baseSet
  have hqO : q ∈ O := ⟨hq, mem_baseSet_trivializationAt A F q⟩
  let pf (p : P) : TotalSpace A F := ⟨p,f p⟩
  let pg (p : P) : TotalSpace A F := ⟨p,g p⟩
  have hfs : MapsTo pf O e.source := fun p hp => e.mem_source.mpr hp.2
  have hgs : MapsTo pg O e.source := fun p hp => e.mem_source.mpr hp.2
  have hfc : ContinuousOn (fun p => (e (pf p)).2) O :=
    continuous_snd.comp_continuousOn (e.continuousOn.comp (hf.mono inter_subset_left) hfs)
  have hgc : ContinuousOn (fun p => (e (pg p)).2) O :=
    continuous_snd.comp_continuousOn (e.continuousOn.comp (hg.mono inter_subset_left) hgs)
  have hae : (fun p => (e (pf p)).2) =ᵐ[m.restrict O] (fun p => (e (pg p)).2) := by
    filter_upwards [heq.filter_mono (ae_mono (Measure.restrict_mono_set m
      (inter_subset_left : O ⊆ W)))] with p hp
    exact congrArg (fun v => (e (⟨p,v⟩ : TotalSpace A F)).2) hp
  apply TotalSpace.mk_injective q
  apply e.injOn (hfs hqO) (hgs hqO)
  exact Prod.ext ((e.coe_fst (hfs hqO)).trans (e.coe_fst (hgs hqO)).symm)
    (Measure.eqOn_open_of_ae_eq hae hO hfc hgc hqO)

private theorem smooth_lift_of_local_ae_representatives {M A : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [SecondCountableTopology M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasurableSpace M] [BorelSpace M]
    (m : Measure M) [Measure.IsOpenPosMeasure m] {U : Set M} (raw : M → A)
    (hLocal : ∀ x ∈ U, ∃ (W : Set M) (f : M → A), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ContDiffOn ℝ ∞ f W ∧ f =ᵐ[m.restrict W] raw) :
    ∃ f : M → A, ContDiffOn ℝ ∞ f U ∧ f =ᵐ[m.restrict U] raw := by
  classical
  choose W localFiber hOpen hAt hSub hDiff hRead using fun x : U => hLocal x x.property
  let lift (x : M) := if hx : x ∈ U then localFiber ⟨x,hx⟩ x else raw x
  have hOverlap (i j : U) : EqOn (localFiber i) (localFiber j) (W i ∩ W j) := by
    have hi := (hRead i).filter_mono
      (ae_mono (Measure.restrict_mono_set m (inter_subset_left : W i ∩ W j ⊆ W i)))
    have hj := (hRead j).filter_mono
      (ae_mono (Measure.restrict_mono_set m (inter_subset_right : W i ∩ W j ⊆ W j)))
    exact Measure.eqOn_open_of_ae_eq (hi.trans hj.symm) ((hOpen i).inter (hOpen j))
      ((hDiff i).continuousOn.mono inter_subset_left) ((hDiff j).continuousOn.mono inter_subset_right)
  have hLiftOn (i : U) : EqOn lift (localFiber i) (W i) := by
    intro x hx
    let j : U := ⟨x, hSub i hx⟩
    change (if hx' : x ∈ U then localFiber ⟨x,hx'⟩ x else raw x) = localFiber i x
    rw [dite_eq_left (hSub i hx)]
    exact hOverlap j i ⟨hAt j, hx⟩
  refine ⟨lift, ?_, ?_⟩
  · intro x hx
    let j : U := ⟨x,hx⟩
    have hGerm : lift =ᶠ[𝓝 x] localFiber j := by
      filter_upwards [(hOpen j).mem_nhds (hAt j)] with y hy
      exact hLiftOn j hy
    exact (((hDiff j) x (hAt j)).contDiffAt ((hOpen j).mem_nhds (hAt j))).congr_of_eventuallyEq
      hGerm |>.contDiffWithinAt
  · apply ae_on_local_open_cover m (HereditarilyLindelofSpace.isLindelof U) W hOpen
    · intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩, hAt ⟨x,hx⟩⟩
    · intro i
      filter_upwards [ae_restrict_mem (μ := m) (hOpen i).measurableSet,hRead i] with x hx he
      exact (hLiftOn i hx).trans he

run_cmd recordBoundary "COUNTABLE_OPEN_GLUING_AND_CONTINUOUS_FIBER_UNIQUENESS"

set_option linter.style.haveILetI false in
theorem the_actual_local_smooth_representatives_glue_to_one_native_full_axis_scalar :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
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
  let E := S.bundle;
  let J := S.adjoint;
  let ad := ASDAdjoint.AdjointModel;
  let M := Model 4;
  let μ := S.measure;
  let vol := (volume : Measure M);
  let Tensor := ASDAdjoint.CovariantTensor E 0;
  let sec := fun (T : Tensor) (q : P) =>
    (⟨q,T q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E));
  S.GeometryConditions →
  ∀ v₀ : Tensor,
    (∀ q : P, ∃ (U : Set P) (vU : Tensor), IsOpen U ∧ q ∈ U ∧
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞ (sec vU) U ∧
      (∀ᵐ p : P ∂(μ.restrict U), vU p 0 = v₀ p 0)) →
    (∀ s : Completion.Surface d,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
      let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z;
      let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
      let mZ := (vol.comap (Subtype.val : Z → M)).withDensity
        (fun z => ENNReal.ofReal (ρ z.val));
      let raw : M → ad := by
        classical
        exact fun x => if h : x ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart then
          let z : Z := ⟨x,h⟩
          C.fiberIsometry z (v₀ (pc z) 0) else 0;
      Measure.IsOpenPosMeasure mZ ∧ Measure.QuasiMeasurePreserving pc mZ μ ∧
      (∀ x ∈ U, ∃ (W : Set M) (lift : M → ad),
        IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ ∞ lift W ∧
        lift =ᵐ[vol.restrict W] raw) ∧
      (∀ k : ℤ,
        MapsTo (ASDAdjoint.deckCoordinates ν k) U U ∧
        MeasurePreserving (ASDAdjoint.deckCoordinates ν k) (vol.restrict U) (vol.restrict U) ∧
        (fun x : M => raw (ASDAdjoint.deckCoordinates ν k x)) =ᵐ[vol.restrict U]
          (fun x => C.isotropy k (raw x)))) →
    ∃ v : Tensor,
      CovariantSobolev.SmoothTensor ad v ∧ ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 v ∧
      (∀ᵐ p : P ∂μ, v p 0 = v₀ p 0) ∧
      ∀ v' : Tensor, CovariantSobolev.SmoothTensor ad v' →
        (∀ᵐ p : P ∂μ, v' p 0 = v₀ p 0) → v' = v := by
  classical
  intro K d ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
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
  letI : BorelSpace P := ⟨rfl⟩
  intro E J ad M μ vol Tensor sec hGeom v₀ hNative hUniform
  letI : Measure.IsOpenPosMeasure μ :=
    OriginalASDMetricVolumeHasFullSupport.the_same_original_metric_volume_is_positive_on_every_nonempty_open_set
      G S.metricData.metric μ hGeom.volume
  choose U vU hOpen hAt hDiff hRead using hNative
  have hOverlap (i j : P) (q : P) (hq : q ∈ U i ∩ U j) : vU i q 0 = vU j q 0 := by
    have hi := (hRead i).filter_mono
      (ae_mono (Measure.restrict_mono_set μ (inter_subset_left : U i ∩ U j ⊆ U i)))
    have hj := (hRead j).filter_mono
      (ae_mono (Measure.restrict_mono_set μ (inter_subset_right : U i ∩ U j ⊆ U j)))
    have hEq : ∀ᵐ p ∂μ.restrict (U i ∩ U j), vU i p 0 = vU j p 0 := by
      filter_upwards [hi,hj] with p hp hq'
      exact hp.trans hq'.symm
    exact native_sections_eqOn_of_ae (A := ad) μ ((hOpen i).inter (hOpen j))
      ((hDiff i).continuousOn.mono inter_subset_left) ((hDiff j).continuousOn.mono inter_subset_right)
      hEq q hq
  let v : Tensor := fun q => vU q q
  have hSame (i : P) : EqOn (sec v) (sec (vU i)) (U i) := fun q hq =>
    congrArg (fun c => (⟨q,c⟩ : TotalSpace ad (ASDAdjoint.Fiber E)))
      (hOverlap q i q ⟨hAt q,hq⟩)
  have hvSec : ASDAdjoint.SmoothSection E J (fun p => v p 0) := by
    change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞ (sec v)
    intro q
    have hGerm : sec v =ᶠ[𝓝 q] sec (vU q) := by
      filter_upwards [(hOpen q).mem_nhds (hAt q)] with x hx
      exact hSame q hx
    exact (((hDiff q) q (hAt q)).contMDiffAt ((hOpen q).mem_nhds (hAt q))).congr_of_eventuallyEq hGerm
  have hv : CovariantSobolev.SmoothTensor ad v := original_scalar_smooth_tensor_of_section E J v hvSec
  have hvAE : ∀ᵐ p : P ∂μ, v p 0 = v₀ p 0 := by
    rw [← Measure.restrict_univ (μ := μ)]
    apply ae_on_local_open_cover μ isLindelof_univ U hOpen
    · intro q _
      exact mem_iUnion.mpr ⟨q,hAt q⟩
    · intro i
      filter_upwards [ae_restrict_mem (μ := μ) (hOpen i).measurableSet,hRead i] with q hq he
      exact (hOverlap q i q ⟨hAt q,hq⟩).trans he
  run_tac liftM (recordBoundary "SAME_PHYSICAL_SMOOTH_SCALAR_AND_ORIGINAL_ALMOST_EVERYWHERE_VALUE")
  refine ⟨v,hv,?_,hvAE,?_⟩
  · intro s
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G ν C.chart
    let O := ASDAdjoint.OffAxisSource (G := G) ν C.chart
    let Z := ↥O
    let pc (z : Z) := ASDAdjoint.coverPoint ν C.chart z
    let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s)
    let mZ := (vol.comap (Subtype.val : Z → M)).withDensity
      (fun z => ENNReal.ofReal (ρ z.val))
    let raw (x : M) : ad :=
      if h : x ∈ O then C.fiberIsometry ⟨x,h⟩ (v₀ (pc ⟨x,h⟩) 0) else 0
    obtain ⟨hPos,hPull,hLocal,hDeck⟩ := hUniform s
    letI : Measure.IsOpenPosMeasure mZ := hPos
    have hOSub : O ⊆ U := fun _ hz => hz.1
    obtain ⟨lift,hLift,hLiftAE⟩ := smooth_lift_of_local_ae_representatives vol raw hLocal
    let evaluation := (continuousMultilinearCurryFin0 ℝ M ad).toContinuousLinearEquiv.toContinuousLinearMap
    let physical (x : M) : ad := evaluation (originalActualOffAxisCoverTensor E J C 0 v x)
    have hReadPhysical (z : Z) : physical z.val = C.fiberIsometry z (v (pc z) 0) := by
      change originalActualOffAxisCoverTensor E J C 0 v z.val 0 = _
      rw [original_actual_off_axis_cover_tensor_full_value E J C 0 v z]
      exact congrArg (fun a => C.fiberIsometry z (v (pc z) a)) (Subsingleton.elim _ _)
    have hPhysical : ContinuousOn physical O :=
      evaluation.continuous.comp_continuousOn
        (original_actual_off_axis_cover_tensor_is_smooth E J (Nat.ne_of_gt C.positive_order) C 0 v hv).continuousOn
    have hFlat : (fun z : Z => lift z.val) =ᵐ[vol.comap (Subtype.val : Z → M)]
        (fun z : Z => raw z.val) :=
      (ae_restrict_iff_subtype C.offAxis_open.measurableSet).mp
        (hLiftAE.filter_mono (ae_mono (Measure.restrict_mono_set vol hOSub)))
    have hPullVal : ∀ᵐ z : Z ∂mZ, v (pc z) 0 = v₀ (pc z) 0 := hPull.ae hvAE
    have hLiftPhys : (fun z : Z => lift z.val) =ᵐ[mZ] fun z : Z => physical z.val := by
      filter_upwards [hFlat.filter_mono (withDensity_absolutelyContinuous _ _).ae_le,hPullVal] with z hz he
      change lift z.val = physical z.val
      rw [hz,hReadPhysical]
      unfold raw
      rw [dite_eq_left z.property]
      exact congrArg (C.fiberIsometry z) he.symm
    have hExact : ∀ z : Z, lift z.val = C.fiberIsometry z (v (pc z) 0) := by
      have he := Measure.eq_of_ae_eq hLiftPhys
        (continuousOn_iff_continuous_domRestrict.mp (hLift.continuousOn.mono hOSub))
        (continuousOn_iff_continuous_domRestrict.mp hPhysical)
      intro z
      exact (congrFun he z).trans (hReadPhysical z)
    have hEqDeck (k : ℤ) : EqOn (fun x => lift (ASDAdjoint.deckCoordinates ν k x))
        (fun x => C.isotropy k (lift x)) U := by
      obtain ⟨hMap,hPres,hRaw⟩ := hDeck k
      have hRotate : Continuous (ASDAdjoint.deckCoordinates ν k) := by
        unfold ASDAdjoint.deckCoordinates
        exact ASDGeometry.tangentialProjection.continuous.add
          (ASDGeometry.normalInclusion.continuous.comp
            ((KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.normalRotation
              (ASDAdjoint.deckCircle ν k)).continuous.comp ASDGeometry.normalProjection.continuous))
      have he : (fun x => lift (ASDAdjoint.deckCoordinates ν k x)) =ᵐ[vol.restrict U]
          (fun x => C.isotropy k (lift x)) := by
        filter_upwards [hPres.quasiMeasurePreserving.ae_eq_comp hLiftAE,hRaw,hLiftAE] with x h₁ h₂ h₃
        exact h₁.trans (h₂.trans (congrArg (C.isotropy k) h₃.symm))
      exact Measure.eqOn_open_of_ae_eq he C.uniformizing_open
        (hLift.continuousOn.comp hRotate.continuousOn hMap)
        ((C.isotropy k).continuous.comp_continuousOn hLift.continuousOn)
    let encode := (continuousMultilinearCurryFin0 ℝ M ad).symm.toContinuousLinearEquiv
    refine ⟨fun x => encode (lift x), encode.contDiff.comp_contDiffOn hLift,?_,?_⟩
    · intro z args
      change (continuousMultilinearCurryFin0 ℝ M ad).symm (lift z.val) args =
        C.fiberIsometry z (v (pc z) (fun i => ASDAdjoint.coverTangent ν C.chart z (args i)))
      rw [continuousMultilinearCurryFin0_symm_apply_apply,hExact]
      exact congrArg (fun a => C.fiberIsometry z (v (pc z) a)) (Subsingleton.elim _ _)
    · intro k z hz args
      change (continuousMultilinearCurryFin0 ℝ M ad).symm (lift (ASDAdjoint.deckCoordinates ν k z))
          (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (args i)) =
        C.isotropy k ((continuousMultilinearCurryFin0 ℝ M ad).symm (lift z) args)
      rw [continuousMultilinearCurryFin0_symm_apply_apply,continuousMultilinearCurryFin0_symm_apply_apply]
      exact hEqDeck k hz
  · intro v' hv' hv'AE
    have hSec' := original_smooth_scalar_tensor_section E J v' hv'
    have hPoint : ∀ q : P, v' q 0 = v q 0 := by
      have hAE : ∀ᵐ p ∂μ.restrict (univ : Set P), v' p 0 = v p 0 := by
        rw [Measure.restrict_univ]
        filter_upwards [hv'AE,hvAE] with p h₁ h₂
        exact h₁.trans h₂.symm
      exact fun q => native_sections_eqOn_of_ae (A := ad) μ isOpen_univ
        hSec'.continuous.continuousOn hvSec.continuous.continuousOn hAE q (mem_univ q)
    funext q
    apply ContinuousMultilinearMap.ext
    intro a
    rw [show a = 0 from Subsingleton.elim _ _]
    exact hPoint q

run_cmd recordBoundary "ACTUAL_FULL_AXIS_LIFT_AND_DECK_LAW"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameLocalCokernelRepresentativesGlueAcrossTheActualAtlas
