import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodySupportAndWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeCutoffRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineHomRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryRestrictedPeriodicRead

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodySupportAndWeakJets
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineTangentReturn
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryRestrictedPeriodicRead
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualCutoffPhysicalSupport
universe u

/-- The given original native cutoff has the required physical support in
all twelve value coordinates and all four derivative slots. The proof uses
its literal action on already admitted native cores, the actual inverse affine
chart, and closure of those same reads; no fresh return or frame measurability
is supplied or assumed. -/
theorem same_original_native_cutoff_has_its_actual_five_physical_slot_supports
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (a : ASDGeometry.Complement S.completion) (L : Model 4 ≃L[ℝ] Model 4)
      (O Kc : Set (Model 4)), IsOpen O → IsCompact Kc → Kc ⊆ O →
    let c := extChartAt (𝓡 4) a
    let coord := fun z : Model 4 => c a + L z
    let qMap := fun z : Model 4 => c.symm (coord z)
    (∀ z ∈ O, coord z ∈ c.target) →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (hSX : (SX : Set _) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1)
      (J : SX →L[ℝ] OrdinaryWindowL2 O)
      (D : Fin 4 → SX →L[ℝ] OrdinaryWindowL2 O),
      (∀ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference S.nativeAdjoint 1,
        let x := actualOriginalCoreInSourceSubmodule S 1 SX hSX b
        let f := fun z => affineBodyHomRead L
          (anchoredHomRead ASDAdjoint.AdjointModel a b.val.val (coord z))
        ((fun z => J x z) =ᵐ[(volume : Measure (Model 4)).restrict O] f) ∧
          ∀ i : Fin 4, (fun z => D i x z) =ᵐ[(volume : Measure (Model 4)).restrict O]
            fun z => fderiv ℝ f z (EuclideanSpace.single i 1)) →
    ∀ (χ : ASDGeometry.Complement S.completion → ℝ),
      tsupport χ ⊆ qMap '' Kc →
    ∀ (M : SX →L[ℝ] SX),
      (∀ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference S.nativeAdjoint 1,
        ∃ bχ : ASDLinearization.InputCore S.bundle S.adjoint S.atlas
            S.metricData.metric S.measure S.reference S.nativeAdjoint 1,
          bχ.val.val = (fun q => χ q • b.val.val q) ∧
          M (actualOriginalCoreInSourceSubmodule S 1 SX hSX b) =
            actualOriginalCoreInSourceSubmodule S 1 SX hSX bχ) →
      ∀ x : SX, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
        z ∉ Kc → J (M x) z = 0 ∧ ∀ i : Fin 4, D i (M x) z = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let P := ASDGeometry.Complement S.completion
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
  intro a L O Kc hO hKc hKO c coord qMap hTarget SX hSX J D hRead χ hχ M hCutoff
  let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint 1
  let up : Core → SX := actualOriginalCoreInSourceSubmodule S 1 SX hSX
  have hDense : DenseRange up := actual_original_core_in_source_submodule_denseRange S 1 SX hSX
  have hInjective : Set.InjOn qMap O := by
    intro x hx y hy hxy
    have hX := actual_affine_chart_inverse_has_its_same_coordinate a L x (hTarget x hx)
    have hY := actual_affine_chart_inverse_has_its_same_coordinate a L y (hTarget y hy)
    have h := congrArg (fun q => L.symm (c q - c a)) hxy
    exact hX.symm.trans (h.trans hY)
  have hCoreSupport (b : Core) :
      ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
        z ∉ Kc → J (M (up b)) z = 0 ∧ ∀ i : Fin 4, D i (M (up b)) z = 0 := by
    obtain ⟨bχ, hTensor, hM⟩ := hCutoff b
    let f := fun z => affineBodyHomRead L
      (anchoredHomRead ASDAdjoint.AdjointModel a bχ.val.val (coord z))
    have hFzero (z : Model 4) (hz : z ∈ O) (hn : z ∉ Kc) : f z = 0 := by
      have hNotSupport : qMap z ∉ tsupport χ := by
        intro hq
        obtain ⟨w, hw, hEq⟩ := hχ hq
        have hwz : w = z := hInjective (hKO hw) hz hEq
        exact hn (hwz ▸ hw)
      have hχzero : χ (qMap z) = 0 := image_eq_zero_of_notMem_tsupport hNotSupport
      have hTzero : bχ.val.val (qMap z) = 0 := by
        have hAt := congrFun hTensor (qMap z)
        change bχ.val.val (qMap z) = χ (qMap z) • b.val.val (qMap z) at hAt
        rw [hχzero] at hAt
        exact hAt.trans (zero_smul ℝ (b.val.val (qMap z)))
      have hHomZero :
          anchoredHomRead ASDAdjoint.AdjointModel a bχ.val.val (coord z) = 0 := by
        apply ContinuousLinearMap.ext
        intro v
        change (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).continuousLinearMapAt
          ℝ (qMap z)
            (bχ.val.val (qMap z) (fun _ =>
              (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).symmL ℝ (qMap z) v)) = 0
        rw [hTzero]
        change (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).continuousLinearMapAt
          ℝ (qMap z) 0 = 0
        exact map_zero _
      exact (congrArg (affineBodyHomRead L) hHomZero).trans (map_zero _)
    have hFderiv (z : Model 4) (hz : z ∈ O) (hn : z ∉ Kc) : fderiv ℝ f z = 0 := by
      have hLocalZero : f =ᶠ[𝓝 z] (fun _ => (0 : BodyValue)) := by
        filter_upwards [hO.mem_nhds hz, hKc.isClosed.isOpen_compl.mem_nhds hn] with w hwO hwK
        exact hFzero w hwO hwK
      rw [hLocalZero.fderiv_eq]
      simp
    change M (up b) = up bχ at hM
    rw [hM]
    have hReads := hRead bχ
    filter_upwards [ae_restrict_mem hO.measurableSet, hReads.1,
      Filter.eventually_all.mpr hReads.2] with z hz hJ hD
    intro hn
    refine ⟨hJ.trans (hFzero z hz hn), ?_⟩
    intro i
    rw [hD i, hFderiv z hz hn]
    rfl
  have hValue (x : SX) : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
      z ∉ Kc → J (M x) z = 0 := by
    apply same_continuous_L2_read_retains_the_dense_core_support
      ((volume : Measure (Model 4)).restrict O) up hDense
      (fun y => J (M y)) (J.continuous.comp M.continuous) Kc ?_ x
    intro b
    filter_upwards [hCoreSupport b] with z hz
    exact fun hn => (hz hn).1
  have hDerivative (x : SX) (i : Fin 4) :
      ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O, z ∉ Kc → D i (M x) z = 0 := by
    apply same_continuous_L2_read_retains_the_dense_core_support
      ((volume : Measure (Model 4)).restrict O) up hDense
      (fun y => D i (M y)) ((D i).continuous.comp M.continuous) Kc ?_ x
    intro b
    filter_upwards [hCoreSupport b] with z hz
    exact fun hn => (hz hn).2 i
  intro x
  filter_upwards [hValue x, Filter.eventually_all.mpr (hDerivative x)] with z hz hdz
  exact fun hn => ⟨hz hn, fun i => hdz i hn⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualCutoffPhysicalSupport
