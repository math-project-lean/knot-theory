import KnotHolonomy.ProofExecution20261113.OriginalTheSameFiniteLiftedPatchTransfersEveryStrongOrderedWordToThePhysicalCovariantSlots
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisPhysicalWeakJets

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
open OriginalTheSameFiniteLiftedPatchTransfersEveryStrongOrderedWordToThePhysicalCovariantSlots
set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualSmoothOrbifoldCoreBoundsEachSlotOfTheSameClosedPhysicalConnection

universe u

theorem the_same_smooth_native_orbifold_estimate_controls_the_unweighted_jet_of_each_actual_completed_connection :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let b := ASDDomains.coefficientBasis
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A₀ D₀ 1 k
    let embed := ASDDomains.jetMap E J S.atlas g μ A₀ D₀ 1 k
    let X := originalNativeSobolevSubmodule S 1 k
    let x := fun a : S.Configuration => (⟨a.val, by
      change a.val ∈ (X : Set (ASDDomains.JetSpace μ 1 k))
      rw [show (X : Set (ASDDomains.JetSpace μ 1 k)) = _ from
        originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k]
      exact a.property⟩ : X)
    let V := Model 4
    ∀ (U : Set P) (W K : Set V) (q : V → P) (c : ℝ≥0∞) (D : ℝ)
      (j : Fin (k+1)),
      let m := (volume : Measure V).restrict W
      let h := m.restrict K
      MeasurableSet U → IsCompact K →
      AEMeasurable q h → Measure.map q h ≪ μ → c ≠ ⊤ → 0 ≤ D →
      μ.restrict U ≤ c • Measure.map q h →
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (R : List (Fin 4) → X →L[ℝ] Lp F 2 m),
      (∀ (T : Core) (y : X), y.val = embed T → ∀ᵐ z ∂h,
        ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D₀.val b (fun _ => 1)
          T.val.val j.val (q z)‖ ≤ D * ∑ l : Fin (j.val+1), ∑ a : Fin l.val → Fin 4,
            ‖R (List.ofFn a) y z‖) →
      ∀ u : ℕ → S.Configuration,
        (∀ l : List (Fin 4), l.length ≤ j.val → ∀ z ∈ K, ∃ O : Set V, IsOpen O ∧ z ∈ O ∧
          ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m' ≥ N, ∀ n ≥ N,
            eLpNorm (fun y => R l (x (u m')) y - R l (x (u n)) y) 2 (m.restrict O) < ENNReal.ofReal ε) →
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m' ≥ N, ∀ n ≥ N,
          eLpNorm (fun p => (u m').val j p - (u n).val j p) 2 (μ.restrict U) < ENNReal.ofReal ε := by
  intro Knot disk ν omega S G P E J μ g b A₀ D₀
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel _
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro k Core embed X x V U W K q c D j m h hU hK hq hac hc hD hdom F nF sF R hcore u hu
  let s : Set X := {y | ∃ T : Core, y.val = embed T}
  have hX : (X : Set (ASDDomains.JetSpace μ 1 k)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ A₀ D₀ 1 k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k
  have hd : Dense s := by
    intro y
    have hy : y.val ∈ closure (range embed) := by
      change y.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ A₀ D₀ 1 k
      rw [← hX]
      exact y.property
    obtain ⟨a,ha,hl⟩ := mem_closure_iff_seq_limit.mp hy
    choose T hT using ha
    let w (n : ℕ) : X := ⟨a n, by
      change a n ∈ (X : Set (ASDDomains.JetSpace μ 1 k))
      rw [hX]
      exact subset_closure ⟨T n, hT n⟩⟩
    exact mem_closure_iff_seq_limit.mpr
      ⟨w, fun n => ⟨T n, (hT n).symm⟩, tendsto_subtype_rng.mpr hl⟩
  let B := fun i : Fin (k+1) =>
    CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 i.val
  let A : X →L[ℝ] Lp (B j) 2 μ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun i => Lp (B i) 2 μ) j).comp X.subtypeL
  refine the_actual_dense_native_comparison_and_every_small_lift_give_one_unweighted_local_cauchy_estimate
    j.val μ m U K q c D A R s hd hU hK hq hc hD hdom ?_ (fun n => x (u n)) hu
  intro y hy
  obtain ⟨T,hT⟩ := hy
  have hslot : (fun p : P => A y p) =ᵐ[μ]
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D₀.val b (fun _ => 1)
        T.val.val j.val := by
    change (fun p : P => y.val.ofLp j p) =ᵐ[μ] _
    rw [hT]
    exact (T.val.property.2 j).coeFn_toLp
  filter_upwards [ae_of_ae_map hq (hslot.filter_mono hac.ae_le), hcore T y hT] with z hz hb
  exact (congrArg (fun t : B j => ‖t‖) hz).le.trans hb

end KnotHolonomy.ProofExecution20261113.OriginalTheActualSmoothOrbifoldCoreBoundsEachSlotOfTheSameClosedPhysicalConnection
