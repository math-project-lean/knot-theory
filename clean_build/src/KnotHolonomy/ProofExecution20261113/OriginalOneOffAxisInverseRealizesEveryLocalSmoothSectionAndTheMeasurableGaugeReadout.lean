import KnotHolonomy.ProofExecution20261113.OriginalEverySmallPreferredEndPatchExtendsAllItsSmoothFunctionsAtOnceWithTheActualZeroSlots
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
import KnotHolonomy.ProofExecution20261113.OriginalASDSameEndConnectionPreservesItsSmoothJets
import KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualNativeFrobeniusConnection
import KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.EndPositiveJetLimitRecovery
import KnotHolonomy.ProofExecution20261113.EndTensorBorelInverse
import KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 890000000
set_option maxRecDepth 85000
set_option synthInstance.maxHeartbeats 3500000
set_option synthInstance.maxSize 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open EndPositiveJetLimitRecovery EndTensorBorelReadout EndTensorBorelInverse
open EndHigherCovariantJets

set_option maxHeartbeats 1450000000
set_option maxRecDepth 160000
open OriginalEverySmallPreferredEndPatchExtendsAllItsSmoothFunctionsAtOnceWithTheActualZeroSlots
open private gauge_section_continuous from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine

namespace KnotHolonomy.ProofExecution20261113.OriginalOneOffAxisInverseRealizesEveryLocalSmoothSectionAndTheMeasurableGaugeReadout

universe u

theorem the_preferred_zero_tensor_is_measurable_and_all_smooth_functions_on_a_lift_extend_on_one_shared_patch :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let F := ASDWeightedGauge.EndModel
    let V := ASDWeightedGauge.EndFiber E
    let T := fun p : ℕ => CovariantSobolev.Tensor (n := 4) (V := V) p
    letI : MeasurableSpace P := borel _
    let R := fun a : T 0 => globalReadout E H S.metricData.metric standardEndBasis a
    (∀ γ : ASDWeightedGauge.ContinuousGauge E, Measurable (R (ASDWeightedGauge.gaugeTensor E γ))) ∧
    ∀ (p : P),
      let χ := extChartAt (𝓡 4) p
      let e := trivializationAt F V p
      let ctr := fun y : X => χ p + y
      let q := fun y => χ.symm (ctr y)
      let U := ctr ⁻¹' CovariantWeakSobolev.chartDomain (n := 4) F (V := V) p
      let get := fun (a : T 0) (y : X) =>
        e.continuousLinearMapAt ℝ (q y) (a (q y) Fin.elim0)
      IsOpen U ∧ (0 : X) ∈ U ∧
      (∀ a : T 0, CovariantSobolev.SmoothTensor F a → ContDiffOn ℝ ∞ (get a) U) ∧
      ∀ (x : X) (O : Set X) (φ ψ : X → X),
        IsOpen O → x ∈ O → φ x = 0 → ContDiffOn ℝ ∞ φ O →
        (∀ z ∈ O, ContDiffAt ℝ ∞ ψ (φ z) ∧ ψ (φ z) = z ∧
          ∀ᶠ y in 𝓝 (φ z), φ (ψ y) = y) →
        ∃ D : Set X, IsOpen D ∧ x ∈ D ∧ D ⊆ O ∧ φ '' D ⊆ U ∧
          ∀ f : X → F, ContDiffOn ℝ ∞ f O →
            ∃ a : T 0, CovariantSobolev.SmoothTensor F a ∧
              ∀ z ∈ D, get a (φ z) = f z := by
  intro Knot disk ν omega S G E H P X F V T R
  let := G.ambientCharts
  let := G.ambientManifold
  let := H.fiberBundle
  let := H.vectorBundle
  let := H.smoothBundle
  let : MeasurableSpace P := borel _
  let : BorelSpace P := ⟨rfl⟩
  constructor
  · intro γ
    let g := S.metricData.metric
    let A := ASDWeightedGauge.gaugeTensor E γ
    let σ := fun x : P => (⟨x, A x Fin.elim0⟩ : TotalSpace F V)
    have hσ : Continuous σ := gauge_section_continuous E γ
    suffices StronglyMeasurable (R A) from this.measurable
    change StronglyMeasurable (CountableBorelPatch.patch (U E H) (cover E H)
      (fun i => localMap E H g standardEndBasis i A))
    apply CountableBorelPatch.patch_stronglyMeasurable
    · intro i
      exact CountableChartCover.patches_measurable i
    intro i
    cases hc : CountableChartCover.centers (H := Model 4) (F := F) (V := V) i with
    | none =>
      simp [CountableBorelPatch.LocalMeasurable, localMap, hc]
    | some a =>
      let e := trivializationAt F V a
      let χ := extChartAt (𝓡 4) a
      have hpatch : ∀ q : U E H i, q.val ∈ χ.source ∧ q.val ∈ e.baseSet := by
        intro q
        obtain ⟨b, hb, hs, he⟩ := CountableChartCover.patches_membership i q.1 q.2
        rw [hc] at hb
        cases hb
        exact ⟨by simpa only [χ, extChartAt_source] using hs, he⟩
      have ht : Continuous (fun q : U E H i => (e (σ q.val)).2) := by
        rw [continuous_iff_continuousAt]
        intro q
        have hn : σ q.val ∈ e.source := e.mem_source.mpr (hpatch q).2
        have h : ContinuousAt (fun x : P => (e (σ x)).2) q.val :=
          ((e.continuousAt hn).comp hσ.continuousAt).snd
        exact h.comp (show ContinuousAt (fun z : U E H i => z.val) q from
          continuous_subtype_val.continuousAt)
      let I := TensorHSReadout.Index 4 ASDWeightedGauge.endCoefficientDimension 0
      let c := fun q : U E H i => fun k : I => ⟪(e (σ q.val)).2, standardEndBasis k.2⟫_ℝ
      have hcont : Continuous c := continuous_pi fun k => ht.inner (𝕜 := ℝ) continuous_const
      have hm : Measurable (fun q : U E H i => (WithLp.toLp 2 (c q) : EuclideanSpace ℝ I)) :=
        ((PiLp.continuous_toLp 2 (fun _ : I => ℝ)).comp hcont).measurable
      unfold CountableBorelPatch.LocalMeasurable
      have heq : (fun q : U E H i => localMap E H g standardEndBasis i A q.val) =
          (fun q : U E H i => (WithLp.toLp 2 (c q) : EuclideanSpace ℝ I)) := by
        funext q
        simp only [localMap, LinearMap.coe_mk, AddHom.coe_mk, hc]
        change localReadout E H g a standardEndBasis A (χ q.val) = _
        ext k
        change ⟪e.continuousLinearMapAt ℝ (χ.symm (χ q.val))
          (A (χ.symm (χ q.val)) Fin.elim0), standardEndBasis k.2⟫_ℝ =
          ⟪(e (σ q.val)).2, standardEndBasis k.2⟫_ℝ
        rw [χ.left_inv (hpatch q).1, e.continuousLinearMapAt_apply_of_mem ℝ (hpatch q).2]
      rw [heq]
      exact hm
  · intro p χ e ctr q U get
    obtain ⟨hU, hz, hread, hlift⟩ :=
      one_bump_inside_a_regular_chart_lifts_every_local_smooth_value_to_a_global_smooth_native_zero_tensor S p
    refine ⟨hU, hz, hread, ?_⟩
    intro x O φ ψ hO hx hφx hφ hinv
    have him : IsOpen (φ '' O) := by
      apply isOpen_iff_mem_nhds.mpr
      rintro _ ⟨z, hz', rfl⟩
      obtain ⟨hd, heq, hev⟩ := hinv z hz'
      have hψ : ψ (φ z) ∈ O := by rw [heq]; exact hz'
      filter_upwards [hd.continuousAt (hO.mem_nhds hψ), hev] with y hy hy'
      exact ⟨ψ y, hy, hy'⟩
    obtain ⟨B, hB, h0, hsub, hfun⟩ := hlift ((φ '' O) ∩ U) (him.inter hU)
      ⟨⟨x, hx, hφx⟩, hz⟩ inter_subset_right
    refine ⟨O ∩ φ ⁻¹' B, hφ.continuousOn.isOpen_inter_preimage hO hB,
      ⟨hx, show φ x ∈ B by rw [hφx]; exact h0⟩, inter_subset_left, ?_, ?_⟩
    · rintro _ ⟨z, hz', rfl⟩
      exact (hsub hz'.2).2
    · intro f hf
      have hcomp : ContDiffOn ℝ ∞ (f ∘ ψ) ((φ '' O) ∩ U) := by
        rintro _ ⟨⟨z, hz', rfl⟩, _⟩
        obtain ⟨hd, heq, -⟩ := hinv z hz'
        have hψ : ψ (φ z) ∈ O := by rw [heq]; exact hz'
        exact (((hf _ hψ).contDiffAt (hO.mem_nhds hψ)).comp _ hd).contDiffWithinAt
      obtain ⟨a, ha, heq⟩ := hfun (f ∘ ψ) hcomp
      refine ⟨a, ha, ?_⟩
      intro z hz'
      exact (heq hz'.2).trans (congrArg f (hinv z hz'.1).2.1)

end KnotHolonomy.ProofExecution20261113.OriginalOneOffAxisInverseRealizesEveryLocalSmoothSectionAndTheMeasurableGaugeReadout
