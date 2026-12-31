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

namespace KnotHolonomy.ProofExecution20261113.OriginalEverySmallPreferredEndPatchExtendsAllItsSmoothFunctionsAtOnceWithTheActualZeroSlots

universe u

theorem one_bump_inside_a_regular_chart_lifts_every_local_smooth_value_to_a_global_smooth_native_zero_tensor :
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
      ∀ W : Set X, IsOpen W → (0 : X) ∈ W → W ⊆ U →
        ∃ D : Set X, IsOpen D ∧ (0 : X) ∈ D ∧ D ⊆ W ∧
          ∀ f : X → F, ContDiffOn ℝ ∞ f W →
            ∃ a : T 0, CovariantSobolev.SmoothTensor F a ∧ EqOn (get a) f D := by
  intro Knot disk ν omega S G E H P X F V T p χ e ctr q U get
  let := G.ambientCharts
  let := G.ambientManifold
  let := H.fiberBundle
  let := H.vectorBundle
  let := H.smoothBundle
  have hp : p ∈ χ.source := mem_extChartAt_source p
  have he : p ∈ e.baseSet := mem_baseSet_trivializationAt F V p
  have hc : ContDiff ℝ ∞ ctr := contDiff_const.add contDiff_id
  have hq0 : q 0 = p := by
    change χ.symm (χ p + 0) = p
    rw [add_zero, χ.left_inv hp]
  have hU : IsOpen U := by
    unfold U
    apply IsOpen.preimage hc.continuous
    exact (continuousOn_extChartAt_symm (I := 𝓡 4) p).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓡 4) p) e.open_baseSet
  have hz : (0 : X) ∈ U := by
    change ctr 0 ∈ χ.target ∧ q 0 ∈ e.baseSet
    rw [hq0]
    exact ⟨by simpa only [ctr, add_zero] using χ.map_source hp, he⟩
  have hq : ∀ y ∈ U, ContMDiffAt 𝓘(ℝ, X) (𝓡 4) ∞ q y := by
    intro y hy
    have ht : ctr y ∈ χ.target := hy.1
    have hi := (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) p (ctr y) ht).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) p).mem_nhds ht)
    exact hi.comp y (hc.contDiffAt.contMDiffAt)
  refine ⟨hU, hz, ?_, ?_⟩
  · intro a ha
    let σ : (x : P) → V x := fun x => a x Fin.elim0
    have hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
        (fun x => (⟨x, σ x⟩ : TotalSpace F V)) Set.univ := by
      exact (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H a).mp
        ha Set.univ isOpen_univ (fun j _ => Fin.elim0 j) (fun j => Fin.elim0 j)
    have ht := (e.contMDiffOn_section_iff (s := σ) e.open_baseSet (Subset.refl _)).mp
      (hs.mono (Set.subset_univ _))
    intro y hy
    have hb : q y ∈ e.baseSet := hy.2
    have h := ((ht _ hb).contMDiffAt (e.open_baseSet.mem_nhds hb)).comp y (hq y hy)
    apply (h.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hU.mem_nhds hy] with z hz'
    exact e.continuousLinearMapAt_apply_of_mem ℝ (show q z ∈ e.baseSet from hz'.2) _
  · intro W hW hw hWU
    let r := fun x : P => χ x - χ p
    have hr : ∀ x ∈ χ.source, ContMDiffAt (𝓡 4) 𝓘(ℝ, X) ∞ r x := by
      intro x hx
      have hx' : x ∈ (chartAt X p).source := by
        simpa only [χ, extChartAt_source] using hx
      have hd : ContDiff ℝ ∞ (fun z : X => z - χ p) := contDiff_id.sub contDiff_const
      exact hd.contDiffAt.contMDiffAt.comp x
        (contMDiffAt_extChartAt' (I := 𝓡 4) (x := p) (n := ∞) hx')
    have hrp : r p ∈ W := by simpa only [r, sub_self] using hw
    obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) p).mem_iff.mp
      (show χ.source ∩ e.baseSet ∩ r ⁻¹' W ∈ 𝓝 p from
        inter_mem (inter_mem ((isOpen_extChartAt_source (I := 𝓡 4) p).mem_nhds hp)
          (e.open_baseSet.mem_nhds he)) ((hr p hp).continuousAt (hW.mem_nhds hrp)))
    have h1 : ∀ᶠ y in 𝓝 (0 : X), b (q y) = 1 := by
      have ht : Tendsto q (𝓝 (0 : X)) (𝓝 p) := by
        rw [← hq0]
        exact (hq 0 hz).continuousAt
      exact ht.eventually b.eventuallyEq_one
    obtain ⟨D, hD, ho, h0⟩ := mem_nhds_iff.mp (show W ∩ {y | b (q y) = 1} ∈ 𝓝 (0 : X) from
      inter_mem (hW.mem_nhds hw) h1)
    refine ⟨D, ho, h0, fun y hy => (hD hy).1, ?_⟩
    intro f hf
    let σ : (x : P) → V x := fun x => e.symm x (f (r x))
    let τ : (x : P) → V x := fun x => b x • σ x
    have hs : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
        (fun x => (⟨x, τ x⟩ : TotalSpace F V)) := by
      intro x
      by_cases hx : x ∈ tsupport b
      · obtain ⟨⟨hc', he'⟩, hw'⟩ := hb hx
        have hf' := ((hf (r x) hw').contDiffAt (hW.mem_nhds hw')).contMDiffAt.comp x (hr x hc')
        apply b.contMDiffAt.smul_section (s := σ)
        apply (e.contMDiffAt_section_iff (s := σ) he').mpr
        apply hf'.congr_of_eventuallyEq
        filter_upwards [e.open_baseSet.mem_nhds he'] with z hz'
        exact congrArg Prod.snd (e.apply_mk_symm hz' (f (r z)))
      · have hzero : ∀ᶠ y in 𝓝 x, b y = 0 := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
          have hnot : y ∉ Function.support b := fun h => hy (subset_closure h)
          simpa only [Function.mem_support, not_not] using hnot
        apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := F)
          (E := V) (n := ∞) ℝ).congr_of_eventuallyEq
        filter_upwards [hzero] with y hy
        change b y = 0 at hy
        simp only [τ, hy, zero_smul, Bundle.zeroSection]
    let a : T 0 := fun x => ContinuousMultilinearMap.constOfIsEmpty ℝ
      (fun _ : Fin 0 => TangentSpace (𝓡 4) x) (τ x)
    refine ⟨a, (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H a).mpr ?_, ?_⟩
    · intro A _ Y _
      exact hs.contMDiffOn
    · intro y hy
      have hu := hWU (hD hy).1
      have hby : b (q y) = 1 := (hD hy).2
      have hey : q y ∈ e.baseSet := hu.2
      have hyq : r (q y) = y := by
        change χ (χ.symm (ctr y)) - χ p = y
        rw [χ.right_inv hu.1]
        exact add_sub_cancel_left _ _
      change e.continuousLinearMapAt ℝ (q y) (b (q y) • e.symm (q y) (f (r (q y)))) = f y
      rw [hby, one_smul, hyq, e.continuousLinearMapAt_apply_of_mem ℝ hey, e.apply_mk_symm hey]

end KnotHolonomy.ProofExecution20261113.OriginalEverySmallPreferredEndPatchExtendsAllItsSmoothFunctionsAtOnceWithTheActualZeroSlots
