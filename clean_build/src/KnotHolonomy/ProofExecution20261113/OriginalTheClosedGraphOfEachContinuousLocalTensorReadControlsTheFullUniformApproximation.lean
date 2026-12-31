import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.ContinuousMap.Compact
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal NNReal BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4)
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheClosedGraphOfEachContinuousLocalTensorReadControlsTheFullUniformApproximation

universe u v

section Window

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Type v} [MeasurableSpace P] {μ : Measure P}
    {G F : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : X →L[ℝ] Lp G 2 μ) (K : Set E4)
    (q : E4 → P) (L : E4 → G →L[ℝ] F)

-- The two identities are pulled back only after they hold on the source.
private theorem pullback_operations
    (hq : ∀ p : P → Prop, (∀ᵐ a ∂μ, p a) →
      ∀ᵐ z ∂(volume.restrict K), p (q z)) :
    (∀ x y : X, ∀ᵐ z ∂(volume.restrict K),
      L z (J (x + y) (q z)) = L z (J x (q z)) + L z (J y (q z))) ∧
    (∀ (c : ℝ) (x : X), ∀ᵐ z ∂(volume.restrict K),
      L z (J (c • x) (q z)) = c • L z (J x (q z))) := by
  constructor
  · intro x y
    have ha : ∀ᵐ a ∂μ, J (x + y) a = J x a + J y a := by
      rw [map_add]
      exact Lp.coeFn_add (J x) (J y)
    have hb := hq (fun a => J (x + y) a = J x a + J y a) ha
    filter_upwards [hb] with z hz
    change J (x + y) (q z) = J x (q z) + J y (q z) at hz
    exact (congrArg (L z) hz).trans (map_add (L z) _ _)
  · intro c x
    have ha : ∀ᵐ a ∂μ, J (c • x) a = c • J x a := by
      rw [map_smul]
      exact Lp.coeFn_smul c (J x)
    have hb := hq (fun a => J (c • x) a = c • J x a) ha
    filter_upwards [hb] with z hz
    change J (c • x) (q z) = c • J x (q z) at hz
    exact (congrArg (L z) hz).trans (map_smul (L z) _ _)

-- Every continuous representative gives exactly the same restriction.
private theorem linear_restriction
    (hd : K ⊆ closure (interior K))
    (hq : ∀ p : P → Prop, (∀ᵐ a ∂μ, p a) →
      ∀ᵐ z ∂(volume.restrict K), p (q z))
    (hr : ∀ x, ∃ f : E4 → F, ContinuousOn f K ∧
      (f =ᵐ[volume.restrict K] fun z => L z (J x (q z)))) :
    ∃ T : X →ₗ[ℝ] C(↥K, F),
      ∀ (x : X) (g : E4 → F), ContinuousOn g K →
        (g =ᵐ[volume.restrict K] fun z => L z (J x (q z))) →
        ∀ z : ↥K, T x z = g z := by
  classical
  let f : X → E4 → F := fun x => Classical.choose (hr x)
  have hc (x : X) : ContinuousOn (f x) K :=
    (Classical.choose_spec (hr x)).1
  have he (x : X) : f x =ᵐ[volume.restrict K] fun z => L z (J x (q z)) :=
    (Classical.choose_spec (hr x)).2
  let R : X → C(↥K, F) := fun x => ⟨fun z => f x z, (hc x).domRestrict⟩
  have unique (x : X) (g : E4 → F) (hg : ContinuousOn g K)
      (hge : g =ᵐ[volume.restrict K] fun z => L z (J x (q z)))
      (z : ↥K) : R x z = g z :=
    Measure.eqOn_of_ae_eq ((he x).trans hge.symm) (hc x) hg hd z.property
  obtain ⟨hadd, hsmul⟩ := pullback_operations J K q L hq
  have add (x y : X) : R (x + y) = R x + R y := by
    have hsum : (fun z => f x z + f y z) =ᵐ[volume.restrict K]
        fun z => L z (J (x + y) (q z)) := by
      filter_upwards [he x, he y, hadd x y] with z hx hy hxy
      exact (congrArg₂ (· + ·) hx hy).trans hxy.symm
    apply ContinuousMap.ext
    intro z
    exact unique (x + y) _ ((hc x).add (hc y)) hsum z
  have smul (c : ℝ) (x : X) : R (c • x) = c • R x := by
    have hmul : (fun z => c • f x z) =ᵐ[volume.restrict K]
        fun z => L z (J (c • x) (q z)) := by
      filter_upwards [he x, hsmul c x] with z hx hcx
      exact (congrArg (fun a : F => c • a) hx).trans hcx.symm
    apply ContinuousMap.ext
    intro z
    exact unique (c • x) _ ((hc x).const_smul c) hmul z
  let T : X →ₗ[ℝ] C(↥K, F) :=
    { toFun := R
      map_add' := add
      map_smul' := smul }
  exact ⟨T, unique⟩

-- Neither measurability of the field of operators nor a bound on their
-- norms is needed for convergence at a fixed z.
private theorem read_subsequence
    (hq : ∀ p : P → Prop, (∀ᵐ a ∂μ, p a) →
      ∀ᵐ z ∂(volume.restrict K), p (q z))
    (s : ℕ → X) (x : X) (hs : Tendsto s atTop (𝓝 x)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ᵐ z ∂(volume.restrict K),
      Tendsto (fun i => L z (J (s (n i)) (q z))) atTop
        (𝓝 (L z (J x (q z)))) := by
  have hj : Tendsto (fun i => J (s i)) atTop (𝓝 (J x)) :=
    (J.continuous.tendsto x).comp hs
  obtain ⟨n, hn, ha⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hj).exists_seq_tendsto_ae
  refine ⟨n, hn, ?_⟩
  have hb := hq (fun a =>
    Tendsto (fun i => J (s (n i)) a) atTop (𝓝 (J x a))) ha
  filter_upwards [hb] with z hz
  exact ((L z).continuous.tendsto (J x (q z))).comp hz

-- A limit of continuous restrictions is itself a representative. The
-- extension outside K is used only to match the ambient function type.
private theorem limit_representative
    (hm : MeasurableSet K)
    (s : ℕ → X) (x : X)
    (T : X →ₗ[ℝ] C(↥K, F)) (g : C(↥K, F))
    (hg : Tendsto (T ∘ s) atTop (𝓝 g))
    (hs : ∀ i : ℕ, ∀ᵐ z ∂(volume.restrict K),
      ∀ hz : z ∈ K, T (s i) ⟨z, hz⟩ = L z (J (s i) (q z)))
    (n : ℕ → ℕ) (hn : StrictMono n)
    (ha : ∀ᵐ z ∂(volume.restrict K),
      Tendsto (fun i => L z (J (s (n i)) (q z))) atTop
        (𝓝 (L z (J x (q z))))) :
    ∃ f : E4 → F, ContinuousOn f K ∧
      (f =ᵐ[volume.restrict K] fun z => L z (J x (q z))) ∧
      ∀ z : ↥K, f z = g z := by
  classical
  let f : E4 → F := fun z => if h : z ∈ K then g ⟨z, h⟩ else 0
  have hf (z : ↥K) : f z = g z := by
    dsimp only [f]
    rw [dite_eq_left z.property]
  have hc : ContinuousOn f K := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun z : ↥K => f z)
    rw [show (fun z : ↥K => f z) = ⇑g from funext hf]
    exact g.continuous
  refine ⟨f, hc, ?_, hf⟩
  have hall : ∀ᵐ z ∂(volume.restrict K),
      ∀ i : ℕ, ∀ hz : z ∈ K, T (s i) ⟨z, hz⟩ = L z (J (s i) (q z)) :=
    ae_all_iff.mpr hs
  filter_upwards [ae_restrict_mem hm, hall, ha] with z hz hseq hlim
  let w : ↥K := ⟨z, hz⟩
  have hev : Continuous (fun b : C(↥K, F) => b w) :=
    continuous_eval_const w
  have hpoint : Tendsto (fun i => T (s (n i)) w) atTop (𝓝 (g w)) :=
    (hev.tendsto g).comp (hg.comp hn.tendsto_atTop)
  have heq : (fun i => T (s (n i)) w) =
      (fun i => L z (J (s (n i)) (q z))) :=
    funext fun i => hseq (n i) hz
  rw [heq] at hpoint
  exact (hf w).trans (tendsto_nhds_unique hpoint hlim)

private theorem restriction_graph
    (hm : MeasurableSet K)
    (hq : ∀ p : P → Prop, (∀ᵐ a ∂μ, p a) →
      ∀ᵐ z ∂(volume.restrict K), p (q z))
    (hr : ∀ x, ∃ f : E4 → F, ContinuousOn f K ∧
      (f =ᵐ[volume.restrict K] fun z => L z (J x (q z))))
    (T : X →ₗ[ℝ] C(↥K, F))
    (hT : ∀ (x : X) (f : E4 → F), ContinuousOn f K →
      (f =ᵐ[volume.restrict K] fun z => L z (J x (q z))) →
      ∀ z : ↥K, T x z = f z)
    (s : ℕ → X) (x : X) (g : C(↥K, F))
    (hs : Tendsto s atTop (𝓝 x))
    (hg : Tendsto (T ∘ s) atTop (𝓝 g)) :
    g = T x := by
  have he (i : ℕ) : ∀ᵐ z ∂(volume.restrict K),
      ∀ hz : z ∈ K, T (s i) ⟨z, hz⟩ = L z (J (s i) (q z)) := by
    obtain ⟨f, hc, hf⟩ := hr (s i)
    have heq := hT (s i) f hc hf
    filter_upwards [hf] with z hz
    intro h
    exact (heq ⟨z, h⟩).trans hz
  obtain ⟨n, hn, ha⟩ := read_subsequence J K q L hq s x hs
  obtain ⟨f, hc, hf, hfg⟩ :=
    limit_representative J K q L hm s x T g hg he n hn ha
  apply ContinuousMap.ext
  intro z
  exact (hfg z).symm.trans (hT x f hc hf z).symm

end Window

theorem the_actual_continuous_window_read_of_a_linear_zero_jet_is_uniformly_lipschitz_on_its_closed_domain :
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (P : Type v) [MeasurableSpace P] (μ : Measure P)
    (G F : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (J : X →L[ℝ] Lp G 2 μ) (K : Set E4) (q : E4 → P) (L : E4 → G →L[ℝ] F),
    let ν := (volume : Measure E4).restrict K
    let val := fun x z => L z (J x (q z))
    IsCompact K → K ⊆ closure (interior K) →
    (∀ p : P → Prop, (∀ᵐ a ∂μ, p a) → ∀ᵐ z ∂ν, p (q z)) →
    (∀ x, ∃ f : E4 → F, ContinuousOn f K ∧ (f =ᵐ[ν] val x)) →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x y : X) (f g : E4 → F), ContinuousOn f K → ContinuousOn g K →
      (f =ᵐ[ν] val x) → (g =ᵐ[ν] val y) →
      ∀ z ∈ K, ‖f z - g z‖ ≤ C * dist x y := by
  intro X _ _ _ P _ μ G F _ _ _ _ _ J K q L ν val hK hd hq hr
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  have hm : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨T, hT⟩ := linear_restriction J K q L hd hq hr
  have hc : Continuous T := by
    apply T.continuous_of_seq_closed_graph
    exact restriction_graph J K q L hm hq hr T hT
  let A : X →L[ℝ] C(↥K, F) := ⟨T, hc⟩
  refine ⟨‖A‖, norm_nonneg _, ?_⟩
  intro x y f g hfc hgc hfe hge z hz
  let w : ↥K := ⟨z, hz⟩
  have hx : A x w = f z := hT x f hfc hfe w
  have hy : A y w = g z := hT y g hgc hge w
  calc
    ‖f z - g z‖ = ‖A x w - A y w‖ := by rw [hx, hy]
    _ = ‖(A x - A y) w‖ := rfl
    _ ≤ ‖A x - A y‖ := ContinuousMap.norm_coe_le_norm _ w
    _ = ‖A (x - y)‖ := by rw [map_sub]
    _ ≤ ‖A‖ * ‖x - y‖ := A.le_opNorm _
    _ = ‖A‖ * dist x y := by rw [dist_eq_norm]

end KnotHolonomy.ProofExecution20261113.OriginalTheClosedGraphOfEachContinuousLocalTensorReadControlsTheFullUniformApproximation
