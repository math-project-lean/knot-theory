import KnotHolonomy.ProofExecution20261113.OriginalTwoSegmentsAvoidTheActualBranchedAxisWithoutIncreasingTheDistanceBound
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Instances.ENNReal.Lemmas

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Filter
open scoped Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDGeometry
open scoped NNReal
open KnotHolonomy.ProofExecution20261113.OriginalTwoSegmentsAvoidTheActualBranchedAxisWithoutIncreasingTheDistanceBound

namespace KnotHolonomy.ProofExecution20261113.OriginalAllBoundedRegularDerivativesGiveOneContinuousAxisRead

private theorem extend_to_closure {V : Set (Model 4)}
    {F : Type} [NormedAddCommGroup F] [CompleteSpace F]
    {f : Model 4 → F} {L : ℝ≥0} (hf : LipschitzOnWith L f V) :
    EqOn (extendFrom V f) f V ∧ ContinuousOn (extendFrom V f) (closure V) ∧
      LipschitzOnWith L (extendFrom V f) (closure V) := by
  have heq : EqOn (extendFrom V f) f V :=
    fun x hx => extendFrom_extends hf.continuousOn x hx
  have hc : ContinuousOn (extendFrom V f) (closure V) := by
    apply continuousOn_extendFrom (Subset.rfl : closure V ⊆ closure V)
    intro x hx
    have : (𝓝[V] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hC : Cauchy (𝓝[V] x) := cauchy_nhds.mono nhdsWithin_le_nhds
    exact CompleteSpace.complete (hC.map_of_le hf.uniformContinuousOn inf_le_right)
  have hl : LipschitzOnWith L (extendFrom V f) V := by
    intro x hx y hy
    rw [heq hx, heq hy]
    exact hf hx hy
  exact ⟨heq, hc, LipschitzOnWith.closure hc hl⟩

private theorem direct_bound {V : Set (Model 4)}
    (hturn : ∀ x ∈ V, ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
      ∃ y, segment ℝ x y ⊆ V ∧ segment ℝ y z ⊆ V ∧
        ‖y - x‖ + ‖z - y‖ ≤ ‖z - x‖ + ε)
    (A B : ℝ) (hB : 0 ≤ B) (x : Model 4) (hx : x ∈ V)
    (z : Model 4) (hz : z ∈ V)
    (h : ∀ y, segment ℝ x y ⊆ V → segment ℝ y z ⊆ V →
      A ≤ B * (‖y - x‖ + ‖z - y‖)) :
    A ≤ B * ‖z - x‖ := by
  have ht : Tendsto (fun ε : ℝ => B * (‖z - x‖ + ε)) (𝓝[>] 0)
      (𝓝 (B * (‖z - x‖ + 0))) :=
    tendsto_const_nhds.mul
      (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds))
  rw [add_zero] at ht
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨y, hxy, hyz, hlen⟩ := hturn x hx z hz ε hε
  exact (h y hxy hyz).trans (mul_le_mul_of_nonneg_left hlen hB)

theorem all_bounded_regular_derivatives_give_one_continuous_axis_read :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
      (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) (O : Set (Model 4)),
      IsOpen O → Convex ℝ O → O ⊆ ASDGeometry.uniformizingSource G ν C →
      let V := O ∩ ASDAdjoint.OffAxisSource (G := G) ν C
      (∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
        (f : Model 4 → F) (L : ℝ), 0 ≤ L →
        (∀ x ∈ V, DifferentiableAt ℝ f x) →
        (∀ x ∈ V, ∀ u : Model 4, ‖fderiv ℝ f x u‖ ≤ L * ‖u‖) →
        ∃ g : Model 4 → F, EqOn g f V ∧ ContinuousOn g (closure O) ∧
          (∀ x ∈ closure O, ∀ z ∈ closure O, ‖g z - g x‖ ≤ L * ‖z - x‖) ∧
          (∀ x ∈ O, ContinuousAt g x) ∧
          ∀ g' : Model 4 → F, EqOn g' f V → ContinuousOn g' (closure O) →
            EqOn g g' (closure O)) ∧
      ∀ A B : ℝ, 0 ≤ B → ∀ x ∈ V, ∀ z ∈ V,
        (∀ y, segment ℝ x y ⊆ V → segment ℝ y z ⊆ V →
          A ≤ B * (‖y - x‖ + ‖z - y‖)) → A ≤ B * ‖z - x‖ := by
  intro K d G ν C O hO hconv hU V
  obtain ⟨_, hdense, hturn, _, hsharp⟩ :=
    two_segments_avoid_the_actual_branched_axis_without_increasing_the_distance_bound
      ν C O hO hconv hU
  refine ⟨?_, direct_bound hturn⟩
  intro F instG instR instC f L hL hd hb
  have hopen : V ⊆ O := inter_subset_left
  have hcl : closure V = closure O :=
    Subset.antisymm (closure_mono hopen) (closure_minimal hdense isClosed_closure)
  have hbound : ∀ x ∈ V, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ L :=
    fun x hx => ⟨hd x hx, (fderiv ℝ f x).opNorm_le_bound hL (hb x hx)⟩
  have hLip : LipschitzOnWith ⟨L, hL⟩ f V := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx z hz
    change dist (f x) (f z) ≤ L * dist x z
    rw [dist_eq_norm, dist_eq_norm]
    exact hsharp f L hL hbound z hz x hx
  obtain ⟨heq, hc, hl⟩ := extend_to_closure hLip
  rw [hcl] at hc hl
  refine ⟨extendFrom V f, heq, hc, ?_, ?_, ?_⟩
  · intro x hx z hz
    have hdist : dist (extendFrom V f z) (extendFrom V f x) ≤ L * dist z x :=
      lipschitzOnWith_iff_dist_le_mul.mp hl z hz x hx
    rw [dist_eq_norm, dist_eq_norm] at hdist
    exact hdist
  · intro x hx
    exact (hc.mono subset_closure).continuousAt (hO.mem_nhds hx)
  · intro g' heq' hc'
    exact (heq.trans heq'.symm).of_subset_closure hc hc'
      (hopen.trans subset_closure) hcl.ge

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
      (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) (O : Set (Model 4)),
      IsOpen O → Convex ℝ O → O ⊆ ASDGeometry.uniformizingSource G ν C →
      let V := O ∩ ASDAdjoint.OffAxisSource (G := G) ν C
      (∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
        (f : Model 4 → F) (L : ℝ), 0 ≤ L →
        (∀ x ∈ V, DifferentiableAt ℝ f x) →
        (∀ x ∈ V, ∀ u : Model 4, ‖fderiv ℝ f x u‖ ≤ L * ‖u‖) →
        ∃ g : Model 4 → F, EqOn g f V ∧ ContinuousOn g (closure O) ∧
          (∀ x ∈ closure O, ∀ z ∈ closure O, ‖g z - g x‖ ≤ L * ‖z - x‖) ∧
          (∀ x ∈ O, ContinuousAt g x) ∧
          ∀ g' : Model 4 → F, EqOn g' f V → ContinuousOn g' (closure O) →
            EqOn g g' (closure O)) ∧
      ∀ A B : ℝ, 0 ≤ B → ∀ x ∈ V, ∀ z ∈ V,
        (∀ y, segment ℝ x y ⊆ V → segment ℝ y z ⊆ V →
          A ≤ B * (‖y - x‖ + ‖z - y‖)) → A ≤ B * ‖z - x‖ := all_bounded_regular_derivatives_give_one_continuous_axis_read

end KnotHolonomy.ProofExecution20261113.OriginalAllBoundedRegularDerivativesGiveOneContinuousAxisRead
