import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Transform
import Mathlib.Tactic

/-
GG14 write/fix-owned production prefix. The original coefficient is selected
by hS.coverConnection in GG13. No flatness or desired ODE solution, smooth
flow, inverse transport, or all-direction parallel frame is a premise.
This prefix binds coordinate-path operators on the full native chart;
constructing their parameter-dependent transports remains this unit's task.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDAdjoint

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- One actual coordinate segment, based at the preceding coordinate vertex.
The clock is displacement in that coordinate, not an angular logarithm. -/
def coordinatePath (z : Model 4) (k : Fin 4) (t : ℝ) : Model 4 :=
  z + t • EuclideanSpace.basisFun (Fin 4) ℝ k

@[simp] theorem coordinatePath_zero (z : Model 4) (k : Fin 4) :
    coordinatePath z k 0 = z := by simp [coordinatePath]

theorem coordinatePath_smooth (k : Fin 4) :
    ContDiff ℝ ∞ (fun zt : Model 4 × ℝ => coordinatePath zt.1 k zt.2) :=
  contDiff_fst.add (contDiff_snd.smul contDiff_const)

theorem coordinatePath_hasDerivAt (z : Model 4) (k : Fin 4) (t : ℝ) :
    HasDerivAt (coordinatePath z k) (EuclideanSpace.basisFun (Fin 4) ℝ k) t := by
  unfold coordinatePath
  convert (hasDerivAt_const t z).add
    ((hasDerivAt_id t).smul_const (EuclideanSpace.basisFun (Fin 4) ℝ k)) using 1 <;> simp
  ext s
  rfl

/-- All parameters for which the ACTUAL full cover chart contains the path point. -/
def coordinateParameterDomain (p : Completion.Surface d) (k : Fin 4) :
    Set (Model 4 × ℝ) :=
  (fun zt => coordinatePath zt.1 k zt.2) ⁻¹'
    ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart

/-- The literal coefficient of the parallel transport equation dF=-B(v)F. -/
def coordinateCoefficient (hS : S.GeometryConditions) (p : Completion.Surface d)
    (k : Fin 4) (zt : Model 4 × ℝ) : ActualModelEnd :=
  -(actualReferenceCoverCoefficients S hS p (coordinatePath zt.1 k zt.2)
    (EuclideanSpace.basisFun (Fin 4) ℝ k))

theorem coordinateCoefficient_smooth (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) :
    ContDiffOn ℝ ∞ (coordinateCoefficient S hS p k)
      (coordinateParameterDomain S p k) := by
  have h := (actualReferenceCoverCoefficients_smooth S hS p).comp
    (coordinatePath_smooth k).contDiffOn
    (by intro zt hzt; exact hzt)
  exact (h.clm_apply contDiffOn_const).neg

/-- Actual endomorphism-valued linear ODE on frames, not a free matrix model. -/
def coordinateOperator (hS : S.GeometryConditions) (p : Completion.Surface d)
    (k : Fin 4) (zt : Model 4 × ℝ) : ActualModelEnd →L[ℝ] ActualModelEnd :=
  ContinuousLinearMap.compL ℝ AdjointModel AdjointModel AdjointModel
    (coordinateCoefficient S hS p k zt)

@[simp] theorem coordinateOperator_apply (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (zt : Model 4 × ℝ) (F : ActualModelEnd) :
    coordinateOperator S hS p k zt F =
      (coordinateCoefficient S hS p k zt).comp F := rfl

/-- The actual frame vector field is globally Lipschitz in the frame state at
fixed path parameters. This is proved from its constructed linear operator. -/
theorem coordinateOperator_lipschitz (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (zt : Model 4 × ℝ) :
    LipschitzWith ‖coordinateOperator S hS p k zt‖₊
      (coordinateOperator S hS p k zt) :=
  (coordinateOperator S hS p k zt).lipschitz

/-- The actual coefficient induces a smooth family of frame operators on its
full native parameter domain, including the branch axis. -/
theorem coordinateOperator_smooth (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) :
    ContDiffOn ℝ ∞ (coordinateOperator S hS p k)
      (coordinateParameterDomain S p k) := by
  exact (ContinuousLinearMap.compL ℝ AdjointModel AdjointModel AdjointModel).contDiff.comp_contDiffOn
    (coordinateCoefficient_smooth S hS p k)

/-- Construct the Picard data from a genuine linear coefficient bound. These
are explicit finite interval/radius inequalities, not solution hypotheses. -/
theorem linearFrame_picard {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → E →L[ℝ] E) {l u : ℝ} (t₀ : Icc l u) (F₀ : E) (a r K : NNReal)
    (hA : ContinuousOn A (Icc l u))
    (hK : ∀ t ∈ Icc l u, ‖A t‖ ≤ (K : ℝ))
    (hsize : (K : ℝ) * (‖F₀‖ + a) * max (u - t₀) ((t₀ : ℝ) - l) ≤ a - r) :
    IsPicardLindelof (fun t F => A t F) t₀ F₀ a r (K * (‖F₀‖₊ + a)) K := by
  constructor
  · intro t ht
    exact ((A t).lipschitzWith.weaken (by exact_mod_cast hK t ht)).lipschitzOnWith
  · intro F hF
    exact hA.clm_apply continuousOn_const
  · intro t ht F hF
    have hF' : ‖F - F₀‖ ≤ (a : ℝ) := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hF
    have hFn : ‖F‖ ≤ ‖F₀‖ + a := by
      calc
        ‖F‖ = ‖(F - F₀) + F₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖F - F₀‖ + ‖F₀‖ := norm_add_le _ _
        _ ≤ ‖F₀‖ + a := by linarith
    calc
      ‖A t F‖ ≤ ‖A t‖ * ‖F‖ := (A t).le_opNorm F
      _ ≤ (K : ℝ) * (‖F₀‖ + a) := mul_le_mul (hK t ht) hFn (norm_nonneg _) K.2
      _ = ↑(K * (‖F₀‖₊ + a)) := by simp
  · simpa using hsize

/-- Actual coordinate transport exists on every segment satisfying the explicit
Picard size bound. Remaining obligations are constructing a covering by such
segments and proving smooth dependence on all external parameters. -/
theorem coordinateTransport_exists (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4)
    {l u : ℝ} (t₀ : Icc l u) (F₀ : ActualModelEnd) (a K : NNReal)
    (hseg : ∀ t ∈ Icc l u, (z,t) ∈ coordinateParameterDomain S p k)
    (hK : ∀ t ∈ Icc l u, ‖coordinateOperator S hS p k (z,t)‖ ≤ (K : ℝ))
    (hsize : (K : ℝ) * (‖F₀‖ + a) * max (u - t₀) ((t₀ : ℝ) - l) ≤ a) :
    ∃ F : ℝ → ActualModelEnd, F t₀ = F₀ ∧
      ∀ t ∈ Icc l u, HasDerivWithinAt F
        ((coordinateCoefficient S hS p k (z,t)).comp (F t)) (Icc l u) t := by
  have hA : ContinuousOn (fun t => coordinateOperator S hS p k (z,t)) (Icc l u) :=
    (coordinateOperator_smooth S hS p k).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hseg
  exact (linearFrame_picard (fun t => coordinateOperator S hS p k (z,t)) t₀ F₀ a 0 K
    hA hK (by simpa using hsize)).exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- The uniform coefficient bound is obtained on every actual compact
coordinate segment by compactness, rather than requested as a SOURCE field. -/
theorem coordinateOperator_bounded (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4) {l u : ℝ}
    (hseg : ∀ t ∈ Icc l u, (z,t) ∈ coordinateParameterDomain S p k) :
    ∃ K : NNReal, ∀ t ∈ Icc l u, ‖coordinateOperator S hS p k (z,t)‖ ≤ (K : ℝ) := by
  have hA : ContinuousOn (fun t => coordinateOperator S hS p k (z,t)) (Icc l u) :=
    (coordinateOperator_smooth S hS p k).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hseg
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  refine ⟨⟨max C 0, le_max_right _ _⟩, ?_⟩
  intro t ht
  exact (hC t ht).trans (le_max_left _ _)

/-- Uniqueness for the actual coordinate equation. The coefficient bound is
constructed above; no uniqueness or inverse transport is a supplied premise. -/
theorem coordinateTransport_unique (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4) {l u t₀ : ℝ}
    (hseg : ∀ t ∈ Icc l u, (z,t) ∈ coordinateParameterDomain S p k)
    (ht₀ : t₀ ∈ Ioo l u) (F G : ℝ → ActualModelEnd)
    (hFc : ContinuousOn F (Icc l u)) (hGc : ContinuousOn G (Icc l u))
    (hF : ∀ t ∈ Ioo l u, HasDerivAt F
      ((coordinateCoefficient S hS p k (z,t)).comp (F t)) t)
    (hG : ∀ t ∈ Ioo l u, HasDerivAt G
      ((coordinateCoefficient S hS p k (z,t)).comp (G t)) t)
    (hinit : F t₀ = G t₀) : EqOn F G (Icc l u) := by
  obtain ⟨K, hK⟩ := coordinateOperator_bounded S hS p k z hseg
  apply ODE_solution_unique_of_mem_Icc
    (v := fun t F => coordinateOperator S hS p k (z,t) F)
    (s := fun _ => Set.univ) (K := K) ?_ ht₀ hFc hF (by simp) hGc hG (by simp) hinit
  intro t ht
  exact ((coordinateOperator S hS p k (z,t)).lipschitzWith.weaken
    (by exact_mod_cast hK t (Ioo_subset_Icc_self ht))).lipschitzOnWith

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.coordinateCoefficient_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.coordinatePath_hasDerivAt
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.coordinateOperator_lipschitz

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.coordinateTransport_exists

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.coordinateTransport_unique
