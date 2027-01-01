import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17DeckFrameInput
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ParallelCurve
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport Geometry.GG16
local instance gg17ParallelCurveEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance gg17ParallelCurveEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d)
  (z : Model 4) (hz : z ∈ actualStrictTail S p)

/-- The actual constructed frame along an actual differentiable curve solves
the SAME selected native connection ODE. Only the curve derivative/domain is
an input; parallelism is supplied by the actual original GG15/GG16 producer. -/
theorem actualFrame_along_curve_hasDerivAt (γ : ℝ → Model 4) (t : ℝ) (γdot : Model 4)
    (hγ : HasDerivAt γ γdot t)
    (hdom : γ t ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (a : AdjointModel) :
    HasDerivAt (fun s => actualLocalColourField S hS p z (γ s) a)
      (-(actualReferenceCoverCoefficients S hS p (γ t) γdot
        (actualLocalColourField S hS p z (γ t) a))) t := by
  have hx14 := actualFlatMetricBox_in_metric S hS hAb p z hz hdom
  have hF := (actualLocalColourField_smooth S hS p z hz.1).contDiffAt
    ((GG14Data.ofActual S hS p z hz.1).native_open.mem_nhds hx14)
  have hFa : DifferentiableAt ℝ (fun x => actualLocalColourField S hS p z x a) (γ t) :=
    (hF.clm_apply contDiffAt_const).differentiableAt (by simp)
  have hd := hFa.hasFDerivAt.comp_hasDerivAt t hγ
  have hp := actualFlatMetricVector_parallel S hS hAb p z hz (γ t) hdom γdot a
  have he := eq_neg_of_add_eq_zero_left hp
  rw [he] at hd
  exact hd

/-- The actual native transport with arbitrary INITIAL coefficient at γ(t0),
using the actual original metric inverse of the produced frame there. -/
def actualCurveTransport (γ : ℝ → Model 4) (t₀ : ℝ)
    (h₀ : γ t₀ ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (a : AdjointModel) (t : ℝ) : AdjointModel :=
  actualLocalColourField S hS p z (γ t)
    ((actualFlatMetricFrame S hS hAb p z hz (γ t₀) h₀).symm a)

theorem actualCurveTransport_initial (γ : ℝ → Model 4) (t₀ : ℝ)
    (h₀ : γ t₀ ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz)) (a : AdjointModel) :
    actualCurveTransport S hS hAb p z hz γ t₀ h₀ a t₀ = a :=
  (actualFlatMetricFrame S hS hAb p z hz (γ t₀) h₀).apply_symm_apply a

theorem actualCurveTransport_hasDerivAt (γ : ℝ → Model 4) (t₀ : ℝ)
    (h₀ : γ t₀ ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (a : AdjointModel) (t : ℝ) (γdot : Model 4) (hγ : HasDerivAt γ γdot t)
    (hdom : γ t ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz)) :
    HasDerivAt (actualCurveTransport S hS hAb p z hz γ t₀ h₀ a)
      (-(actualReferenceCoverCoefficients S hS p (γ t) γdot
        (actualCurveTransport S hS hAb p z hz γ t₀ h₀ a t))) t :=
  actualFrame_along_curve_hasDerivAt S hS hAb p z hz γ t γdot hγ hdom _

theorem actualCurveTransport_norm (γ : ℝ → Model 4) (t₀ : ℝ)
    (h₀ : γ t₀ ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (a : AdjointModel) (t : ℝ)
    (hdom : γ t ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz)) :
    ‖actualCurveTransport S hS hAb p z hz γ t₀ h₀ a t‖ = ‖a‖ := by
  change ‖actualFlatMetricFrame S hS hAb p z hz (γ t) hdom
    ((actualFlatMetricFrame S hS hAb p z hz (γ t₀) h₀).symm a)‖ = ‖a‖
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]

/-- Compact-interval uniqueness for the SAME curve coefficient. A genuine
operator bound is produced from continuity and compactness. The initial time
is interior; an actual positive meridian can use a larger real interval.
This asserts only the native coefficient ODE, not an unsupplied physical
connection/holonomy identification. -/
theorem actualCurveODE_unique (γ γdot : ℝ → Model 4) {l u t₀ : ℝ}
    (hγ : ContinuousOn γ (Icc l u)) (hγdot : ContinuousOn γdot (Icc l u))
    (hdom : ∀ t ∈ Icc l u, γ t ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (ht₀ : t₀ ∈ Ioo l u) (F G : ℝ → AdjointModel)
    (hFc : ContinuousOn F (Icc l u)) (hGc : ContinuousOn G (Icc l u))
    (hF : ∀ t ∈ Ioo l u, HasDerivAt F (-(actualReferenceCoverCoefficients S hS p (γ t) (γdot t) (F t))) t)
    (hG : ∀ t ∈ Ioo l u, HasDerivAt G (-(actualReferenceCoverCoefficients S hS p (γ t) (γdot t) (G t))) t)
    (hinit : F t₀ = G t₀) : EqOn F G (Icc l u) := by
  let A : ℝ → ActualModelEnd := fun t => -(actualReferenceCoverCoefficients S hS p (γ t) (γdot t))
  have hsource : MapsTo γ (Icc l u)
      (uniformizingSource S.completion nu (S.atlas.charts p).chart) := by
    intro t ht
    exact (GG14Data.ofActual S hS p z hz.1).native_source
      (actualFlatMetricBox_in_metric S hS hAb p z hz (hdom t ht))
  have hA : ContinuousOn A (Icc l u) :=
    (((actualReferenceCoverCoefficients_smooth S hS p).continuousOn.comp hγ hsource).clm_apply hγdot).neg
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let K : NNReal := ⟨max C 0,le_max_right _ _⟩
  have hK : ∀ t ∈ Icc l u, ‖A t‖ ≤ (K : ℝ) := fun t ht => (hC t ht).trans (le_max_left _ _)
  apply ODE_solution_unique_of_mem_Icc (v := fun t a => A t a)
    (s := fun _ => Set.univ) (K := K) ?_ ht₀ hFc hF (by simp) hGc hG (by simp) hinit
  intro t ht
  exact ((A t).lipschitzWith.weaken
    (by exact_mod_cast hK t (Ioo_subset_Icc_self ht))).lipschitzOnWith

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ParallelCurve
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ParallelCurve.actualFrame_along_curve_hasDerivAt
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ParallelCurve.actualCurveTransport_initial
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ParallelCurve.actualCurveTransport_hasDerivAt
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ParallelCurve.actualCurveTransport_norm
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17ParallelCurve.actualCurveODE_unique
