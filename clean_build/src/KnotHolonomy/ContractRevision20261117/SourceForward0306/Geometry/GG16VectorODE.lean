import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16BracketCalculus
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
local instance gg16VectorODEGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance gg16VectorODESpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- Uniqueness for actual transported colour VECTORS. A coefficient bound is
produced from the actual compact coordinate segment, not a SOURCE input. -/
theorem actualCoordinateVector_unique (p : Completion.Surface d) (k : Fin 4)
    (z : Model 4) {l u t₀ : ℝ}
    (hseg : ∀ t ∈ Icc l u, (z,t) ∈ coordinateParameterDomain S p k)
    (ht₀ : t₀ ∈ Ioo l u) (F G : ℝ → AdjointModel)
    (hFc : ContinuousOn F (Icc l u)) (hGc : ContinuousOn G (Icc l u))
    (hF : ∀ t ∈ Ioo l u, HasDerivAt F (coordinateCoefficient S hS p k (z,t) (F t)) t)
    (hG : ∀ t ∈ Ioo l u, HasDerivAt G (coordinateCoefficient S hS p k (z,t) (G t)) t)
    (hinit : F t₀ = G t₀) : EqOn F G (Icc l u) := by
  have hA : ContinuousOn (fun t => coordinateCoefficient S hS p k (z,t)) (Icc l u) :=
    (coordinateCoefficient_smooth S hS p k).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hseg
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let K : NNReal := ⟨max C 0,le_max_right _ _⟩
  have hK : ∀ t ∈ Icc l u, ‖coordinateCoefficient S hS p k (z,t)‖ ≤ (K : ℝ) :=
    fun t ht => (hC t ht).trans (le_max_left _ _)
  apply ODE_solution_unique_of_mem_Icc
    (v := fun t f => coordinateCoefficient S hS p k (z,t) f)
    (s := fun _ => Set.univ) (K := K) ?_ ht₀ hFc hF (by simp) hGc hG (by simp) hinit
  intro t ht
  exact ((coordinateCoefficient S hS p k (z,t)).lipschitzWith.weaken
    (by exact_mod_cast hK t (Ioo_subset_Icc_self ht))).lipschitzOnWith

/-- Literal evaluation of the actual produced matrix ODE in each original
colour vector. This is the input for preservation of its actual Lie bracket. -/
theorem actualStageVector_hasDerivAt (p : Completion.Surface d) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (a : Fin 4 → ℝ)
    (ha : a ∈ fixedClockBox (GG14Data.ofActual S hS p z hz).clockRadius)
    (k : Fin 4) (Q : ActualModelEnd) (v : AdjointModel) (t : ℝ)
    (ht : t ∈ Ioo (-2*(GG14Data.ofActual S hS p z hz).clockRadius)
      (2*(GG14Data.ofActual S hS p z hz).clockRadius)) :
    HasDerivAt (fun s => endpointWithInitialFrame S hS p k ((coordinateVertex z a k.val,s),Q) v)
      (coordinateCoefficient S hS p k (coordinateVertex z a k.val,t)
        (endpointWithInitialFrame S hS p k ((coordinateVertex z a k.val,t),Q) v)) t := by
  have hd := (GG14Data.ofActual S hS p z hz).stage_ODE a ha k Q t ht
  have he := hd.clm_apply (hasDerivAt_const t v)
  simpa only [ContinuousLinearMap.comp_apply,map_zero,add_zero] using he

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualCoordinateVector_unique
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actualStageVector_hasDerivAt
