import KnotHolonomy.ProofExecution20261018.Task0302CoreReturnReplacement

/-!
# The original negative normal push and a same-carrier parallel

For a genuine free circle homotopy in the original positive carrier, shrink
the original raw negative normal offset only as the first curve moves to
the parallel.  At every time before one, the existing whole-original-surface
separation supplies nonvanishing.  At time one, the two actual endpoint
curves must be disjoint.  This construction is a comparison lemma; the
concrete closed parallel family is supplied separately by actual geometry.
It asserts no normal framing number or numerical Gauss value.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ProofExecution20261018.Task0302.NormalToSurfaceParallel

open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap TargetSeifertPairing
open IntegralSingularLoopClass IntegralTorusGaussCycle
open KnotHolonomy.Geometry KnotHolonomy.Family
open DoubleTwistSeifertPositiveBandSurface

variable (m : ℕ) (hm : 0 < m)
local instance : ChartedSpace NativeHalfSpace (PositiveCarrier m hm) := positiveChartedSpace m hm
local instance : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm) := positive_isManifold m hm

/-- FIRST is the surface parallel; SECOND is the unshifted base curve. -/
def parallelDifference (α β : C(LoopCircle, PositiveCarrier m hm)) : C(Torus, TargetLinkingGaussMap.E3) where
  toFun q := r3ToE3 (α q.2 : Space) - r3ToE3 (β q.1 : Space)
  continuous_toFun :=
    (r3ToE3.continuous.comp (continuous_subtype_val.comp (α.continuous.comp continuous_snd))).sub
      (r3ToE3.continuous.comp (continuous_subtype_val.comp (β.continuous.comp continuous_fst)))

theorem parallelDifference_ne_zero (α β : C(LoopCircle, PositiveCarrier m hm))
    (hsep : ∀ s t, β s ≠ α t) (q : Torus) : parallelDifference m hm α β q ≠ 0 := by
  intro hz
  apply hsep q.1 q.2
  apply Subtype.ext
  exact (r3ToE3_injective (sub_eq_zero.mp hz)).symm

def parallelGaussMap (α β : C(LoopCircle, PositiveCarrier m hm))
    (hsep : ∀ s t, β s ≠ α t) : C(Torus, Sphere2) :=
  normalizeMap (parallelDifference m hm α β) (parallelDifference_ne_zero m hm α β hsep)

/-- The actual original normal is evaluated on the moving first point.
Its raw time is `-(ε * (1-t))` throughout the entire closed homotopy. -/
def bridgeDifference (ε : ℝ) {α β : C(LoopCircle, PositiveCarrier m hm)}
    (H : α.Homotopy β) : C(unitInterval × Torus, TargetLinkingGaussMap.E3) where
  toFun q := r3ToE3 (α q.2.2 : Space) -
    r3ToE3 (rawNormalOffset m hm (-(ε * (1 - (q.1 : ℝ)))) (H (q.1, q.2.1)))
  continuous_toFun := by
    have htime : Continuous (fun q : unitInterval × Torus => -(ε * (1 - (q.1 : ℝ)))) :=
      (continuous_const.mul (continuous_const.sub
        (continuous_subtype_val.comp continuous_fst))).neg
    have hfirst : Continuous (fun q : unitInterval × Torus => H (q.1, q.2.1)) :=
      H.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have hraw := (rawNormalOffset_joint_contMDiff m hm).continuous.comp
      (htime.prodMk hfirst)
    exact (r3ToE3.continuous.comp (continuous_subtype_val.comp
      (α.continuous.comp (continuous_snd.comp continuous_snd)))).sub
        (r3ToE3.continuous.comp hraw)

/-- All interior times use whole-original-carrier separation; only the final
time uses actual disjointness of the two endpoint circles. -/
theorem bridgeDifference_ne_zero (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    {α β : C(LoopCircle, PositiveCarrier m hm)} (H : α.Homotopy β)
    (hsep : ∀ s t, β s ≠ α t) (q : unitInterval × Torus) :
    bridgeDifference m hm ε H q ≠ 0 := by
  intro hz
  have he : (α q.2.2 : Space) =
      rawNormalOffset m hm (-(ε * (1 - (q.1 : ℝ)))) (H (q.1, q.2.1)) :=
    r3ToE3_injective (sub_eq_zero.mp hz)
  by_cases ht : q.1 = (1 : unitInterval)
  · have he' : (α q.2.2 : Space) = (β q.2.1 : Space) := by
      simpa only [ht, Set.Icc.coe_one, sub_self, mul_zero, neg_zero,
        H.apply_one, rawNormalOffset_zero] using he
    exact hsep q.2.1 q.2.2 (Subtype.ext he'.symm)
  · have htlt : (q.1 : ℝ) < 1 := lt_of_le_of_ne q.1.property.2
      (fun h => ht (Subtype.ext h))
    have hηpos : 0 < ε * (1 - (q.1 : ℝ)) := mul_pos hε.1 (sub_pos.mpr htlt)
    have hηle : ε * (1 - (q.1 : ℝ)) ≤ ε := by
      nlinarith [mul_nonneg hε.1.le q.1.property.1]
    have hηsmall : |-(ε * (1 - (q.1 : ℝ)))| <
        TargetPushOffSeparation.separationWidth m hm := by
      rw [abs_neg, abs_of_pos hηpos]
      exact hηle.trans_lt hε.2
    have hn := TargetPushOffSeparation.rawNormalOffset_small_not_mem m hm
      (-(ε * (1 - (q.1 : ℝ)))) hηsmall (neg_ne_zero.mpr hηpos.ne') (H (q.1, q.2.1))
    apply hn
    rw [← he]
    exact (α q.2.2).property

theorem bridgeDifference_zero (ε : ℝ)
    {α β : C(LoopCircle, PositiveCarrier m hm)} (H : α.Homotopy β) (q : Torus) :
    bridgeDifference m hm ε H (0, q) = carrierPairDifference m hm ε (α q.1, α q.2) := by
  change r3ToE3 (α q.2 : Space) -
    r3ToE3 (rawNormalOffset m hm (-(ε * (1 - (0 : ℝ)))) (H (0, q.1))) = _
  simp only [sub_zero, mul_one, H.apply_zero]
  rfl

theorem bridgeDifference_one (ε : ℝ)
    {α β : C(LoopCircle, PositiveCarrier m hm)} (H : α.Homotopy β) (q : Torus) :
    bridgeDifference m hm ε H (1, q) = parallelDifference m hm α β q := by
  change r3ToE3 (α q.2 : Space) -
    r3ToE3 (rawNormalOffset m hm (-(ε * (1 - (1 : ℝ)))) (H (1, q.1))) = _
  simp only [sub_self, mul_zero, neg_zero, H.apply_one, rawNormalOffset_zero]
  rfl

/-- The nonzero map above constructs the actual normalized Gauss homotopy. -/
def normalToParallelGaussHomotopy (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    {α β : C(LoopCircle, PositiveCarrier m hm)} (H : α.Homotopy β)
    (hsep : ∀ s t, β s ≠ α t) :
    (carrierLoopGaussMap m hm ε hε α α).Homotopy (parallelGaussMap m hm α β hsep) where
  toContinuousMap := normalizeMap (bridgeDifference m hm ε H)
    (bridgeDifference_ne_zero m hm ε hε H hsep)
  map_zero_left q := by
    apply Subtype.ext
    change ‖bridgeDifference m hm ε H (0, q)‖⁻¹ • bridgeDifference m hm ε H (0, q) = _
    rw [bridgeDifference_zero]
    rfl
  map_one_left q := by
    apply Subtype.ext
    change ‖bridgeDifference m hm ε H (1, q)‖⁻¹ • bridgeDifference m hm ε H (1, q) = _
    rw [bridgeDifference_one]
    rfl

/-- The homotopy preserves the unchanged integral period-one B-minus-A class. -/
theorem normalGaussClass_eq_parallel (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    {α β : C(LoopCircle, PositiveCarrier m hm)} (H : α.Homotopy β)
    (hsep : ∀ s t, β s ≠ α t) :
    mappedTorus2ClassZ (carrierLoopGaussMap m hm ε hε α α) =
      mappedTorus2ClassZ (parallelGaussMap m hm α β hsep) := by
  rw [← torus2ClassZ_naturality, ← torus2ClassZ_naturality,
    Hn_map_eq_of_homotopy 2 (normalToParallelGaussHomotopy m hm ε hε H hsep)]

end KnotHolonomy.ProofExecution20261018.Task0302.NormalToSurfaceParallel
