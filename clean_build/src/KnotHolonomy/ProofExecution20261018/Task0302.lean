import KnotHolonomy.ProofContracts20261013.ClassicalGauss
import KnotHolonomy.Handoff20261011.IntegralHurewiczGaussParameter
import Mathlib.Topology.Homotopy.Path

/-!
First finite geometry lemma for original 03.02: replacing actual carrier loops
by homotopic loops on the very same surface preserves their actual Gauss class.
The normal is the original generated normal, target time is raw -epsilon,
the first clock is pushed and the second is base, and the torus class is B-A.
None of the four numerical Gauss values is asserted in this module.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ProofExecution20261018.Task0302
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap TargetSeifertPairing
open IntegralSingularLoopClass IntegralTorusGaussCycle
open IntegralHurewiczGaussParameter
open KnotHolonomy.Geometry KnotHolonomy.Family
open DoubleTwistSeifertPositiveBandSurface

section ClosedLoopDescent
variable {X : Type*} [TopologicalSpace X] {a : X}
variable {γ δ : Path a a}

/-- Transpose a closed-path homotopy; both endpoints are the same constant
function, so the existing closedLoopMap factory can descend the path clock. -/
private def transposePathHomotopy (H : Path.Homotopy γ δ) :
    Path (ContinuousMap.const unitInterval a) (ContinuousMap.const unitInterval a) where
  toContinuousMap :=
    (H.toHomotopy.toContinuousMap.comp ContinuousMap.prodSwap).curry
  source' := by
    apply ContinuousMap.ext
    intro t
    exact H.source t
  target' := by
    apply ContinuousMap.ext
    intro t
    exact H.target t

/-- The original endpoint-quotient clock carries every based loop homotopy.
No new representative of the circle or its orientation is chosen. -/
def closedLoopMapHomotopy (H : Path.Homotopy γ δ) :
    (closedLoopMap γ).Homotopy (closedLoopMap δ) where
  toContinuousMap :=
    (closedLoopMap (transposePathHomotopy H)).uncurry.comp ContinuousMap.prodSwap
  map_zero_left s := by
    obtain ⟨r, rfl⟩ := unitInterval_coe_surjective s
    change (closedLoopMap (transposePathHomotopy H) ((r : ℝ) : LoopCircle)) 0 =
      closedLoopMap γ ((r : ℝ) : LoopCircle)
    rw [closedLoopMap_apply, closedLoopMap_apply]
    exact H.toHomotopy.apply_zero r
  map_one_left s := by
    obtain ⟨r, rfl⟩ := unitInterval_coe_surjective s
    change (closedLoopMap (transposePathHomotopy H) ((r : ℝ) : LoopCircle)) 1 =
      closedLoopMap δ ((r : ℝ) : LoopCircle)
    rw [closedLoopMap_apply, closedLoopMap_apply]
    exact H.toHomotopy.apply_one r
end ClosedLoopDescent

variable (m : ℕ) (hm : 0 < m)
local instance : ChartedSpace NativeHalfSpace (PositiveCarrier m hm) := positiveChartedSpace m hm
local instance : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm) := positive_isManifold m hm

/-- The same actual normal difference, now evaluated on any two points of the
original carrier. This introduces no model link or assigned linking value. -/
def carrierPairDifference (ε : ℝ) :
    C(PositiveCarrier m hm × PositiveCarrier m hm, TargetLinkingGaussMap.E3) where
  toFun q := r3ToE3 (q.2 : Space) - r3ToE3 (rawNormalOffset m hm (-ε) q.1)
  continuous_toFun :=
    (r3ToE3.continuous.comp (continuous_subtype_val.comp continuous_snd)).sub
      (r3ToE3.continuous.comp
        ((rawNormalOffset_contMDiff m hm (-ε)).continuous.comp continuous_fst))

/-- Whole-surface separation proves noncoincidence for every homotopy point,
not just for the two released core loops. -/
theorem carrierPairDifference_ne_zero (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (q : PositiveCarrier m hm × PositiveCarrier m hm) :
    carrierPairDifference m hm ε q ≠ 0 := by
  intro hzero
  have hraw : (q.2 : Space) = rawNormalOffset m hm (-ε) q.1 :=
    r3ToE3_injective (sub_eq_zero.mp hzero)
  have hn := TargetPushOffSeparation.rawNormalOffset_small_not_mem m hm (-ε)
    (by simpa only [abs_neg, abs_of_pos hε.1] using hε.2)
    (neg_ne_zero.mpr (ne_of_gt hε.1)) q.1
  apply hn
  rw [← hraw]
  exact q.2.property

/-- The actual normalized Gauss construction on the same pair of carrier points. -/
def carrierPairGaussMap (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) :
    C(PositiveCarrier m hm × PositiveCarrier m hm, Sphere2) :=
  normalizeMap (carrierPairDifference m hm ε) (carrierPairDifference_ne_zero m hm ε hε)

/-- Actual loops may be replaced inside the same carrier. First alpha is pushed;
second beta is base. The raw time is still -epsilon. -/
def carrierLoopGaussMap (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (α β : C(LoopCircle, PositiveCarrier m hm)) : C(Torus, Sphere2) :=
  (carrierPairGaussMap m hm ε hε).comp (α.prodMap β)

/-- At the original carrier circles this is exactly the original factory. -/
theorem carrierLoopGaussMap_original (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (i j : Fin 2) :
    carrierLoopGaussMap m hm ε hε (carrierCircle m hm i) (carrierCircle m hm j) =
      actualTargetGaussMap m hm ε hε i j := by
  apply ContinuousMap.ext
  intro q
  rfl

/-- Produce the Gauss homotopy from actual same-carrier loop homotopies.
Whole-surface separation above supplies every required nonzero witness. -/
def carrierLoopGaussHomotopy (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    {α₀ α₁ β₀ β₁ : C(LoopCircle, PositiveCarrier m hm)}
    (Hα : α₀.Homotopy α₁) (Hβ : β₀.Homotopy β₁) :
    (carrierLoopGaussMap m hm ε hε α₀ β₀).Homotopy
      (carrierLoopGaussMap m hm ε hε α₁ β₁) :=
  (ContinuousMap.Homotopy.refl (carrierPairGaussMap m hm ε hε)).comp
    (Hα.prodMap Hβ)

/-- The unchanged B-minus-A torus cycle has equal actual pushforwards. -/
theorem carrierLoopGaussClass_eq_of_homotopy (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    {α₀ α₁ β₀ β₁ : C(LoopCircle, PositiveCarrier m hm)}
    (Hα : α₀.Homotopy α₁) (Hβ : β₀.Homotopy β₁) :
    mappedTorus2ClassZ (carrierLoopGaussMap m hm ε hε α₀ β₀) =
      mappedTorus2ClassZ (carrierLoopGaussMap m hm ε hε α₁ β₁) := by
  rw [← torus2ClassZ_naturality, ← torus2ClassZ_naturality,
    Hn_map_eq_of_homotopy 2 (carrierLoopGaussHomotopy m hm ε hε Hα Hβ)]

/-- First original 03.02 geometry reduction: any based homotopic replacement of
the actual physical carrier loops preserves the original canonical H2 class,
for every admissible epsilon. No numerical value is assumed or concluded. -/
theorem actualGaussClass_eq_of_carrierLoop_homotopic (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (i j : Fin 2)
    {γ δ : Path (SeifertPositiveSurfaceSpine.surfaceBase m hm)
      (SeifertPositiveSurfaceSpine.surfaceBase m hm)}
    (hi : Path.Homotopic (carrierLoop m hm i) γ)
    (hj : Path.Homotopic (carrierLoop m hm j) δ) :
    actualGauss2ClassZ m hm i j =
      mappedTorus2ClassZ (carrierLoopGaussMap m hm ε hε (closedLoopMap γ) (closedLoopMap δ)) := by
  obtain ⟨Hi⟩ := hi
  obtain ⟨Hj⟩ := hj
  rw [← actualTargetGaussMap_class_eq_canonical m hm ε hε i j,
    ← carrierLoopGaussMap_original m hm ε hε i j]
  exact carrierLoopGaussClass_eq_of_homotopy m hm ε hε
    (closedLoopMapHomotopy Hi) (closedLoopMapHomotopy Hj)

#check closedLoopMapHomotopy
#check carrierPairDifference
#check carrierPairGaussMap
#check carrierLoopGaussMap
#check carrierPairDifference_ne_zero
#check carrierLoopGaussMap_original
#check carrierLoopGaussHomotopy
#check carrierLoopGaussClass_eq_of_homotopy
#check actualGaussClass_eq_of_carrierLoop_homotopic
#print axioms closedLoopMapHomotopy
#print axioms carrierPairDifference
#print axioms carrierPairGaussMap
#print axioms carrierLoopGaussMap
#print axioms carrierPairDifference_ne_zero
#print axioms carrierLoopGaussMap_original
#print axioms carrierLoopGaussHomotopy
#print axioms carrierLoopGaussClass_eq_of_homotopy
#print axioms actualGaussClass_eq_of_carrierLoop_homotopic

end KnotHolonomy.ProofExecution20261018.Task0302