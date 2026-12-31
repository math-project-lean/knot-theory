import KnotHolonomy.Handoff20261011.TargetPositivePushOffOrientation
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Path
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Actual closed target loops and Euclidean Gauss maps

The two fixed physical core loops retain their Fin.rev order. Their positive
normal push-offs retain the actual whole-sphere pullback, reflection, and raw
negative time. Pairwise noncoincidence is derived from the existing whole-surface
separation theorem. Integer degree and linking values are separate.
-/
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
open KnotHolonomy.Geometry KnotHolonomy.Family
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType
open DoubleTwistSeifertPositiveBandSurface TargetSeifertPairing
open TargetPositivePushOffOrientation
universe u v
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
abbrev LoopCircle := AddCircle (1 : ℝ)
abbrev Torus := LoopCircle × LoopCircle

variable {X : Type u} [TopologicalSpace X] {a : X}

/-- The actual closed path descended to the endpoint quotient AddCircle 1. -/
def closedLoopMap (γ : Path a a) : C(AddCircle (1 : ℝ), X) where
  toFun := AddCircle.liftIco (1 : ℝ) 0 γ.extend
  continuous_toFun := AddCircle.liftIco_zero_continuous
    (by rw [Path.extend_zero, Path.extend_one]) γ.extend.continuous.continuousOn

/-- Exact original clock, including the identified last endpoint. -/
theorem closedLoopMap_apply (γ : Path a a) (t : unitInterval) :
    closedLoopMap γ ((t : ℝ) : AddCircle (1 : ℝ)) = γ t := by
  change AddCircle.liftIco (1 : ℝ) 0 γ.extend ((t : ℝ) : AddCircle (1 : ℝ)) = γ t
  by_cases ht : (t : ℝ) < 1
  · rw [AddCircle.liftIco_zero_coe_apply ⟨t.property.1, ht⟩]
    exact γ.extend_extends' t
  · have ht1 : t = (1 : unitInterval) :=
      Subtype.ext (le_antisymm t.property.2 (not_lt.mp ht))
    subst t
    have h0 : AddCircle.liftIco (1 : ℝ) 0 γ.extend (0 : AddCircle (1 : ℝ)) = a := by
      simpa only [AddCircle.coe_zero, Path.extend_zero] using
        (AddCircle.liftIco_zero_coe_apply (f := γ.extend) (x := (0 : ℝ))
          ⟨le_refl 0, zero_lt_one⟩)
    simpa only [AddCircle.coe_period, Path.target] using h0

/-- Every circle point has an actual representative in the original unit interval. -/
theorem unitInterval_coe_surjective :
    Surjective (fun t : unitInterval => ((t : ℝ) : AddCircle (1 : ℝ))) := by
  intro s
  have hcover : ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc (0 : ℝ) 1 = univ := by
    simpa only [zero_add] using AddCircle.coe_image_Icc_eq (1 : ℝ) (0 : ℝ)
  have hs : s ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc (0 : ℝ) 1 :=
    hcover.symm ▸ mem_univ s
  rcases hs with ⟨r, hr, hrs⟩
  exact ⟨⟨r, hr⟩, hrs⟩

/-- Closing the parameter interval preserves precisely the actual path image. -/
theorem closedLoopMap_range (γ : Path a a) :
    range (closedLoopMap γ) = range γ := by
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    rcases unitInterval_coe_surjective s with ⟨t, rfl⟩
    exact ⟨t, (closedLoopMap_apply γ t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨((t : ℝ) : AddCircle (1 : ℝ)), closedLoopMap_apply γ t⟩

/-- Closing a path preserves its exact clock under every continuous spatial map. -/
theorem closedLoopMap_map {Y : Type v} [TopologicalSpace Y]
    (γ : Path a a) {f : X → Y} (hf : Continuous f) (s : AddCircle (1 : ℝ)) :
    closedLoopMap (γ.map hf) s = f (closedLoopMap γ s) := by
  rcases unitInterval_coe_surjective s with ⟨t, rfl⟩
  rw [closedLoopMap_apply, closedLoopMap_apply]
  rfl


abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Sphere2 := ↥(Metric.sphere (0 : E3) 1)

/-- The actual Euclidean normalization has unit norm whenever its input is nonzero. -/
theorem normalized_norm_eq_one (v : E3) (hv : v ≠ 0) :
    ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)

variable {Y : Type*} [TopologicalSpace Y]

/-- Genuine unit-sphere normalization of a continuous nonzero Euclidean-valued map. -/
def normalizeToSphere2 (F : Y → E3) (hF : Continuous F) (hF0 : ∀ y, F y ≠ 0) :
    C(Y, Sphere2) where
  toFun y := ⟨‖F y‖⁻¹ • F y,
    mem_sphere_zero_iff_norm.mpr (normalized_norm_eq_one (F y) (hF0 y))⟩
  continuous_toFun :=
    ((hF.norm.inv₀ (fun y => norm_ne_zero_iff.mpr (hF0 y))).smul hF).subtype_mk _

@[simp] theorem normalizeToSphere2_coe (F : Y → E3) (hF : Continuous F)
    (hF0 : ∀ y, F y ≠ 0) (y : Y) :
    (normalizeToSphere2 F hF hF0 y : E3) = ‖F y‖⁻¹ • F y := rfl

@[simp] theorem normalizeToSphere2_norm (F : Y → E3) (hF : Continuous F)
    (hF0 : ∀ y, F y ≠ 0) (y : Y) :
    ‖(normalizeToSphere2 F hF hF0 y : E3)‖ = 1 :=
  normalized_norm_eq_one (F y) (hF0 y)

theorem normalizeToSphere2_continuous (F : Y → E3) (hF : Continuous F)
    (hF0 : ∀ y, F y ≠ 0) : Continuous (normalizeToSphere2 F hF hF0) :=
  (normalizeToSphere2 F hF hF0).continuous

@[simp] theorem normalizeToSphere2_apply_coord (F : Y → E3) (hF : Continuous F)
    (hF0 : ∀ y, F y ≠ 0) (y : Y) (k : Fin 3) :
    (normalizeToSphere2 F hF hF0 y : E3) k = ‖F y‖⁻¹ * F y k := by
  change (‖F y‖⁻¹ • F y) k = _
  simp


/-- The fixed literal conversion from raw three coordinates to Euclidean three-space. -/
noncomputable def r3ToE3 : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap

@[simp] theorem r3ToE3_apply (v : Fin 3 → ℝ) :
    r3ToE3 v = WithLp.toLp 2 v := rfl

@[simp] theorem r3ToE3_apply_apply (v : Fin 3 → ℝ) (i : Fin 3) :
    r3ToE3 v i = v i := rfl

@[simp] theorem ofLp_r3ToE3 (v : Fin 3 → ℝ) :
    WithLp.ofLp (r3ToE3 v) = v := rfl

theorem r3ToE3_injective : Function.Injective r3ToE3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.injective

@[simp] theorem r3ToE3_eq_zero_iff (v : Fin 3 → ℝ) :
    r3ToE3 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    exact r3ToE3_injective (h.trans r3ToE3.map_zero.symm)
  · rintro rfl
    exact r3ToE3.map_zero

@[simp] theorem r3ToE3_ne_zero_iff (v : Fin 3 → ℝ) :
    r3ToE3 v ≠ 0 ↔ v ≠ 0 := not_congr (r3ToE3_eq_zero_iff v)

theorem r3ToE3_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    r3ToE3 v ≠ 0 := (r3ToE3_ne_zero_iff v).2 hv

@[simp] theorem r3ToE3_sub_ne_zero_iff (v w : Fin 3 → ℝ) :
    r3ToE3 (v - w) ≠ 0 ↔ v ≠ w := by
  rw [r3ToE3_ne_zero_iff, sub_ne_zero]

theorem continuous_r3ToE3 : Continuous r3ToE3 := r3ToE3.continuous

theorem contDiff_r3ToE3 : ContDiff ℝ ∞ r3ToE3 := r3ToE3.contDiff



/-- Bundled continuous normalization; the actual factory supplies its nonzero proof. -/
def normalizeMap {Y : Type*} [TopologicalSpace Y] (F : C(Y, E3))
    (hF0 : ∀ y, F y ≠ 0) : C(Y, Sphere2) :=
  normalizeToSphere2 F F.continuous hF0

variable (m : ℕ) (hm : 0 < m)
local instance : ChartedSpace NativeHalfSpace (PositiveCarrier m hm) := positiveChartedSpace m hm
local instance : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm) := positive_isManifold m hm

/-- The existing physical core loop, with its fixed Fin.rev order, closed by
identifying its actual equal endpoints. -/
def carrierCircle (i : Fin 2) : C(LoopCircle, PositiveCarrier m hm) :=
  closedLoopMap (carrierLoop m hm i)

@[simp] theorem carrierCircle_restriction (i : Fin 2) (t : unitInterval) :
    carrierCircle m hm i ((t : ℝ) : LoopCircle) = carrierLoop m hm i t :=
  closedLoopMap_apply _ t

theorem carrierCircle_range (i : Fin 2) :
    range (carrierCircle m hm i) = range (carrierLoop m hm i) :=
  closedLoopMap_range _

/-- The actual unshifted target core circle in the same target surface. -/
def baseCircle (i : Fin 2) : C(LoopCircle, S3) :=
  ⟨fun s => (targetSeifertSurface m hm).embedding (carrierCircle m hm i s),
    (targetSeifertSurface m hm).embedding.contMDiff.continuous.comp
      (carrierCircle m hm i).continuous⟩

/-- The actual positive target normal circle; raw time is still −ε. -/
def pushedCircle (ε : ℝ) (i : Fin 2) : C(LoopCircle, S3) :=
  ⟨fun s => targetNormalOffset m hm ε (carrierCircle m hm i s),
    (targetNormalOffset_contMDiff m hm ε).continuous.comp (carrierCircle m hm i).continuous⟩

@[simp] theorem baseCircle_restriction (i : Fin 2) (t : unitInterval) :
    baseCircle m hm i ((t : ℝ) : LoopCircle) =
      (targetSeifertSurface m hm).embedding (carrierLoop m hm i t) := by
  simp only [baseCircle, ContinuousMap.coe_mk, carrierCircle_restriction]

@[simp] theorem pushedCircle_restriction (ε : ℝ) (i : Fin 2) (t : unitInterval) :
    pushedCircle m hm ε i ((t : ℝ) : LoopCircle) = targetOffsetLoop m hm ε i t := by
  simp only [pushedCircle, ContinuousMap.coe_mk, carrierCircle_restriction, targetOffsetLoop_apply]


/-- The base circle is precisely the quotient of the actual embedded core path. -/
theorem baseCircle_eq_closedLoopMap (i : Fin 2) :
    baseCircle m hm i = closedLoopMap ((carrierLoop m hm i).map
      (targetSeifertSurface m hm).embedding.contMDiff.continuous) := by
  apply ContinuousMap.ext
  intro s
  exact (closedLoopMap_map (carrierLoop m hm i)
    (targetSeifertSurface m hm).embedding.contMDiff.continuous s).symm

/-- The original embedded core path image is unchanged by endpoint identification. -/
theorem baseCircle_range (i : Fin 2) :
    range (baseCircle m hm i) = range ((carrierLoop m hm i).map
      (targetSeifertSurface m hm).embedding.contMDiff.continuous) := by
  rw [baseCircle_eq_closedLoopMap, closedLoopMap_range]

/-- The complete circle is exactly the endpoint quotient of the existing offset path. -/
theorem pushedCircle_eq_closedLoopMap (ε : ℝ) (i : Fin 2) :
    pushedCircle m hm ε i = closedLoopMap (targetOffsetLoop m hm ε i) := by
  apply ContinuousMap.ext
  intro s
  exact (closedLoopMap_map (carrierLoop m hm i)
    (targetNormalOffset_contMDiff m hm ε).continuous s).symm

/-- The endpoint quotient retains precisely the existing actual offset loop image. -/
theorem pushedCircle_range (ε : ℝ) (i : Fin 2) :
    range (pushedCircle m hm ε i) = range (targetOffsetLoop m hm ε i) := by
  rw [pushedCircle_eq_closedLoopMap, closedLoopMap_range]

/-- These actual circle images are separated using the whole actual surface. -/
theorem pushedCircle_disjoint_baseCircle (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (i j : Fin 2) :
    Disjoint (range (pushedCircle m hm ε i)) (range (baseCircle m hm j)) := by
  apply Set.disjoint_left.mpr
  intro w hw hw'
  obtain ⟨s, rfl⟩ := hw
  obtain ⟨t, ht⟩ := hw'
  apply TargetPushOffSeparation.targetNormalOffset_separated_from_surface m hm ε
    (by simpa only [abs_of_pos hε.1] using hε.2) (ne_of_gt hε.1)
    (carrierCircle m hm i s) (carrierCircle m hm j t)
  exact ht.symm

/-- Literal raw carrier coordinates, before Euclidean E3 conversion. -/
def baseRawCircle (i : Fin 2) : C(LoopCircle, Space) :=
  ⟨fun s => (carrierCircle m hm i s : Space),
    (positiveInclusion_contMDiff m hm).continuous.comp (carrierCircle m hm i).continuous⟩

def pushedRawCircle (ε : ℝ) (i : Fin 2) : C(LoopCircle, Space) :=
  ⟨fun s => rawNormalOffset m hm (-ε) (carrierCircle m hm i s),
    (rawNormalOffset_contMDiff m hm (-ε)).continuous.comp (carrierCircle m hm i).continuous⟩

/-- The fixed actual inverse chart gives exactly these coordinates on base circles. -/
theorem targetRawCoordinates_baseCircle (i : Fin 2) (s : LoopCircle) :
    targetRawCoordinates m hm (baseCircle m hm i s) = baseRawCircle m hm i s := by
  change targetRawCoordinates m hm ((targetSeifertSurface m hm).embedding _) = _
  rw [← targetNormalOffset_zero, targetRawCoordinates_offset]
  simp only [neg_zero, rawNormalOffset_zero]
  rfl

/-- The actual positive target push-off is the raw negative-time coordinate curve. -/
theorem targetRawCoordinates_pushedCircle (ε : ℝ) (i : Fin 2) (s : LoopCircle) :
    targetRawCoordinates m hm (pushedCircle m hm ε i s) = pushedRawCircle m hm ε i s :=
  targetRawCoordinates_offset m hm ε _

/-- Actual fixed Euclidean coordinates. This uses the ordinary E3 norm, not
R3's Pi/sup norm. -/
def baseEuclideanCircle (i : Fin 2) : C(LoopCircle, E3) :=
  ⟨fun s => r3ToE3 (baseRawCircle m hm i s),
    r3ToE3.continuous.comp (baseRawCircle m hm i).continuous⟩

def pushedEuclideanCircle (ε : ℝ) (i : Fin 2) : C(LoopCircle, E3) :=
  ⟨fun s => r3ToE3 (pushedRawCircle m hm ε i s),
    r3ToE3.continuous.comp (pushedRawCircle m hm ε i).continuous⟩

theorem pushedEuclideanCircle_disjoint_baseEuclideanCircle (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (i j : Fin 2) :
    Disjoint (range (pushedEuclideanCircle m hm ε i)) (range (baseEuclideanCircle m hm j)) := by
  apply Set.disjoint_left.mpr
  intro w hw hw'
  obtain ⟨s, rfl⟩ := hw
  obtain ⟨t, ht⟩ := hw'
  have hraw : baseRawCircle m hm j t = pushedRawCircle m hm ε i s :=
    r3ToE3_injective ht
  have hn := TargetPushOffSeparation.rawNormalOffset_small_not_mem m hm (-ε)
    (by simpa only [abs_neg, abs_of_pos hε.1] using hε.2)
    (neg_ne_zero.mpr (ne_of_gt hε.1)) (carrierCircle m hm i s)
  apply hn
  change pushedRawCircle m hm ε i s ∈ positiveCarrierSet m hm
  rw [← hraw]
  exact (carrierCircle m hm j t).property

/-- Fixed Gauss order: alpha is positive pushed i, beta is base j. -/
def gaussDifference (ε : ℝ) (i j : Fin 2) : C(Torus, E3) :=
  ⟨fun q => baseEuclideanCircle m hm j q.2 - pushedEuclideanCircle m hm ε i q.1,
    ((baseEuclideanCircle m hm j).continuous.comp continuous_snd).sub
      ((pushedEuclideanCircle m hm ε i).continuous.comp continuous_fst)⟩

theorem gaussDifference_ne_zero (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (i j : Fin 2) (q : Torus) : gaussDifference m hm ε i j q ≠ 0 := by
  intro hzero
  have heq : baseEuclideanCircle m hm j q.2 = pushedEuclideanCircle m hm ε i q.1 :=
    sub_eq_zero.mp hzero
  exact Set.disjoint_left.mp (pushedEuclideanCircle_disjoint_baseEuclideanCircle m hm ε hε i j)
    ⟨q.1, rfl⟩ ⟨q.2, heq⟩

/-- One of the four actual continuous Gauss maps, with no map or separation
certificate supplied to the actual factory. -/
def actualTargetGaussMap (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (i j : Fin 2) : C(Torus, Sphere2) :=
  normalizeMap (gaussDifference m hm ε i j) (gaussDifference_ne_zero m hm ε hε i j)

/-- Literal normalized beta-minus-alpha vector in actual Euclidean E3. -/
theorem actualTargetGaussMap_apply (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (i j : Fin 2) (q : Torus) :
    (actualTargetGaussMap m hm ε hε i j q : E3) =
      ‖baseEuclideanCircle m hm j q.2 - pushedEuclideanCircle m hm ε i q.1‖⁻¹ •
        (baseEuclideanCircle m hm j q.2 - pushedEuclideanCircle m hm ε i q.1) := rfl

/-- Family indexed by the actual two physical loop indices, hence four maps. -/
def actualTargetGaussMaps (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) :
    Fin 2 → Fin 2 → C(Torus, Sphere2) := actualTargetGaussMap m hm ε hε

/-- A positive parameter constructed from the actual common separation width. -/
def positiveGaussSize : ℝ := TargetPushOffSeparation.separationWidth m hm / 2

theorem positiveGaussSize_mem :
    positiveGaussSize m hm ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) := by
  have h := TargetPushOffSeparation.separationWidth_pos m hm
  change 0 < TargetPushOffSeparation.separationWidth m hm / 2 ∧
    TargetPushOffSeparation.separationWidth m hm / 2 <
      TargetPushOffSeparation.separationWidth m hm
  constructor <;> linarith

/-- All four actual maps, with the parameter and every noncoincidence proof generated
internally from the same actual carrier. -/
def canonicalActualTargetGaussMaps : Fin 2 → Fin 2 → C(Torus, Sphere2) :=
  actualTargetGaussMaps m hm (positiveGaussSize m hm) (positiveGaussSize_mem m hm)

end KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
