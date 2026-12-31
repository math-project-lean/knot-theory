import KnotHolonomy.Geometry.StandardDiskIntrinsicExtension
import KnotHolonomy.Geometry.StandardDiskImmersion
import KnotHolonomy.Geometry.ImmersedDiskFiniteness
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Actual intrinsic proper and neat standard disks

The carrier, tangent identification, representative and oriented coordinates are
unchanged. Native C∞ constructs the actual ambient extension; it is not a field.
The total value adapter only reuses the frozen image/sign functions. Its derivative
is used exclusively at interior points, where a genuine open germ proves equality.
Finiteness and strong immersion normal forms are theorems, not certificates.
-/
noncomputable section
open Set hiding inclusion
open Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace KnotHolonomy.Geometry.IntrinsicImmersedDisk
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open StandardDiskManifold StandardDiskAmbientSmooth NeighborhoodImmersedDisk
attribute [local instance] diskChartedSpace disk_isManifold diskCompactSpace diskPathConnectedSpace

/-- Actual native derivative in the original Euclidean source and target coordinates. -/
def canonicalDerivative (h : Disk → E4) (p : Disk) : E2 →L[ℝ] E4 :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (h p)).toContinuousLinearMap.comp
    ((mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) h p).comp
      (inclusionTangent p).symm.toContinuousLinearMap)

/-- All-point normalization, including the genuine boundary tangent. -/
theorem canonicalDerivative_eq_of_neighborhood (h : Disk → E4) (F : E2 → E4)
    (U : Set E2) (hU : IsOpen U) (hDU : closedD2 ⊆ U)
    (hF : ContDiffOn ℝ ∞ F U) (hEq : ∀ p : Disk, F (p : E2) = h p) (p : Disk) :
    canonicalDerivative h p = fderiv ℝ F (p : E2) := by
  have heq : restriction F = h := funext hEq
  rw [← heq]
  unfold canonicalDerivative
  rw [restriction_mfderiv_eq F U hU hDU hF p]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- Actual tangent equivalences preserve injective-differential regularity. -/
theorem canonicalDerivative_injective_iff (h : Disk → E4) (p : Disk) :
    Injective (canonicalDerivative h p) ↔ Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) h p) := by
  constructor
  · intro hi v w hvw
    apply (inclusionTangent p).injective
    apply hi
    simp only [canonicalDerivative, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (h p)) hvw
  · intro hi
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (h p)).injective.comp
      (hi.comp (inclusionTangent p).symm.injective)

/-- Native proper disk with ordinary double transversality; no finiteness or extension field. -/
structure IntrinsicProperImmersedDisk (K : Representative) where
  map : Disk → E4
  smooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ map
  regular : ∀ p : Disk, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) map p)
  interior_mem : ∀ p : Disk, (p : E2) ∈ interiorD2 → ‖map p‖ < 1
  boundary_eq : ∀ z : Circle, map (boundaryCircle z) = ambientKnot K z
  noTriple : ∀ p q r : Disk, (p : E2) ∈ interiorD2 → (q : E2) ∈ interiorD2 →
    (r : E2) ∈ interiorD2 → map p = map q → map p = map r → p = q ∨ p = r ∨ q = r
  transverse : ∀ p q : Disk, (p : E2) ∈ interiorD2 → (q : E2) ∈ interiorD2 →
    p ≠ q → map p = map q →
    (canonicalDerivative map p).range ⊔ (canonicalDerivative map q).range = ⊤

/-- Neatness is separately the positive actual outward normal pairing. -/
structure IntrinsicNeatImmersedDisk (K : Representative) extends IntrinsicProperImmersedDisk K where
  neat : ∀ z : Circle,
    0 < ⟪ambientKnot K z, canonicalDerivative map (boundaryCircle z) (circlePoint z)⟫_ℝ

/-- A genuine global extension constructed from native smoothness, not chosen input data. -/
def extensionMap (h : Disk → E4) (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ h) : E2 → E4 :=
  (StandardDiskIntrinsicExtension.exists_global_ambient_extension h hh).choose

theorem extensionMap_smooth (h : Disk → E4) (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ h) :
    ContDiff ℝ ∞ (extensionMap h hh) :=
  (StandardDiskIntrinsicExtension.exists_global_ambient_extension h hh).choose_spec.1

@[simp] theorem extensionMap_values (h : Disk → E4) (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ h)
    (p : Disk) : extensionMap h hh (p : E2) = h p :=
  (StandardDiskIntrinsicExtension.exists_global_ambient_extension h hh).choose_spec.2 p

theorem extensionMap_derivative (h : Disk → E4) (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ h)
    (p : Disk) : fderiv ℝ (extensionMap h hh) (p : E2) = canonicalDerivative h p :=
  (canonicalDerivative_eq_of_neighborhood h _ univ isOpen_univ (subset_univ _)
    (extensionMap_smooth h hh).contDiffOn (extensionMap_values h hh) p).symm

variable {K : Representative}

/-- Literal proper restriction of an actual neighborhood disk. -/
def IntrinsicProperImmersedDisk.ofNeighborhood (D : NeighborhoodProperImmersedDisk K) :
    IntrinsicProperImmersedDisk K where
  map := intrinsicMap D
  smooth := intrinsicMap_contMDiff D
  regular := intrinsicMap_regular D
  interior_mem := fun p hp => D.interior_mem p hp
  boundary_eq := intrinsicMap_boundary D
  noTriple := by
    intro p q r hp hq hr hpq hpr
    rcases D.noTriple p hp q hq r hr hpq hpr with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  transverse := by
    intro p q hp hq hpq heq
    rw [canonicalDerivative_eq_of_neighborhood (intrinsicMap D) D.map D.smoothDomain D.smoothDomain_open
        D.closedD2_subset D.smooth (fun _ => rfl),
      canonicalDerivative_eq_of_neighborhood (intrinsicMap D) D.map D.smoothDomain D.smoothDomain_open
        D.closedD2_subset D.smooth (fun _ => rfl)]
    exact D.transverse p hp q hq (fun h => hpq (Subtype.ext h)) heq

/-- A native proper disk gives an actual globally smooth neighborhood disk. -/
def IntrinsicProperImmersedDisk.toNeighborhood (D : IntrinsicProperImmersedDisk K) :
    NeighborhoodProperImmersedDisk K where
  map := extensionMap D.map D.smooth
  smoothDomain := univ
  smoothDomain_open := isOpen_univ
  closedD2_subset := subset_univ _
  smooth := (extensionMap_smooth D.map D.smooth).contDiffOn
  regular := by
    intro p hp
    rw [extensionMap_derivative D.map D.smooth (⟨p, hp⟩ : Disk)]
    exact (canonicalDerivative_injective_iff D.map _).mpr (D.regular _)
  interior_mem := by
    intro p hp
    rw [extensionMap_values D.map D.smooth (⟨p, interiorD2_subset_closedD2 hp⟩ : Disk)]
    exact D.interior_mem _ hp
  boundary_eq := by
    intro z
    change extensionMap D.map D.smooth (↑(boundaryCircle z) : E2) = ambientKnot K z
    exact (extensionMap_values D.map D.smooth (boundaryCircle z)).trans (D.boundary_eq z)
  noTriple := by
    intro p hp q hq r hr hpq hpr
    let p' : Disk := ⟨p, interiorD2_subset_closedD2 hp⟩
    let q' : Disk := ⟨q, interiorD2_subset_closedD2 hq⟩
    let r' : Disk := ⟨r, interiorD2_subset_closedD2 hr⟩
    rw [extensionMap_values D.map D.smooth p', extensionMap_values D.map D.smooth q'] at hpq
    rw [extensionMap_values D.map D.smooth p', extensionMap_values D.map D.smooth r'] at hpr
    rcases D.noTriple p' q' r' hp hq hr hpq hpr with h | h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (Or.inl (congrArg Subtype.val h))
    · exact Or.inr (Or.inr (congrArg Subtype.val h))
  transverse := by
    intro p hp q hq hpq heq
    let p' : Disk := ⟨p, interiorD2_subset_closedD2 hp⟩
    let q' : Disk := ⟨q, interiorD2_subset_closedD2 hq⟩
    rw [extensionMap_derivative D.map D.smooth p', extensionMap_derivative D.map D.smooth q']
    rw [extensionMap_values D.map D.smooth p', extensionMap_values D.map D.smooth q'] at heq
    exact D.transverse p' q' hp hq (fun h => hpq (congrArg Subtype.val h)) heq

@[simp] theorem IntrinsicProperImmersedDisk.toNeighborhood_values (D : IntrinsicProperImmersedDisk K)
    (p : Disk) : D.toNeighborhood.map (p : E2) = D.map p := extensionMap_values D.map D.smooth p

theorem IntrinsicProperImmersedDisk.toNeighborhood_derivative (D : IntrinsicProperImmersedDisk K)
    (p : Disk) : fderiv ℝ D.toNeighborhood.map (p : E2) = canonicalDerivative D.map p :=
  extensionMap_derivative D.map D.smooth p

@[simp] theorem IntrinsicProperImmersedDisk.ofNeighborhood_map (D : NeighborhoodProperImmersedDisk K) :
    (IntrinsicProperImmersedDisk.ofNeighborhood D).map = intrinsicMap D := rfl

@[simp] theorem IntrinsicProperImmersedDisk.ofNeighborhood_toNeighborhood_map
    (D : IntrinsicProperImmersedDisk K) :
    (IntrinsicProperImmersedDisk.ofNeighborhood D.toNeighborhood).map = D.map :=
  funext D.toNeighborhood_values

/-- Actual neat restriction retains the same literal boundary representative. -/
def IntrinsicNeatImmersedDisk.ofNeighborhood (D : NeighborhoodNeatImmersedDisk K) :
    IntrinsicNeatImmersedDisk K where
  toIntrinsicProperImmersedDisk := IntrinsicProperImmersedDisk.ofNeighborhood D.toNeighborhoodProperImmersedDisk
  neat := by
    intro z
    change 0 < ⟪ambientKnot K z,
      canonicalDerivative (intrinsicMap D.toNeighborhoodProperImmersedDisk) (boundaryCircle z) (circlePoint z)⟫_ℝ
    rw [canonicalDerivative_eq_of_neighborhood (intrinsicMap D.toNeighborhoodProperImmersedDisk)
      D.map D.smoothDomain D.smoothDomain_open D.closedD2_subset D.smooth (fun _ => rfl) (boundaryCircle z)]
    exact D.neat z

/-- Actual neat extension uses the proved boundary derivative normalization. -/
def IntrinsicNeatImmersedDisk.toNeighborhood (D : IntrinsicNeatImmersedDisk K) :
    NeighborhoodNeatImmersedDisk K where
  toNeighborhoodProperImmersedDisk := D.toIntrinsicProperImmersedDisk.toNeighborhood
  neat := by
    intro z
    change 0 < ⟪ambientKnot K z,
      fderiv ℝ D.toIntrinsicProperImmersedDisk.toNeighborhood.map (↑(boundaryCircle z) : E2) (circlePoint z)⟫_ℝ
    rw [D.toIntrinsicProperImmersedDisk.toNeighborhood_derivative (boundaryCircle z)]
    exact D.neat z

@[simp] theorem IntrinsicNeatImmersedDisk.toNeighborhood_values (D : IntrinsicNeatImmersedDisk K)
    (p : Disk) : D.toNeighborhood.map (p : E2) = D.map p :=
  D.toIntrinsicProperImmersedDisk.toNeighborhood_values p

theorem IntrinsicNeatImmersedDisk.toNeighborhood_derivative (D : IntrinsicNeatImmersedDisk K)
    (p : Disk) : fderiv ℝ D.toNeighborhood.map (p : E2) = canonicalDerivative D.map p :=
  D.toIntrinsicProperImmersedDisk.toNeighborhood_derivative p

/-- Total value adapter only: no boundary differentiability is claimed. -/
def diskValueMap (h : Disk → E4) : E2 → E4 := by
  classical
  exact fun x => if hx : x ∈ closedD2 then h ⟨x, hx⟩ else 0

@[simp] theorem diskValueMap_values (h : Disk → E4) (p : Disk) : diskValueMap h (p : E2) = h p := by
  simp only [diskValueMap, dite_eq_left p.property]

/-- A literal open interior germ, independently of boundary behavior of the adapter. -/
theorem diskValueMap_eventuallyEq (h : Disk → E4) (F : E2 → E4)
    (hEq : ∀ p : Disk, F (p : E2) = h p) (p : E2) (hp : p ∈ interiorD2) :
    diskValueMap h =ᶠ[𝓝 p] F := by
  filter_upwards [Metric.isOpen_ball.mem_nhds hp] with x hx
  have hxD : x ∈ closedD2 := interiorD2_subset_closedD2 hx
  exact (diskValueMap_values h (⟨x, hxD⟩ : Disk)).trans (hEq ⟨x, hxD⟩).symm

/-- Actual signed-image derivatives are evaluated only on the strict interior. -/
theorem diskValueMap_fderiv_eq (h : Disk → E4) (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ h)
    (p : Disk) (hp : (p : E2) ∈ interiorD2) :
    fderiv ℝ (diskValueMap h) (p : E2) = canonicalDerivative h p :=
  (diskValueMap_eventuallyEq h _ (extensionMap_values h hh) p hp).fderiv_eq.trans
    (extensionMap_derivative h hh p)

/-- Congruence of the frozen signed image function needs interior jets only. -/
theorem positiveDoubleImages_eq_of_eqOn_interiorD2 {f g : E2 → E4}
    (hEq : EqOn f g interiorD2) (hDeriv : EqOn (fderiv ℝ f) (fderiv ℝ g) interiorD2) :
    positiveDoubleImages f = positiveDoubleImages g := by
  have hSub : ∀ {a b : E2 → E4}, EqOn a b interiorD2 →
      EqOn (fderiv ℝ a) (fderiv ℝ b) interiorD2 → positiveDoubleImages a ⊆ positiveDoubleImages b := by
    intro a b h hd x hx
    obtain ⟨p, hp, q, hq, hpq, hpx, hqx, hpos⟩ := hx
    rw [doublePointDeterminant_eq_of_fderiv_eq (hd hp) (hd hq)] at hpos
    exact ⟨p, hp, q, hq, hpq, (h hp).symm.trans hpx, (h hq).symm.trans hqx, hpos⟩
  exact Subset.antisymm (hSub hEq hDeriv) (hSub hEq.symm hDeriv.symm)

/-- Reuse the actual frozen total image set, without copying its definition. -/
def intrinsicDoubleImages (h : Disk → E4) : Set E4 := doubleImages (diskValueMap h)

/-- Reuse the actual frozen determinant sign and positive image set. -/
def intrinsicPositiveDoubleImages (h : Disk → E4) : Set E4 := positiveDoubleImages (diskValueMap h)

/-- Both actual sets are independent of the actual smooth extension. -/
theorem intrinsicImages_eq_of_disk_values (h : Disk → E4) (F : E2 → E4)
    (hEq : ∀ p : Disk, F (p : E2) = h p) :
    intrinsicDoubleImages h = doubleImages F ∧ intrinsicPositiveDoubleImages h = positiveDoubleImages F := by
  have hv : EqOn (diskValueMap h) F closedD2 := fun p hp =>
    (diskValueMap_values h (⟨p, hp⟩ : Disk)).trans (hEq ⟨p, hp⟩).symm
  refine ⟨doubleImages_eq_of_eqOn_closedD2 hv, ?_⟩
  exact positiveDoubleImages_eq_of_eqOn_interiorD2 (hv.mono interiorD2_subset_closedD2)
    (fun p hp => (diskValueMap_eventuallyEq h F hEq p hp).fderiv_eq)

/-- Exact actual standard-coordinate sign normalization at two interior preimages. -/
theorem intrinsicDoublePointDeterminant_eq (h : Disk → E4)
    (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ h) (p q : Disk)
    (hp : (p : E2) ∈ interiorD2) (hq : (q : E2) ∈ interiorD2) :
    doublePointDeterminant (diskValueMap h) (p : E2) (q : E2) =
      (DoublePointTransversality.tangentMatrix (canonicalDerivative h p) (canonicalDerivative h q)).det := by
  unfold doublePointDeterminant
  rw [← DoublePointTransversality.tangentMatrix_fderiv, diskValueMap_fderiv_eq h hh p hp,
    diskValueMap_fderiv_eq h hh q hq]

/-- Literal total count, after geometrically proved finiteness below. -/
def intrinsicTotalDoublePointCount (D : IntrinsicProperImmersedDisk K) : ℕ := (intrinsicDoubleImages D.map).ncard

/-- Literal positive count with the unchanged frozen orientation. -/
def intrinsicPositiveDoublePointCount (D : IntrinsicProperImmersedDisk K) : ℕ :=
  (intrinsicPositiveDoubleImages D.map).ncard

theorem IntrinsicProperImmersedDisk.toNeighborhood_images (D : IntrinsicProperImmersedDisk K) :
    intrinsicDoubleImages D.map = doubleImages D.toNeighborhood.map ∧
      intrinsicPositiveDoubleImages D.map = positiveDoubleImages D.toNeighborhood.map :=
  intrinsicImages_eq_of_disk_values D.map D.toNeighborhood.map D.toNeighborhood_values

theorem IntrinsicProperImmersedDisk.ofNeighborhood_images (D : NeighborhoodProperImmersedDisk K) :
    intrinsicDoubleImages (IntrinsicProperImmersedDisk.ofNeighborhood D).map = doubleImages D.map ∧
      intrinsicPositiveDoubleImages (IntrinsicProperImmersedDisk.ofNeighborhood D).map = positiveDoubleImages D.map :=
  intrinsicImages_eq_of_disk_values (intrinsicMap D) D.map (fun _ => rfl)

/-- Actual weak-proper finiteness: no neatness, noTriple or finite-set field is needed. -/
theorem IntrinsicProperImmersedDisk.doubleImages_finite (D : IntrinsicProperImmersedDisk K) :
    (intrinsicDoubleImages D.map).Finite := by
  rw [D.toNeighborhood_images.1]
  exact ImmersedDiskFiniteness.doubleImages_finite K D.toNeighborhood.map
    (extensionMap_smooth D.map D.smooth) D.toNeighborhood.regular D.toNeighborhood.boundary_eq
    D.toNeighborhood.interior_mem (fun p hp q hq hpq heq =>
      (DoublePointTransversality.doublePointDeterminant_ne_zero_iff _ _ _).mpr
        (D.toNeighborhood.transverse p hp q hq hpq heq))

theorem IntrinsicProperImmersedDisk.positiveDoubleImages_finite (D : IntrinsicProperImmersedDisk K) :
    (intrinsicPositiveDoubleImages D.map).Finite :=
  D.doubleImages_finite.subset (positiveDoubleImages_subset _)

theorem intrinsicPositiveDoublePointCount_le_total (D : IntrinsicProperImmersedDisk K) :
    intrinsicPositiveDoublePointCount D ≤ intrinsicTotalDoublePointCount D :=
  Set.ncard_le_ncard (positiveDoubleImages_subset _) D.doubleImages_finite

/-- Genuine native strong immersion follows from the frozen actual boundary normal forms. -/
theorem IntrinsicProperImmersedDisk.isImmersion (D : IntrinsicProperImmersedDisk K) :
    IsImmersion (𝓡∂ 2) 𝓘(ℝ, E4) ∞ D.map := by
  have hEq : intrinsicMap D.toNeighborhood = D.map := funext D.toNeighborhood_values
  exact (StandardDiskImmersion.intrinsicMap_isImmersion D.toNeighborhood).congr hEq

/-- Actual native smooth embedding from the proved normal forms and literal disk injectivity. -/
theorem IntrinsicProperImmersedDisk.isSmoothEmbedding_of_injective (D : IntrinsicProperImmersedDisk K)
    (hi : Injective D.map) : IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E4) ∞ D.map :=
  ⟨D.isImmersion, D.smooth.continuous.isClosedEmbedding hi |>.isEmbedding⟩

/-- Proper interior and literal sphere boundary force the actual outward normal pairing to be nonnegative. -/
theorem IntrinsicProperImmersedDisk.boundaryNormalPairing_nonneg
    (D : IntrinsicProperImmersedDisk K) (z : Circle) :
    0 ≤ ⟪ambientKnot K z, canonicalDerivative D.map (boundaryCircle z) (circlePoint z)⟫_ℝ := by
  let F := D.toNeighborhood.map
  have hF : ContDiff ℝ ∞ F := extensionMap_smooth D.map D.smooth
  have hb : F (circlePoint z) = ambientKnot K z := D.toNeighborhood.boundary_eq z
  have hd : fderiv ℝ F (circlePoint z) = canonicalDerivative D.map (boundaryCircle z) :=
    D.toNeighborhood_derivative (boundaryCircle z)
  let g : ℝ → ℝ := fun t => ‖F (t • circlePoint z)‖ ^ 2
  have hLine : HasDerivAt (fun t : ℝ => F (t • circlePoint z))
      (fderiv ℝ F (circlePoint z) (circlePoint z)) 1 := by
    have hOuter : HasFDerivAt F (fderiv ℝ F (circlePoint z)) ((fun t : ℝ => t • circlePoint z) 1) := by
      simpa only [one_smul] using (hF.differentiable (by simp) (circlePoint z)).hasFDerivAt
    simpa only [Function.comp_def, id_eq, one_smul] using
      hOuter.comp_hasDerivAt 1 ((hasDerivAt_id (1 : ℝ)).smul_const (circlePoint z))
  have hDeriv : HasDerivAt g
      (2 * ⟪ambientKnot K z, canonicalDerivative D.map (boundaryCircle z) (circlePoint z)⟫_ℝ) 1 := by
    have hs := hLine.norm_sq
    simpa only [g, one_smul, hb, hd] using hs
  have hMax : IsMaxOn g (Icc (0 : ℝ) 1) 1 := by
    rw [isMaxOn_iff]
    intro t ht
    change ‖F (t • circlePoint z)‖ ^ 2 ≤ ‖F (1 • circlePoint z)‖ ^ 2
    rw [one_smul, hb, ambientKnot_norm]
    by_cases ht1 : t = 1
    · simp only [ht1, one_smul, hb, ambientKnot_norm]
      exact le_rfl
    · have htI : t • circlePoint z ∈ interiorD2 := by
        simpa only [interiorD2, Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg ht.1, circlePoint_norm, mul_one] using lt_of_le_of_ne ht.2 ht1
      have hn := D.toNeighborhood.interior_mem (t • circlePoint z) htI
      nlinarith [norm_nonneg (F (t • circlePoint z))]
  have hTangent : (-1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 1 := by
    have hs : segment ℝ (1 : ℝ) 0 ⊆ Icc (0 : ℝ) 1 := by
      rw [segment_symm, segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1)]
    simpa only [zero_sub] using sub_mem_posTangentConeAt_of_segment_subset hs
  have hNonpos := hMax.isLocalMaxOn.hasFDerivWithinAt_nonpos
    hDeriv.hasFDerivAt.hasFDerivWithinAt hTangent
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hNonpos
  nlinarith

/-- On a proper disk, strict positive normal pairing is exactly nonzero pairing. -/
theorem IntrinsicProperImmersedDisk.boundaryNormalPairing_pos_iff_ne_zero
    (D : IntrinsicProperImmersedDisk K) (z : Circle) :
    0 < ⟪ambientKnot K z, canonicalDerivative D.map (boundaryCircle z) (circlePoint z)⟫_ℝ ↔
      ⟪ambientKnot K z, canonicalDerivative D.map (boundaryCircle z) (circlePoint z)⟫_ℝ ≠ 0 :=
  ⟨ne_of_gt, fun h => lt_of_le_of_ne (D.boundaryNormalPairing_nonneg z) h.symm⟩

/-- Nonzero actual boundary-normal derivative constructs neat data; properness alone does not. -/
def IntrinsicProperImmersedDisk.withNeat (D : IntrinsicProperImmersedDisk K)
    (h : ∀ z : Circle, ⟪ambientKnot K z,
      canonicalDerivative D.map (boundaryCircle z) (circlePoint z)⟫_ℝ ≠ 0) : IntrinsicNeatImmersedDisk K where
  toIntrinsicProperImmersedDisk := D
  neat := fun z => (D.boundaryNormalPairing_pos_iff_ne_zero z).mpr (h z)

/-- Exact interpretation of neatness over the same literal proper map and records. -/
theorem IntrinsicProperImmersedDisk.exists_neat_iff_boundaryNormalPairing_ne_zero
    (D : IntrinsicProperImmersedDisk K) :
    (∃ N : IntrinsicNeatImmersedDisk K, N.toIntrinsicProperImmersedDisk = D) ↔
      ∀ z : Circle, ⟪ambientKnot K z,
        canonicalDerivative D.map (boundaryCircle z) (circlePoint z)⟫_ℝ ≠ 0 := by
  constructor
  · rintro ⟨N, rfl⟩ z
    exact ne_of_gt (N.neat z)
  · intro h
    exact ⟨D.withNeat h, rfl⟩

/-- The actual constructed neighborhood receiver is globally C∞, although its record only needs a neighborhood. -/
theorem IntrinsicProperImmersedDisk.toNeighborhood_smooth (D : IntrinsicProperImmersedDisk K) :
    ContDiff ℝ ∞ D.toNeighborhood.map := extensionMap_smooth D.map D.smooth

/-- Canonical derivative of every literal restriction agrees with the original neighborhood derivative. -/
theorem IntrinsicProperImmersedDisk.ofNeighborhood_derivative (D : NeighborhoodProperImmersedDisk K)
    (p : Disk) : canonicalDerivative (IntrinsicProperImmersedDisk.ofNeighborhood D).map p =
      fderiv ℝ D.map (p : E2) :=
  canonicalDerivative_eq_of_neighborhood (intrinsicMap D) D.map D.smoothDomain D.smoothDomain_open
    D.closedD2_subset D.smooth (fun _ => rfl) p

/-- The ambient round trip preserves actual disk values, without recovering arbitrary off-disk data. -/
theorem IntrinsicProperImmersedDisk.neighborhoodRoundTrip_values (D : NeighborhoodProperImmersedDisk K) :
    EqOn (IntrinsicProperImmersedDisk.ofNeighborhood D).toNeighborhood.map D.map closedD2 :=
  fun p hp => (IntrinsicProperImmersedDisk.ofNeighborhood D).toNeighborhood_values (⟨p, hp⟩ : Disk)

/-- Every boundary and interior first jet is preserved by the actual ambient round trip. -/
theorem IntrinsicProperImmersedDisk.neighborhoodRoundTrip_derivative (D : NeighborhoodProperImmersedDisk K) :
    EqOn (fderiv ℝ (IntrinsicProperImmersedDisk.ofNeighborhood D).toNeighborhood.map)
      (fderiv ℝ D.map) closedD2 :=
  fun p hp => ((IntrinsicProperImmersedDisk.ofNeighborhood D).toNeighborhood_derivative (⟨p, hp⟩ : Disk)).trans
    (IntrinsicProperImmersedDisk.ofNeighborhood_derivative D ⟨p, hp⟩)

/-- The actual ambient round trip preserves both unchanged image sets. -/
theorem IntrinsicProperImmersedDisk.neighborhoodRoundTrip_images (D : NeighborhoodProperImmersedDisk K) :
    doubleImages (IntrinsicProperImmersedDisk.ofNeighborhood D).toNeighborhood.map = doubleImages D.map ∧
      positiveDoubleImages (IntrinsicProperImmersedDisk.ofNeighborhood D).toNeighborhood.map =
        positiveDoubleImages D.map :=
  ⟨(IntrinsicProperImmersedDisk.ofNeighborhood D).toNeighborhood_images.1.symm.trans
      (IntrinsicProperImmersedDisk.ofNeighborhood_images D).1,
    (IntrinsicProperImmersedDisk.ofNeighborhood D).toNeighborhood_images.2.symm.trans
      (IntrinsicProperImmersedDisk.ofNeighborhood_images D).2⟩

/-- Exact actual total and signed counts of the constructed proper neighborhood extension. -/
theorem IntrinsicProperImmersedDisk.toNeighborhood_counts (D : IntrinsicProperImmersedDisk K) :
    intrinsicTotalDoublePointCount D = (doubleImages D.toNeighborhood.map).ncard ∧
      intrinsicPositiveDoublePointCount D = (positiveDoubleImages D.toNeighborhood.map).ncard :=
  ⟨congrArg Set.ncard D.toNeighborhood_images.1, congrArg Set.ncard D.toNeighborhood_images.2⟩

/-- The same literal native map is recovered from its actual neat ambient extension. -/
@[simp] theorem IntrinsicNeatImmersedDisk.ofNeighborhood_toNeighborhood_map (D : IntrinsicNeatImmersedDisk K) :
    (IntrinsicNeatImmersedDisk.ofNeighborhood D.toNeighborhood).map = D.map :=
  funext D.toNeighborhood_values
end KnotHolonomy.Geometry.IntrinsicImmersedDisk





