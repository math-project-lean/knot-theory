import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I01
import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Full
import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Regular
import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Transport
import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Mixed
import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01RegularRecovery

/-!
The concrete 3D scalar-plus-covector family on the original boundary sphere.
Its full charts include the knot axis, its retained charts are the actual
complement charts, and every physical overlap has a concrete tagged lift.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Core
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry SingularAnalysis SU2HilbertTrace FixedCone CompatibleCover
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open BoundaryI01Atlas

abbrev E3 := BoundaryI01Atlas.E3
abbrev Fiber := BoundaryI01Transport.Fiber

def family {K : Representative} {n ell : ℕ} (u : BoundaryFullCore.Core K n ell) :
    BoundaryChart K → E3 → Fiber
  | .inl s => BoundaryI01Full.fullFamily u s
  | .inr p => BoundaryI01Regular.regularFamily u p

theorem family_smooth {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (hn : n ≠ 0) :
    NativeCompactCore.Smooth (taggedAtlas K n hn) (fun _ => Fiber) (family u) := by
  intro i
  cases i with
  | inl s => exact BoundaryI01Full.fullFamily_contDiffOn u s
  | inr p => exact BoundaryI01Regular.regularFamily_contDiffOn u p

theorem family_zeroOutside {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (hn : n ≠ 0) :
    NativeCompactCore.ZeroOutside (taggedAtlas K n hn) (fun _ => Fiber) (family u) := by
  intro i x hx
  cases i with
  | inl s => exact BoundaryI01Full.fullFamily_zeroOutside u s hx
  | inr p => exact BoundaryI01Regular.regularFamily_zeroOutside u p hx

/-- A single compact subset of the original S3 supports every chart. -/
theorem family_compactlySupported {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (hn : n ≠ 0) :
    NativeCompactCore.CompactlySupported (taggedAtlas K n hn) (fun _ => Fiber) (family u) := by
  refine ⟨univ, isCompact_univ, ?_⟩
  intro i x hx houtside
  exact False.elim (houtside (mem_univ _))

theorem family_deck {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (hn : n ≠ 0)
    (i : (taggedAtlas K n hn).Chart) (g : ZMod ((taggedAtlas K n hn).order i))
    (x : E3) (hx : x ∈ (taggedAtlas K n hn).domain i) :
    family u i ((taggedAtlas K n hn).deck i g x) =
      (BoundaryI01Transport.transport K n ell hn).deck i g x (family u i x) := by
  cases i with
  | inl s =>
    change BoundaryI01Full.fullFamily u s (fullDeck n hn g x) =
      BoundaryI01Transport.pairTransport (deckGauge ell (deckRoot n hn g))
        (fullDeck n hn g) (BoundaryI01Full.fullFamily u s x)
    rw [BoundaryI01Full.fullFamily_eq u s (fullDeck_mem K n hn s g hx),
      BoundaryI01Full.fullFamily_eq u s hx]
    exact Prod.ext (BoundaryI01Full.deck_scalar u hn s g hx)
      (BoundaryI01Full.deck_covector u hn s g hx)
  | inr p => rfl

theorem family_full_overlap {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (hn : n ≠ 0)
    (s t : Circle) (g : ZMod n) (x : E3)
    (hx : x ∈ (fullFullArrow K n hn s t g).domain) :
    family u (.inl t) ((fullFullArrow K n hn s t g).toFun x) =
      BoundaryI01Transport.pairTransport (deckGauge ell (deckRoot n hn g))
        (arrowDerivative (fullFullArrow K n hn s t g) x) (family u (.inl s) x) := by
  change BoundaryI01Full.fullFamily u t ((fullFullArrow K n hn s t g).toFun x) = _
  rw [BoundaryI01Full.fullFamily_eq u t ((fullFullArrow K n hn s t g).mapsTo hx)]
  change _ = BoundaryI01Transport.pairTransport _ _ (BoundaryI01Full.fullFamily u s x)
  rw [BoundaryI01Full.fullFamily_eq u s hx.2]
  exact Prod.ext (BoundaryI01Full.fullFull_scalar u hn s t g hx)
    (BoundaryI01Full.fullFull_covector u hn s t g hx)

theorem family_regular_overlap {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (hn : n ≠ 0)
    (p q : Complement K) (x : E3)
    (hx : x ∈ (regularRegularArrow K n p q).domain) :
    family u (.inr q) ((regularRegularArrow K n p q).toFun x) =
      BoundaryI01Transport.pairTransport 1
        (arrowDerivative (regularRegularArrow K n p q) x) (family u (.inr p) x) := by
  rw [BoundaryI01Transport.pairTransport_one]
  exact BoundaryI01Regular.regularFamily_arrow u (regularRegularArrow K n p q) p q rfl rfl hx

theorem family_overlap {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (hn : n ≠ 0)
    (a : (taggedAtlas K n hn).Arrow) (x : E3)
    (hx : x ∈ (taggedAtlas K n hn).arrowDomain a) :
    family u ((taggedAtlas K n hn).targetChart a) ((taggedAtlas K n hn).arrow a x) =
      (BoundaryI01Transport.transport K n ell hn).overlap a x
        (family u ((taggedAtlas K n hn).sourceChart a) x) := by
  cases a with
  | regular p q => exact family_regular_overlap u hn p q x hx
  | full s t g => exact family_full_overlap u hn s t g x hx
  | outward s p =>
    change BoundaryI01Regular.regularFamily u p ((fullRegularArrow K n hn s p).toFun x) =
      BoundaryI01Transport.pairTransport (killingGauge ell ((fullChart s).symm x).2)⁻¹
        (arrowDerivative (fullRegularArrow K n hn s p) x) (BoundaryI01Full.fullFamily u s x)
    rw [BoundaryI01Regular.regularFamily_eq u p ((fullRegularArrow K n hn s p).mapsTo hx),
      BoundaryI01Full.fullFamily_eq u s hx.1.1]
    exact BoundaryI01Mixed.mixedCoefficients_outward u hn s p x hx
  | inward s p x₀ hx₀ =>
    let b := inverseArrowAt (fullRegularArrow K n hn s p) x₀ hx₀
    change BoundaryI01Full.fullFamily u s (b.toFun x) =
      BoundaryI01Transport.pairTransport
        (killingGauge ell ((fullChart s).symm (b.toFun x)).2)
        (arrowDerivative b x) (BoundaryI01Regular.regularFamily u p x)
    rw [BoundaryI01Full.fullFamily_eq u s (b.mapsTo hx),
      BoundaryI01Regular.regularFamily_eq u p (b.domain_subset hx)]
    exact BoundaryI01Mixed.mixedCoefficients_inward u hn s p x₀ hx₀ x hx

theorem family_compatible {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (hn : n ≠ 0) :
    NativeCompactCore.Compatible (taggedAtlas K n hn) (fun _ => Fiber)
      (BoundaryI01Transport.transport K n ell hn) (family u) :=
  ⟨family_deck u hn, family_overlap u hn⟩

theorem family_add {K : Representative} {n ell : ℕ}
    (u v : BoundaryFullCore.Core K n ell) : family (u+v) = family u + family v := by
  funext i x
  cases i with
  | inl s => exact BoundaryI01Full.fullFamily_add u v s x
  | inr p => exact BoundaryI01Regular.regularFamily_add u v p x

theorem family_smul {K : Representative} {n ell : ℕ}
    (r : ℝ) (u : BoundaryFullCore.Core K n ell) : family (r • u) = r • family u := by
  funext i x
  cases i with
  | inl s => exact BoundaryI01Full.fullFamily_smul r u s x
  | inr p => exact BoundaryI01Regular.regularFamily_smul r u p x

def familyMap (K : Representative) (n ell : ℕ) :
    BoundaryFullCore.Core K n ell →ₗ[ℝ] (BoundaryChart K → E3 → Fiber) where
  toFun := family
  map_add' := family_add
  map_smul' := family_smul

/-- The adopted I01 carrier, with the actual boundary atlas and transport. -/
abbrev I01Core (K : Representative) (n ell : ℕ) (hn : n ≠ 0) :=
  NativeCompactCore.Core (taggedAtlas K n hn) (fun _ => Fiber)
    (BoundaryI01Transport.transport K n ell hn)

/-- The exact adopted constructor is applied to this concrete family, after
proving all four of its defining conditions. This does not assert surjectivity. -/
def toI01 {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (hn : n ≠ 0) : I01Core K n ell hn :=
  NativeCompactCore.ofFamily (family u) (family_smooth u hn) (family_compatible u hn)
    univ isCompact_univ (fun _ _ _ h => False.elim (h (mem_univ _)))
    (family_zeroOutside u hn)

@[simp] theorem toI01_val {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (hn : n ≠ 0) : (toI01 u hn).val = family u := rfl

def toI01Map (K : Representative) (n ell : ℕ) (hn : n ≠ 0) :
    BoundaryFullCore.Core K n ell →ₗ[ℝ] I01Core K n ell hn where
  toFun u := toI01 u hn
  map_add' u v := by
    apply Subtype.ext
    exact family_add u v
  map_smul' r u := by
    apply Subtype.ext
    exact family_smul r u

theorem familyMap_injective (K : Representative) (n ell : ℕ) :
    Injective (familyMap K n ell) := by
  intro u v h
  apply BoundaryI01RegularRecovery.regularFamilyMap_injective K n ell
  funext p x
  exact congrFun (congrFun h (.inr p)) x

/-- Faithful representation of the native core in the adopted I01 carrier.
No inverse on every I01 family is supplied by this theorem. -/
theorem toI01_injective (K : Representative) (n ell : ℕ) (hn : n ≠ 0) :
    Injective (fun u : BoundaryFullCore.Core K n ell => toI01 u hn) := by
  intro u v h
  apply familyMap_injective K n ell
  exact congrArg Subtype.val h

theorem toI01Map_injective (K : Representative) (n ell : ℕ) (hn : n ≠ 0) :
    Injective (toI01Map K n ell hn) := toI01_injective K n ell hn

/-- No physical overlap is omitted from the concrete I01 atlas. -/
theorem every_physical_overlap (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (i j : (taggedAtlas K n hn).Chart) (x y : E3)
    (hx : x ∈ (taggedAtlas K n hn).domain i)
    (hy : y ∈ (taggedAtlas K n hn).domain j)
    (h : (taggedAtlas K n hn).projection i x = (taggedAtlas K n hn).projection j y) :
    ∃ a : (taggedAtlas K n hn).Arrow,
      (taggedAtlas K n hn).sourceChart a = i ∧
      (taggedAtlas K n hn).targetChart a = j ∧
      x ∈ (taggedAtlas K n hn).arrowDomain a ∧
      (taggedAtlas K n hn).arrow a x = y :=
  taggedAtlas_lift_complete K n hn i j x y hx hy h

theorem family_full_scalar {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (s : Circle) (x : E3)
    (hx : x ∈ fullChartDomain K s) :
    (family u (.inl s) x).1 = BoundaryFullCore.cover u ((fullChart s).symm x) 0 := by
  change (BoundaryI01Full.fullFamily u s x).1 = _
  rw [BoundaryI01Full.fullFamily_eq u s hx]
  rfl

theorem family_full_covector {K : Representative} {n ell : ℕ}
    (u : BoundaryFullCore.Core K n ell) (s : Circle) (x : E3)
    (hx : x ∈ fullChartDomain K s) (w : E3) :
    (family u (.inl s) x).2 w =
      BoundaryFullCore.fullCovectorCLM K ((fullChart s).symm x)
        (BoundaryFullCore.cover u ((fullChart s).symm x))
        (mfderiv 𝓘(ℝ,E3) sourceModel (fullChart s).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)) := by
  change (BoundaryI01Full.fullFamily u s x).2 w = _
  rw [BoundaryI01Full.fullFamily_eq u s hx]
  rfl

def fullAxisCoordinate (s : Circle) : E3 :=
  fullChart s (s, (0 : KnotHolonomy.Dots.SharedGeometry.E2))

theorem fullAxisCoordinate_lift (s : Circle) :
    (fullChart s).symm (fullAxisCoordinate s) =
      (s, (0 : KnotHolonomy.Dots.SharedGeometry.E2)) :=
  (fullChart s).left_inv ((BoundaryI01Full.fullChart_source_iff s _).mpr
    (mem_chart_source BoundaryI01Atlas.E1 s))

theorem fullAxisCoordinate_mem (K : Representative) (s : Circle) :
    fullAxisCoordinate s ∈ fullChartDomain K s := by
  refine ⟨(fullChart s).map_source
    ((BoundaryI01Full.fullChart_source_iff s _).mpr (mem_chart_source BoundaryI01Atlas.E1 s)), ?_⟩
  change ‖(splitModel (fullChart s (s, (0 : KnotHolonomy.Dots.SharedGeometry.E2)))).2‖ < tubeRadius K
  rw [fullChart_apply, ContinuousLinearEquiv.apply_symm_apply]
  simpa using tubeRadius_pos K

theorem fullAxisCoordinate_projection (K : Representative) (n : ℕ) (s : Circle) :
    fullProjection K n s (fullAxisCoordinate s) = K s := by
  simp only [fullProjection, fullAxisCoordinate_lift, tubeSourceCover,
    normalCover_zero, tubeMap_zero]

/-- The literal I01 family has a nonzero scalar at every prescribed axis
point. Its one-form remains the actual tangential covector, in a separate slot. -/
theorem exists_nonzero_axis_scalar (K : Representative) (n ell : ℕ) (hn : n ≠ 0)
    (s : Circle) :
    ∃ u : I01Core K n ell hn, (u.val (.inl s) (fullAxisCoordinate s)).1 ≠ 0 := by
  obtain ⟨v,hv⟩ := BoundaryFullCore.exists_nonzero_axis_scalar K n ell s
  refine ⟨toI01 v hn, ?_⟩
  rw [toI01_val, family_full_scalar v s (fullAxisCoordinate s) (fullAxisCoordinate_mem K s),
    fullAxisCoordinate_lift]
  exact hv

end KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Core
