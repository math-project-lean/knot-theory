import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCoverFiberDeck

/-! Literal finite-deck action on actual smooth compact regular-source tests. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm CompatibleCover

theorem nativeDeckRotation_one (K : Representative) (x : nativeTubeSourceOpen K) :
    nativeDeckRotation K 1 x = x := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact normalRotation_one x.1.2

theorem nativeDeckRotation_mul (K : Representative) (c d : Circle) (x : nativeTubeSourceOpen K) :
    nativeDeckRotation K (c*d) x = nativeDeckRotation K c (nativeDeckRotation K d x) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact normalRotation_mul c d x.1.2

/-- The actual normal rotation is a homeomorphism of the genuine punctured source. -/
def nativeDeckHomeomorph (K : Representative) (c : Circle) :
    nativeTubeSourceOpen K ≃ₜ nativeTubeSourceOpen K where
  toFun := nativeDeckRotation K c
  invFun := nativeDeckRotation K c⁻¹
  left_inv x := by rw [← nativeDeckRotation_mul,inv_mul_cancel,nativeDeckRotation_one]
  right_inv x := by rw [← nativeDeckRotation_mul,mul_inv_cancel,nativeDeckRotation_one]
  continuous_toFun := (nativeDeckRotation_contMDiff K c).continuous
  continuous_invFun := (nativeDeckRotation_contMDiff K c⁻¹).continuous

/-- Pull the test by the literal deck rotation and undo the full physical
fiber action. Fixed tests are exactly tensor/color equivariant tests. -/
def regularDeckTestAction (K : Representative) (ell : ℕ) (c : Circle)
    (F : nativeTubeSourceOpen K → RealForm) (x : nativeTubeSourceOpen K) : RealForm :=
  extendedDeckAction ell c⁻¹ (F (nativeDeckRotation K c x))

theorem regularDeckTestAction_one (K : Representative) (ell : ℕ)
    (F : nativeTubeSourceOpen K → RealForm) : regularDeckTestAction K ell 1 F = F := by
  funext x
  simp only [regularDeckTestAction,inv_one,nativeDeckRotation_one,extendedDeckAction_one]

theorem regularDeckTestAction_mul (K : Representative) (ell : ℕ) (c d : Circle)
    (F : nativeTubeSourceOpen K → RealForm) :
    regularDeckTestAction K ell c (regularDeckTestAction K ell d F) = regularDeckTestAction K ell (c*d) F := by
  funext x
  simp only [regularDeckTestAction,← extendedDeckAction_mul,← nativeDeckRotation_mul]
  rw [mul_comm d c,mul_inv_rev,mul_comm d⁻¹ c⁻¹]

/-- Actual C-infinity follows from genuine native deck smoothness and the
fixed physical linear isometry, retaining the form rotation. -/
theorem regularDeckTestAction_contMDiff (K : Representative) (ell : ℕ) (c : Circle)
    (F : nativeTubeSourceOpen K → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) :
    ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ (regularDeckTestAction K ell c F) :=
  (extendedDeckAction ell c⁻¹).toContinuousLinearEquiv.contDiff.contMDiff.comp
    (hF.comp (nativeDeckRotation_contMDiff K c))

theorem regularDeckTestAction_hasCompactSupport (K : Representative) (ell : ℕ) (c : Circle)
    (F : nativeTubeSourceOpen K → RealForm) (hF : HasCompactSupport F) :
    HasCompactSupport (regularDeckTestAction K ell c F) :=
  (hF.comp_homeomorph (nativeDeckHomeomorph K c)).comp_left (map_zero (extendedDeckAction ell c⁻¹))

/-- The real smaller-radius support condition survives the actual deck action. -/
theorem regularDeckTestAction_tsupport_radius (K : Representative) (ell : ℕ) (c : Circle)
    (F : nativeTubeSourceOpen K → RealForm) {R : ℝ}
    (hF : tsupport F ⊆ {x : nativeTubeSourceOpen K | ‖x.1.2‖ < R}) :
    tsupport (regularDeckTestAction K ell c F) ⊆ {x : nativeTubeSourceOpen K | ‖x.1.2‖ < R} := by
  have hs := tsupport_comp_subset (map_zero (extendedDeckAction ell c⁻¹))
    (F ∘ nativeDeckHomeomorph K c)
  rw [tsupport_comp_eq_preimage] at hs
  intro x hx
  have hh := hF (hs hx)
  change ‖normalRotation c x.1.2‖ < R at hh
  rwa [normalRotation_norm] at hh

/-- Fixedness under the actual finite root subgroup is precisely the previously
proved full tensor/color equivariance condition. -/
theorem regularDeckTestAction_fixed_iff (K : Representative) (n ell : ℕ)
    (F : nativeTubeSourceOpen K → RealForm) :
    (∀ c : Circle, c^n=1 → regularDeckTestAction K ell c F = F) ↔ NativeTensorDeckEquivariant K n ell F := by
  constructor
  · intro h c hc x
    have he := congrFun (h c hc) x
    have ht := congrArg (extendedDeckAction ell c) he
    change extendedDeckAction ell c (extendedDeckAction ell c⁻¹ (F (nativeDeckRotation K c x))) = _ at ht
    rw [← extendedDeckAction_mul,mul_inv_cancel,extendedDeckAction_one] at ht
    exact ht
  · intro h c hc
    funext x
    rw [regularDeckTestAction,h c hc x,← extendedDeckAction_mul,inv_mul_cancel,extendedDeckAction_one]

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
