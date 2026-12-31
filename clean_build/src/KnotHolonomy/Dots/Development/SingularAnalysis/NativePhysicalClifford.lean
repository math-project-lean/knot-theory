import KnotHolonomy.Dots.Development.SingularAnalysis.SpatialClifford
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeFibers
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeHodgeOne

/-! The genuine intrinsic physical Clifford action on the actual native
0⊕1 fiber, using true Sharp and the positively oriented cone Hodge map. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Manifold
open scoped Manifold InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration SpatialHessian SU2HilbertTrace SU2OneForm

/-- Actual scalar-covector wedge a colored one-form, as a continuous bilinear native form. -/
def scalarColoredWedge (K : Representative) (p : Complement K)
    (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) (b : NativeOneForm K p) :
    TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] HilbertSU2 :=
  LinearMap.toContinuousLinearMap {
    toFun u := a u • b - a.smulRight (b u)
    map_add' u v := by
      ext w
      simp [map_add, add_smul, smul_add]
      module
    map_smul' c u := by
      ext w
      simp [map_smul, smul_sub, smul_smul]
      module }

theorem scalarColoredWedge_apply (K : Representative) (p : Complement K)
    (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) (b : NativeOneForm K p)
    (u v : TangentSpace (𝓡 3) p) :
    scalarColoredWedge K p a b u v = a u • b v - a v • b u := rfl

theorem scalarColoredWedge_self (K : Representative) (p : Complement K)
    (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) (b : NativeOneForm K p)
    (u : TangentSpace (𝓡 3) p) : scalarColoredWedge K p a b u u=0 := by
  rw [scalarColoredWedge_apply, sub_self]

/-- Intrinsic positive-divergence, negative-gradient and positive-Hodge Clifford action. -/
def nativeClifford (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) (u : ExtendedFiber K p) : ExtendedFiber K p :=
  (u.2 (patchedConeSharp K nu z₀ p a),
    -a.smulRight u.1 + patchedConeHodgeTwo K nu z₀ p (scalarColoredWedge K p a u.2))

/-- The intrinsic action is independent of the implementation anchor. -/
theorem nativeClifford_anchor_independent (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ z₁ : Circle) (p : Complement K)
    (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) (u : ExtendedFiber K p) :
    nativeClifford K nu z₀ p a u = nativeClifford K nu z₁ p a u := by
  rw [nativeClifford, nativeClifford, patchedConeSharp_anchor_independent K hnu z₀ z₁,
    patchedConeHodgeTwo_anchor_independent K hnu z₀ z₁ p _ (scalarColoredWedge_self K p a u.2)]

/-- Genuine Sharp evaluates a colored form by the exact physical frame contraction. -/
theorem nativeOneForm_apply_sharp (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K)
    (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) (b : NativeOneForm K p) :
    b (patchedConeSharp K nu z₀ p a) =
      ∑ i : Fin 3, a (patchedConeFrame K nu z₀ p i) • b (patchedConeFrame K nu z₀ p i) := by
  have h := congrArg b (patchedConeFrame_expansion K hnu z₀ p (patchedConeSharp K nu z₀ p a))
  simp only [map_sum,map_smul] at h
  have hi (i : Fin 3) : patchedConeCoframe K nu z₀ p i (patchedConeSharp K nu z₀ p a) =
      a (patchedConeFrame K nu z₀ p i) := by
    rw [patchedConeCoframe, patchedConeFlat_apply, patchedConeInner_symmetric, patchedConeInner_sharp K hnu]
  simp_rw [hi] at h
  exact h.symm

/-- Exact native-to-physical coordinate identity, retaining the positive frame and signs. -/
theorem nativeClifford_coordinates (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K)
    (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) (u : ExtendedFiber K p) :
    fiberCoordinates K nu z₀ p (nativeClifford K nu z₀ p a u) =
      cliffordVector (patchedConeCovectorL2Coordinates K nu z₀ p a) (fiberCoordinates K nu z₀ p u) := by
  ext i
  fin_cases i <;>
    simp [fiberCoordinates, nativeClifford, cliffordVector, patchedConeCovectorL2Coordinates,
      nativeOneForm_apply_sharp K hnu, Fin.sum_univ_three, patchedConeHodgeTwo_frame K hnu,
      scalarColoredWedge_apply, coneHodgeFirst, coneHodgeSecond] <;> abel

/-- Exact physical norm of the intrinsic native Clifford action. -/
theorem nativeClifford_norm_sq (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K)
    (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) (u : ExtendedFiber K p) :
    ‖fiberCoordinates K nu z₀ p (nativeClifford K nu z₀ p a u)‖^2 =
      patchedConeCometric K nu z₀ p a a * ‖fiberCoordinates K nu z₀ p u‖^2 := by
  rw [nativeClifford_coordinates K hnu, norm_cliffordVector_sq,
    patchedConeCovectorL2Coordinates_norm_sq K hnu]

/-- The exact intrinsic physical pairing identity, without replacing native inherited norms. -/
theorem nativeClifford_inner_self (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K)
    (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) (u : ExtendedFiber K p) :
    extendedInner K nu z₀ p (nativeClifford K nu z₀ p a u) (nativeClifford K nu z₀ p a u) =
      patchedConeCometric K nu z₀ p a a * extendedInner K nu z₀ p u u := by
  rw [← fiberCoordinates_norm_sq K hnu, nativeClifford_norm_sq K hnu,
    fiberCoordinates_norm_sq K hnu]

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
