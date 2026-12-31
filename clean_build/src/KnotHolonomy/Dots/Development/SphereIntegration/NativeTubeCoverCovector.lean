import KnotHolonomy.Dots.Development.SphereIntegration.TubeSourceCoframe

/-! Actual source-cover tangent frames and native covector Cartesian conversion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development.SingularAnalysis

/-- Evaluation on the genuine lifted source tangent cancels only the proved inclusion equivalence. -/
theorem nativeTubeSourceCoframe_lift (K : Representative) (nu : ℝ)
    (x : nativeTubeSourceOpen K) (i : Fin 3) (u : TangentSpace sourceModel (x : Source)) :
    nativeTubeSourceCoframe K nu x i ((nativeTubeSourceDerivativeEquiv K x).symm u) =
      tubeConeSourceCoframe K nu (x : Source) i u := by
  change tubeConeSourceCoframe K nu (x : Source) i
    (nativeTubeSourceDerivativeEquiv K x ((nativeTubeSourceDerivativeEquiv K x).symm u)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- Exact duality survives the actual open-source tangent conversion. -/
theorem nativeTubeSourceCoframe_frame (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (x : nativeTubeSourceOpen K) (i j : Fin 3) :
    nativeTubeSourceCoframe K nu x i (nativeTubeSourceConeFrame K nu x j) = if i = j then 1 else 0 := by
  change tubeConeSourceCoframe K nu (x : Source) i
    (nativeTubeSourceDerivativeEquiv K x ((nativeTubeSourceDerivativeEquiv K x).symm _)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact tubeConeSourceCoframe_frame K hnu x.property.2 i j

/-- The actual open-source frame spans its actual tangent space with the declared coframe. -/
theorem nativeTubeSourceCoframe_expansion (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (x : nativeTubeSourceOpen K) (u : TangentSpace sourceModel x) :
    (∑ j : Fin 3, nativeTubeSourceCoframe K nu x j u • nativeTubeSourceConeFrame K nu x j) = u := by
  apply (nativeTubeSourceDerivativeEquiv K x).injective
  simp only [map_sum, map_smul, nativeTubeSourceConeFrame, ContinuousLinearEquiv.apply_symm_apply]
  exact tubeConeSourceCoframe_expansion K hnu x.property.2 (nativeTubeSourceDerivativeEquiv K x u)

/-- Evaluation form of the genuine source-cover coframe identity. -/
theorem nativeTubeSourceCoframe_cover_apply (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (x : nativeTubeSourceOpen K) (i : Fin 3) (u : TangentSpace sourceModel x) :
    nativeTubeSourceCoframe K (n : ℝ) (nativeTubeSourceCover K n x) i
      (mfderiv sourceModel sourceModel (nativeTubeSourceCover K n) x u) =
      nativeTubeSourceCoframe K 1 x i u :=
  congrArg (fun L : TangentSpace sourceModel x →L[ℝ] ℝ => L u)
    (nativeTubeSourceCoframe_cover K hn x i)

/-- The full source differential takes the true-speed Euclidean polar unit frame to the base cone unit frame. -/
theorem nativeTubeSourceCover_frame (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (x : nativeTubeSourceOpen K) (j : Fin 3) :
    mfderiv sourceModel sourceModel (nativeTubeSourceCover K n) x
      (nativeTubeSourceConeFrame K 1 x j) =
      nativeTubeSourceConeFrame K (n : ℝ) (nativeTubeSourceCover K n x) j := by
  have he := nativeTubeSourceCoframe_expansion K (by exact_mod_cast hn : (n : ℝ) ≠ 0)
    (nativeTubeSourceCover K n x)
    (mfderiv sourceModel sourceModel (nativeTubeSourceCover K n) x (nativeTubeSourceConeFrame K 1 x j))
  simpa only [nativeTubeSourceCoframe_cover_apply K hn,
    nativeTubeSourceCoframe_frame K one_ne_zero, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using he.symm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exact covector expansion through the actual cover differential, including the longitude coefficient. -/
theorem nativeTubeSourceCover_covector (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (x : nativeTubeSourceOpen K)
    (a : TangentSpace sourceModel (nativeTubeSourceCover K n x) →L[ℝ] V)
    (u : TangentSpace sourceModel x) :
    a (mfderiv sourceModel sourceModel (nativeTubeSourceCover K n) x u) =
      ∑ j : Fin 3, nativeTubeSourceCoframe K 1 x j u •
        a (nativeTubeSourceConeFrame K (n : ℝ) (nativeTubeSourceCover K n x) j) := by
  have h := congrArg a (nativeTubeSourceCoframe_expansion K (by exact_mod_cast hn : (n : ℝ) ≠ 0)
    (nativeTubeSourceCover K n x) (mfderiv sourceModel sourceModel (nativeTubeSourceCover K n) x u))
  simpa only [map_sum, map_smul, nativeTubeSourceCoframe_cover_apply K hn] using h.symm

/-- The first Cartesian normal coefficient of the actual pulled source covector. -/
theorem nativeTubeSourceCover_covector_cartesian_zero (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (x : nativeTubeSourceOpen K)
    (a : TangentSpace sourceModel (nativeTubeSourceCover K n x) →L[ℝ] V) :
    a (mfderiv sourceModel sourceModel (nativeTubeSourceCover K n) x
      ((nativeTubeSourceDerivativeEquiv K x).symm (0, EuclideanSpace.single 0 1))) =
      (x.1.2 0 / ‖x.1.2‖) • a (nativeTubeSourceConeFrame K (n : ℝ) (nativeTubeSourceCover K n x) 1) -
      (x.1.2 1 / ‖x.1.2‖) • a (nativeTubeSourceConeFrame K (n : ℝ) (nativeTubeSourceCover K n x) 2) := by
  rw [nativeTubeSourceCover_covector K hn]
  simp [Fin.sum_univ_three, nativeTubeSourceCoframe_lift, tubeConeSourceCoframe_apply, NormalCone.radialForm_apply,
    NormalCone.angularForm_apply, NormalCone.coneAngularForm, NormalCone.inner_coordinates,
    NormalCone.radialUnit, NormalCone.angularUnit, NormalCone.quarterTurn,
    div_eq_mul_inv, mul_comm, sub_eq_add_neg]

/-- The second Cartesian normal coefficient uses the same positive rotation. -/
theorem nativeTubeSourceCover_covector_cartesian_one (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (x : nativeTubeSourceOpen K)
    (a : TangentSpace sourceModel (nativeTubeSourceCover K n x) →L[ℝ] V) :
    a (mfderiv sourceModel sourceModel (nativeTubeSourceCover K n) x
      ((nativeTubeSourceDerivativeEquiv K x).symm (0, EuclideanSpace.single 1 1))) =
      (x.1.2 1 / ‖x.1.2‖) • a (nativeTubeSourceConeFrame K (n : ℝ) (nativeTubeSourceCover K n x) 1) +
      (x.1.2 0 / ‖x.1.2‖) • a (nativeTubeSourceConeFrame K (n : ℝ) (nativeTubeSourceCover K n x) 2) := by
  rw [nativeTubeSourceCover_covector K hn]
  simp [Fin.sum_univ_three, nativeTubeSourceCoframe_lift, tubeConeSourceCoframe_apply, NormalCone.radialForm_apply,
    NormalCone.angularForm_apply, NormalCone.coneAngularForm, NormalCone.inner_coordinates,
    NormalCone.radialUnit, NormalCone.angularUnit, NormalCone.quarterTurn,
    div_eq_mul_inv, mul_comm]

end KnotHolonomy.Dots.Development.SphereIntegration
