import KnotHolonomy.Dots.Development.SphereIntegration.ConeSmoothDivergence

/-! Actual native one-form pairing in orthonormal and coordinate/raised frames.
The coefficient target has its existing real Hilbert structure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Metric Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry

/-- Expansion through the actual coordinate derivative and its proved inverse. -/
theorem nativeCoordinateFrame_expansion (K : Representative) (z₀ : Circle) (p : Complement K)
    (u : TangentSpace (𝓡 3) p) :
    (∑ i : Fin 3, nativeCoordinateCovector K z₀ p i u •
      complementCoordinateFrame K z₀ p (Pi.single i 1)) = u := by
  let v := mvfderiv (𝓡 3) (complementCoordinates K z₀) p u
  have hv : (∑ i : Fin 3, v i • (Pi.single i (1 : ℝ) : R3)) = v := by
    ext j
    simp [Pi.single_apply]
  have h := congrArg (complementCoordinateFrame K z₀ p) hv
  simp only [map_sum, map_smul] at h
  have hi : complementCoordinateFrame K z₀ p v = u :=
    (complementCoordinateDerivativeEquiv K z₀ p).symm_apply_apply u
  exact h.trans hi

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Literal physical frame sum on genuine native covectors; no inherited norm is redefined. -/
def nativeConeOneFormInner (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (a b : TangentSpace (𝓡 3) p →L[ℝ] V) : ℝ :=
  ∑ j : Fin 3, ⟪a (patchedConeFrame K nu z₀ p j), b (patchedConeFrame K nu z₀ p j)⟫_ℝ

/-- Exact inverse-metric expression in actual coordinate and raised coordinate vectors. -/
theorem nativeConeOneFormInner_coordinate (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (a b : TangentSpace (𝓡 3) p →L[ℝ] V) :
    nativeConeOneFormInner K nu z₀ p a b = ∑ i : Fin 3,
      ⟪a (complementCoordinateFrame K z₀ p (Pi.single i 1)), b (nativeConeRaisedCoordinate K nu z₀ p i)⟫_ℝ := by
  have ha (j : Fin 3) : a (patchedConeFrame K nu z₀ p j) = ∑ i : Fin 3,
      nativeCoordinateCovector K z₀ p i (patchedConeFrame K nu z₀ p j) •
        a (complementCoordinateFrame K z₀ p (Pi.single i 1)) := by
    have h := congrArg a (nativeCoordinateFrame_expansion K z₀ p (patchedConeFrame K nu z₀ p j))
    simp only [map_sum, map_smul] at h
    exact h.symm
  simp only [nativeConeOneFormInner, ha, sum_inner, real_inner_smul_left,
    nativeConeRaisedCoordinate_eq_frameSum K hnu, map_sum, map_smul,
    inner_sum, real_inner_smul_right]
  exact Finset.sum_comm

/-- Actual vector-valued regularity of the smooth native field contraction. -/
theorem coneSmoothOneFormEvaluate_contMDiff (K : Representative) (a : ConeSmoothOneForm K V)
    (X : (p : Complement K) → TangentSpace (𝓡 3) p)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 3) (Complement K)))) :
    ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (fun p => a p (X p)) :=
  (contMDiff_trivial_section_iff (𝓡 3) V _).mp
    (coneSmoothOneFormEvaluate K X hX a).contMDiff

end KnotHolonomy.Dots.Development.SphereIntegration
