import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollarL2
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2ConnectionBlock
import KnotHolonomy.Dots.Development.SphereIntegration.ConeOneFormPairing

/-!
# Literal variation of the actual native connection and spatial Hessian

All derivatives and frame contractions below are the pre-existing native ones.
No domain equality is an input.  The same-residue boundedness is supplied by
the independently proved native collar theorem when constructing the L2 map.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] LieRing.ofAssociativeRing

variable (K : Representative)
  (A A' : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2) (hA' : ∀ p v, A' p v ∈ su2)

/-- Literal matrix subtraction is respected by the faithful Hilbert form. -/
theorem nativeMatrixOneForm_sub (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    nativeMatrixOneForm K (A' - A) (fun p v => su2.sub_mem (hA' p v) (hA p v)) p v =
      nativeMatrixOneForm K A' hA' p v - nativeMatrixOneForm K A hA p v := by
  apply toActual.injective
  apply Subtype.val_injective
  change toMatrix _ = toMatrix _
  rw [map_sub, nativeMatrixOneForm_toMatrix, nativeMatrixOneForm_toMatrix,
    nativeMatrixOneForm_toMatrix]
  rfl

/-- The existing native covariant derivative uses the actual Hilbert commutator. -/
theorem nativeHilbertConnection_apply_bracket
    (σ : Complement K → HilbertSU2) (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    hilbertNativeAdjointConnection (𝓡 3) A hA σ p v =
      mvfderiv (𝓡 3) σ p v +
        SU2HolderBracket.bracket (nativeMatrixOneForm K A hA p v) (σ p) := by
  rw [hilbertNativeAdjointConnection_apply, SU2HolderBracket.bracket_apply]
  simp only [nativeMatrixOneForm, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, toActual.apply_symm_apply]

/-- Derivatives cancel in the difference of the two original native connections. -/
theorem nativeHilbertConnection_difference
    (σ : Complement K → HilbertSU2) (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    hilbertNativeAdjointConnection (𝓡 3) A' hA' σ p v -
        hilbertNativeAdjointConnection (𝓡 3) A hA σ p v =
      SU2HolderBracket.bracket
        (nativeMatrixOneForm K A' hA' p v - nativeMatrixOneForm K A hA p v) (σ p) := by
  rw [nativeHilbertConnection_apply_bracket, nativeHilbertConnection_apply_bracket]
  simp only [map_sub, sub_apply]
  abel

/-- Exact wedge-commutator variation of the original native exterior derivative. -/
theorem nativeSmoothD1_connection_difference
    (a : ConeSmoothOneForm K HilbertSU2) (p : Complement K)
    (v w : TangentSpace (𝓡 3) p) :
    nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A' hA') a p v w -
        nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA) a p v w =
      SU2HolderBracket.bracket
          (nativeMatrixOneForm K A' hA' p v - nativeMatrixOneForm K A hA p v) (a p w) -
        SU2HolderBracket.bracket
          (nativeMatrixOneForm K A' hA' p w - nativeMatrixOneForm K A hA p w) (a p v) := by
  simp only [nativeSmoothD1_apply, nativeCovariantExteriorDerivative_apply_extend,
    nativeHilbertConnection_apply_bracket, FiberBundle.extend_apply_self, map_sub, sub_apply]
  abel

/-- Bilinear contraction through the actual inverse metric equals the physical
orthonormal frame contraction, for the genuine su(2) commutator. -/
theorem nativeBracket_contraction {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (p : Complement K) (b a : TangentSpace (𝓡 3) p →L[ℝ] HilbertSU2) :
    (∑ i : Fin 3, SU2HolderBracket.bracket
      (b (complementCoordinateFrame K z₀ p (Pi.single i 1)))
      (a (nativeConeRaisedCoordinate K nu z₀ p i))) =
    ∑ j : Fin 3, SU2HolderBracket.bracket
      (b (patchedConeFrame K nu z₀ p j)) (a (patchedConeFrame K nu z₀ p j)) := by
  have hb (j : Fin 3) : b (patchedConeFrame K nu z₀ p j) = ∑ i : Fin 3,
      nativeCoordinateCovector K z₀ p i (patchedConeFrame K nu z₀ p j) •
        b (complementCoordinateFrame K z₀ p (Pi.single i 1)) := by
    have h := congrArg b (nativeCoordinateFrame_expansion K z₀ p (patchedConeFrame K nu z₀ p j))
    simp only [map_sum, map_smul] at h
    exact h.symm
  simp only [hb, nativeConeRaisedCoordinate_eq_frameSum K hnu, map_sum, map_smul,
    sum_apply, smul_apply]
  exact Finset.sum_comm

variable
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hreg' : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A' z.proj z.2))

/-- Exact connection variation of the existing cone-volume divergence.
The genuine coordinate density cancels; no weighted adjoint is substituted. -/
theorem nativeDivergence_connection_difference {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (a : ConeSmoothOneForm K HilbertSU2) (p : Complement K) :
    coneSmoothCoordinateDivergence K hnu z₀
        (hilbertNativeAdjointConnection (𝓡 3) A' hA')
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A' hA' hreg') a p -
      coneSmoothCoordinateDivergence K hnu z₀
        (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) a p =
      ∑ j : Fin 3, SU2HolderBracket.bracket
        (nativeMatrixOneForm K A' hA' p (patchedConeFrame K nu z₀ p j) -
          nativeMatrixOneForm K A hA p (patchedConeFrame K nu z₀ p j))
        (a p (patchedConeFrame K nu z₀ p j)) := by
  rw [coneSmoothCoordinateDivergence_apply, coneSmoothCoordinateDivergence_apply,
    ← smul_sub, ← Finset.sum_sub_distrib]
  simp_rw [nativeHilbertConnection_difference, map_smul]
  rw [← Finset.smul_sum, smul_smul,
    inv_mul_cancel₀ (nativeConeCoordinateDensity_pos K hnu z₀ p).ne', one_smul]
  exact nativeBracket_contraction K hnu z₀ p
    (nativeMatrixOneForm K A' hA' p - nativeMatrixOneForm K A hA p) (a p)

end KnotHolonomy.Dots.Development.FixedConeBridge
