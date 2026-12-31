import KnotHolonomy.Dots.Development.GaugeGeometry.NativeVectorFieldCharts

/-!
# Actual native curvature for dependent vector fields on the knot complement

The Lie bracket is Mathlib's genuine mlieBracket on the actual tangent bundle.
The conclusion uses the one existing complementCurvature tensor. Native chart
germs and the proved variable-direction correction supply the global formula;
no independent curvature carrier, formal differential or flatness axiom is used.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise Topology
open Bundle Manifold Function Filter Set
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- The actual manifold Lie bracket has exactly the coordinate bracket in
the genuine centered chart, by Mathlib's native definition and chart derivative. -/
theorem complementNativeChartField_lieBracket_center (K : Representative) (p : Complement K)
    (X Y : (q : Complement K) → TangentSpace (𝓡 3) q) :
    VectorField.lieBracket ℝ (complementNativeChartField K p X) (complementNativeChartField K p Y)
        (extChartAt (𝓡 3) p p) =
      chartVelocity K p p (VectorField.mlieBracket (𝓡 3) X Y p) := by
  have hfield (Z : (q : Complement K) → TangentSpace (𝓡 3) q) :
      complementNativeChartField K p Z = VectorField.mpullbackWithin
        𝓘(ℝ, ComplementCoordinates) (𝓡 3) (extChartAt (𝓡 3) p).symm Z univ := by
    funext x
    unfold complementNativeChartField
    rw [ModelWithCorners.range_eq_univ]
    rfl
  rw [hfield X, hfield Y]
  simp only [VectorField.mlieBracket, VectorField.mlieBracketWithin, VectorField.mpullback_apply,
    preimage_univ, ModelWithCorners.range_eq_univ, inter_univ, VectorField.lieBracketWithin_univ,
    chartVelocity, mvfderiv, mfderiv_extChartAt_self, ContinuousLinearMap.inverse_id,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rfl

/-- Iterated native chart differentiation along actual pulled-back fields
is precisely the original native second derivative, by equality of genuine germs. -/
theorem complementChartNativeDerivative_iterated_along (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ q u, A q u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : Complement K → su2) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, su2) ∞ σ)
    (p : Complement K) (X Y : (q : Complement K) → TangentSpace (𝓡 3) q)
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (Y q : TangentBundle (𝓡 3) (Complement K)))) :
    let x := extChartAt (𝓡 3) p p
    let Φ := fun y => σ ((extChartAt (𝓡 3) p).symm y)
    complementChartNativeDerivative K A hA p
      (fun y => complementChartNativeDerivative K A hA p Φ y (complementNativeChartField K p Y y))
      x (complementNativeChartField K p X x) =
      nativeAdjointConnection (𝓡 3) A hA
        (fun q => nativeAdjointConnection (𝓡 3) A hA σ q (Y q)) p (X p) := by
  have hYσ := nativeAdjointConnection_along_contMDiff (𝓡 3) A hA hreg σ hσ Y hY
  have hg := complementChartNativeDerivative_along_eventuallyEq K A hA σ
    (hσ.mdifferentiable (by simp)) p Y
  have hc := complementChartNativeDerivative_congr_of_eventuallyEq K A hA p hg
    (complementNativeChartField K p X (extChartAt (𝓡 3) p p))
  have hlast : complementChartNativeDerivative K A hA p
      (fun y => nativeAdjointConnection (𝓡 3) A hA σ ((extChartAt (𝓡 3) p).symm y)
        (Y ((extChartAt (𝓡 3) p).symm y))) (extChartAt (𝓡 3) p p)
        (complementNativeChartField K p X (extChartAt (𝓡 3) p p)) =
      nativeAdjointConnection (𝓡 3) A hA
        (fun q => nativeAdjointConnection (𝓡 3) A hA σ q (Y q)) p (X p) := by
    rw [complementNativeChartField_center]
    exact complementChartNativeDerivative_center K A hA
      (fun q => nativeAdjointConnection (𝓡 3) A hA σ q (Y q)) p (X p)
      (hYσ.mdifferentiable (by simp) p)
  exact hc.trans hlast

/-- The genuine native connection curvature formula for arbitrary actual
dependent smooth vector fields, including the actual manifold Lie bracket. -/
theorem nativeAdjointConnection_mlieBracket_curvature (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ q u, A q u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : Complement K → su2) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, su2) ∞ σ)
    (X Y : (q : Complement K) → TangentSpace (𝓡 3) q)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (X q : TangentBundle (𝓡 3) (Complement K))))
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (Y q : TangentBundle (𝓡 3) (Complement K)))) (p : Complement K) :
    (nativeAdjointConnection (𝓡 3) A hA
        (fun q => nativeAdjointConnection (𝓡 3) A hA σ q (Y q)) p (X p) : Matrix2) -
      (nativeAdjointConnection (𝓡 3) A hA
        (fun q => nativeAdjointConnection (𝓡 3) A hA σ q (X q)) p (Y p) : Matrix2) -
      (nativeAdjointConnection (𝓡 3) A hA σ p (VectorField.mlieBracket (𝓡 3) X Y p) : Matrix2) =
      complementCurvature K A p (X p) (Y p) * (σ p : Matrix2) -
        (σ p : Matrix2) * complementCurvature K A p (X p) (Y p) := by
  have hc := complementCurvature_native_chart_vectorFields K A hA hreg σ p (X p) (Y p)
    ((hσ p).of_le (by simp)) (complementNativeChartField K p X) (complementNativeChartField K p Y)
    ((complementNativeChartField_contDiffAt_one K p X hX).differentiableAt (by norm_num))
    ((complementNativeChartField_contDiffAt_one K p Y hY).differentiableAt (by norm_num))
    (complementNativeChartField_center K p X) (complementNativeChartField_center K p Y)
  change
    (complementChartNativeDerivative K A hA p
      (fun y => complementChartNativeDerivative K A hA p
        (fun z => σ ((extChartAt (𝓡 3) p).symm z)) y (complementNativeChartField K p Y y))
      (extChartAt (𝓡 3) p p) (complementNativeChartField K p X (extChartAt (𝓡 3) p p)) : Matrix2) -
    (complementChartNativeDerivative K A hA p
      (fun y => complementChartNativeDerivative K A hA p
        (fun z => σ ((extChartAt (𝓡 3) p).symm z)) y (complementNativeChartField K p X y))
      (extChartAt (𝓡 3) p p) (complementNativeChartField K p Y (extChartAt (𝓡 3) p p)) : Matrix2) -
    (complementChartNativeDerivative K A hA p (fun z => σ ((extChartAt (𝓡 3) p).symm z))
      (extChartAt (𝓡 3) p p) (VectorField.lieBracket ℝ
        (complementNativeChartField K p X) (complementNativeChartField K p Y) (extChartAt (𝓡 3) p p)) : Matrix2) =
      complementCurvature K A p (X p) (Y p) * (σ p : Matrix2) -
        (σ p : Matrix2) * complementCurvature K A p (X p) (Y p) at hc
  rw [complementChartNativeDerivative_iterated_along K A hA hreg σ hσ p X Y hY,
    complementChartNativeDerivative_iterated_along K A hA hreg σ hσ p Y X hX,
    complementNativeChartField_lieBracket_center,
    complementChartNativeDerivative_center K A hA σ p
      (VectorField.mlieBracket (𝓡 3) X Y p) (hσ.mdifferentiable (by simp) p)] at hc
  exact hc

/-- The same genuine curvature identity takes values in the unchanged actual
su2 Lie algebra, using the separately derived actual curvature-range proof. -/
theorem nativeAdjointConnection_mlieBracket_curvature_su2 (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ q u, A q u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : Complement K → su2) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, su2) ∞ σ)
    (X Y : (q : Complement K) → TangentSpace (𝓡 3) q)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (X q : TangentBundle (𝓡 3) (Complement K))))
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (Y q : TangentBundle (𝓡 3) (Complement K)))) (p : Complement K) :
    nativeAdjointConnection (𝓡 3) A hA (fun q => nativeAdjointConnection (𝓡 3) A hA σ q (Y q)) p (X p) -
      nativeAdjointConnection (𝓡 3) A hA (fun q => nativeAdjointConnection (𝓡 3) A hA σ q (X q)) p (Y p) -
      nativeAdjointConnection (𝓡 3) A hA σ p (VectorField.mlieBracket (𝓡 3) X Y p) =
      ⁅(⟨complementCurvature K A p (X p) (Y p), complementCurvature_mem_su2 K A hA hreg p (X p) (Y p)⟩ : su2), σ p⁆ := by
  apply Subtype.ext
  exact nativeAdjointConnection_mlieBracket_curvature K A hA hreg σ hσ X Y hX hY p

/-- At genuine zero curvature, the native derivatives satisfy the actual
manifold vector-field bracket identity, without a substituted formal bracket. -/
theorem nativeAdjointConnection_mlieBracket_of_flat (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ q u, A q u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : Complement K → su2) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, su2) ∞ σ)
    (X Y : (q : Complement K) → TangentSpace (𝓡 3) q)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (X q : TangentBundle (𝓡 3) (Complement K))))
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (Y q : TangentBundle (𝓡 3) (Complement K)))) (p : Complement K)
    (hflat : complementCurvature K A p (X p) (Y p) = 0) :
    nativeAdjointConnection (𝓡 3) A hA (fun q => nativeAdjointConnection (𝓡 3) A hA σ q (Y q)) p (X p) -
      nativeAdjointConnection (𝓡 3) A hA (fun q => nativeAdjointConnection (𝓡 3) A hA σ q (X q)) p (Y p) =
      nativeAdjointConnection (𝓡 3) A hA σ p (VectorField.mlieBracket (𝓡 3) X Y p) := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  have hc := nativeAdjointConnection_mlieBracket_curvature K A hA hreg σ hσ X Y hX hY p
  simp only [hflat, zero_mul, mul_zero, sub_self] at hc
  convert hc using 1

end KnotHolonomy.Dots.Development.GaugeGeometry
