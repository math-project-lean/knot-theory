import KnotHolonomy.Dots.Development.GaugeGeometry.NativeManifoldCurvature

/-!
# Point-local native manifold curvature

The actual dependent vector fields only need C1 at the chosen point. This permits
native local extensions of arbitrary tangent values in the tensor identity. The
connection evaluation and section remain genuinely smooth as explicitly supplied.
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

/-- C1 chart regularity uses only C1 regularity of the actual field at the center. -/
theorem complementNativeChartField_contDiffAt_one_of_at (K : Representative) (p : Complement K)
    (X : (q : Complement K) → TangentSpace (𝓡 3) q)
    (hX : ContMDiffAt (𝓡 3) (𝓡 3).tangent 1
      (fun q => (X q : TangentBundle (𝓡 3) (Complement K))) p) :
    ContDiffAt ℝ 1 (complementNativeChartField K p X) (extChartAt (𝓡 3) p p) := by
  have h := VectorField.contMDiffWithinAt_mpullbackWithin_extChartAt_symm
    (I := 𝓡 3) (n := ∞) (s := (univ : Set (Complement K)))
    hX.contMDiffWithinAt
    (uniqueMDiffOn_univ (I := 𝓡 3)) (mem_univ p) (by simp)
  simp only [preimage_univ, inter_univ] at h
  have ht := h.contMDiffAt ((isOpen_extChartAt_target (I := 𝓡 3) p).mem_nhds (mem_extChartAt_target p))
  have hc := (contMDiffAt_vectorSpace_iff_contDiffAt).mp ht
  exact hc


/-- Actual iterated native chart differentiation needs only point-local field regularity. -/
theorem complementChartNativeDerivative_iterated_along_of_at (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ q u, A q u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : Complement K → su2) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, su2) ∞ σ)
    (p : Complement K) (X Y : (q : Complement K) → TangentSpace (𝓡 3) q)
    (hY : ContMDiffAt (𝓡 3) (𝓡 3).tangent 1
      (fun q => (Y q : TangentBundle (𝓡 3) (Complement K))) p) :
    let x := extChartAt (𝓡 3) p p
    let Φ := fun y => σ ((extChartAt (𝓡 3) p).symm y)
    complementChartNativeDerivative K A hA p
      (fun y => complementChartNativeDerivative K A hA p Φ y (complementNativeChartField K p Y y))
      x (complementNativeChartField K p X x) =
      nativeAdjointConnection (𝓡 3) A hA
        (fun q => nativeAdjointConnection (𝓡 3) A hA σ q (Y q)) p (X p) := by
  have hYσ : ContMDiffAt (𝓡 3) 𝓘(ℝ, su2) 1
      (fun q => nativeAdjointConnection (𝓡 3) A hA σ q (Y q)) p := by
    have he := ((nativeAdjointConnection_evaluation_contMDiff (𝓡 3) A hA hreg σ hσ)
      (Y p : TangentBundle (𝓡 3) (Complement K))).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
    exact he.comp p hY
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
      (hYσ.mdifferentiableAt (by norm_num))
  exact hc.trans hlast


/-- The true manifold commutator formula for fields that are C1 at the point. -/
theorem nativeAdjointConnection_mlieBracket_curvature_of_at (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ q u, A q u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : Complement K → su2) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, su2) ∞ σ)
    (p : Complement K) (X Y : (q : Complement K) → TangentSpace (𝓡 3) q)
    (hX : ContMDiffAt (𝓡 3) (𝓡 3).tangent 1
      (fun q => (X q : TangentBundle (𝓡 3) (Complement K))) p)
    (hY : ContMDiffAt (𝓡 3) (𝓡 3).tangent 1
      (fun q => (Y q : TangentBundle (𝓡 3) (Complement K))) p) :
    (nativeAdjointConnection (𝓡 3) A hA
        (fun q => nativeAdjointConnection (𝓡 3) A hA σ q (Y q)) p (X p) : Matrix2) -
      (nativeAdjointConnection (𝓡 3) A hA
        (fun q => nativeAdjointConnection (𝓡 3) A hA σ q (X q)) p (Y p) : Matrix2) -
      (nativeAdjointConnection (𝓡 3) A hA σ p (VectorField.mlieBracket (𝓡 3) X Y p) : Matrix2) =
      complementCurvature K A p (X p) (Y p) * (σ p : Matrix2) -
        (σ p : Matrix2) * complementCurvature K A p (X p) (Y p) := by
  have hc := complementCurvature_native_chart_vectorFields K A hA hreg σ p (X p) (Y p)
    ((hσ p).of_le (by simp)) (complementNativeChartField K p X) (complementNativeChartField K p Y)
    ((complementNativeChartField_contDiffAt_one_of_at K p X hX).differentiableAt (by norm_num))
    ((complementNativeChartField_contDiffAt_one_of_at K p Y hY).differentiableAt (by norm_num))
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
  rw [complementChartNativeDerivative_iterated_along_of_at K A hA hreg σ hσ p X Y hY,
    complementChartNativeDerivative_iterated_along_of_at K A hA hreg σ hσ p Y X hX,
    complementNativeChartField_lieBracket_center,
    complementChartNativeDerivative_center K A hA σ p
      (VectorField.mlieBracket (𝓡 3) X Y p) (hσ.mdifferentiable (by simp) p)] at hc
  exact hc


end KnotHolonomy.Dots.Development.GaugeGeometry
