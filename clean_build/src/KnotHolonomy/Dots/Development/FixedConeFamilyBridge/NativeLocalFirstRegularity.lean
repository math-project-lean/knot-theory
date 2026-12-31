import KnotHolonomy.Dots.Development.FixedConeBridge.NativeGraphDomain
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeArclengthRegularity
import KnotHolonomy.Dots.Development.FixedConeBridge.ArclengthGraphTransport

/-!
# A bounded local H¹ realization of the actual native graph

The input is the unchanged native minimal graph on a compatible rational cone,
an actual smooth collar, and a genuine compactly supported chart cutoff.  The
existing native weak equation and Fourier energy theorem supply H¹ membership;
no regularity or compactness hypothesis is accepted.  Injectivity of the actual
Bessel value map makes the local regularity witness linear, and its proved
energy estimate makes this lift bounded in the original maximum graph norm.

This is the spatial first-regularity step toward R1.3.  It does not assert the
Rellich compactness of the H¹ value map or global native compact inclusion.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise SchwartzMap LineDeriv

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development
open SingularAnalysis SingularAnalysis.FixedCone EuclideanDirac FixedConeBridge
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections
open SU2HilbertTrace SU2OneForm SpatialHessian
open KnotHolonomy.Analysis.SU2AngularConnection

attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

variable (K : Representative) {n : ℕ} (hn : n ≠ 0)
  (ell : ℕ) (z₀ : Circle) (b : Complement K) (c : Circle) {R S : ℝ}
  (hR0 : 0 < R) (hR : R ≤ innerRadius K) (hRS : R ≤ S)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p w, A p w ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (q : ℚ) (hcompat : (n : ℝ) * (q : ℝ) = (ell : ℝ))
  (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
  (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
    (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
  (hcollar : NativeCollarNormalForm K A (q : ℝ) beta S)
  (chi : 𝓢(Spatial, ℝ)) (hc : HasCompactSupport (chi : Spatial → ℝ))
  (hs : tsupport chi ⊆ tubeArclengthSpatialRegion K c R)

local notation "hnpos" => (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn) : 0 < (n : ℝ))
local notation "D" => NativeGraphDomain K hnpos z₀ A hA hreg

/-- Actual native L² value pulled through the fixed compatible cover, actual
arclength chart, and literal physical complexification. -/
def nativeLocalGraphL2 : D →L[ℝ] SpatialL2 :=
  complexifyRealL2.comp ((regularArclengthPullbackCLM K c R).comp
    ((wholeRegularCoverL2Map K hn ell z₀ b hR).comp
      (nativeGraphValue K hnpos z₀ A hA hreg)))

/-- The actual principal output in the same chart, with the genuine regular
longitude coefficient removed by its proved bounded physical multiplier. -/
def nativeLocalGraphPrincipalL2 : D →L[ℝ] SpatialL2 :=
  complexifyRealL2.comp ((regularArclengthPullbackCLM K c R).comp
    ((wholeRegularCoverL2Map K hn ell z₀ b hR).comp
        (nativeGraphOutput K hnpos z₀ A hA hreg) -
      (regularLongitudeMultiplier K R beta hbeta
        (nativeLongitudeBound K beta hbeta)
        (nativeLongitudeBound_spec K beta hbeta)).comp
        ((wholeRegularCoverL2Map K hn ell z₀ b hR).comp
          (nativeGraphValue K hnpos z₀ A hA hreg))))

/-- The literal chart cutoff applied to the actual native L² value. -/
def nativeLocalGraphCutoffValue : D →L[ℝ] SpatialL2 :=
  ((schwartzL2Product (realSchwartz chi)).restrictScalars ℝ).comp
    (nativeLocalGraphL2 K hn ell z₀ b c hR A hA hreg)

/-- The actual cutoff principal output including its Clifford commutator. -/
def nativeLocalGraphCutoffOutput : D →L[ℝ] SpatialL2 :=
  ((schwartzL2Product (realSchwartz chi)).restrictScalars ℝ).comp
      (nativeLocalGraphPrincipalL2 K hn ell z₀ b c hR A hA hreg beta hbeta) +
    ((spatialCutoffCommutatorCLM (realSchwartz chi)).restrictScalars ℝ).comp
      (nativeLocalGraphL2 K hn ell z₀ b c hR A hA hreg)

@[simp] theorem nativeLocalGraphL2_apply (u : D) :
    nativeLocalGraphL2 K hn ell z₀ b c hR A hA hreg u =
      complexifyRealL2 (regularArclengthL2 K c R
        (wholeRegularCoverL2Map K hn ell z₀ b hR
          (nativeGraphValue K hnpos z₀ A hA hreg u))) := rfl

@[simp] theorem nativeLocalGraphCutoffValue_apply (u : D) :
    nativeLocalGraphCutoffValue K hn ell z₀ b c hR A hA hreg chi u =
      schwartzL2Product (realSchwartz chi)
        (nativeLocalGraphL2 K hn ell z₀ b c hR A hA hreg u) := rfl

@[simp] theorem nativeLocalGraphCutoffOutput_apply (u : D) :
    nativeLocalGraphCutoffOutput K hn ell z₀ b c hR A hA hreg beta hbeta chi u =
      schwartzL2Product (realSchwartz chi)
        (nativeLocalGraphPrincipalL2 K hn ell z₀ b c hR A hA hreg beta hbeta u) +
      cutoffCommutator (realSchwartz chi)
        (nativeLocalGraphL2 K hn ell z₀ b c hR A hA hreg u) := by
  simp only [nativeLocalGraphCutoffOutput, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    spatialCutoffCommutatorCLM_apply]

include hR0 hRS hcompat hcollar hc hs in
/-- First regularity follows from the original native minimal graph itself;
minimal ≤ maximal supplies exactly the existing weak-equation hypothesis. -/
theorem nativeLocalGraph_exists_H1 (u : D) :
    ∃ v : SpatialH1,
      EuclideanDerivatives.value v =
        nativeLocalGraphCutoffValue K hn ell z₀ b c hR A hA hreg chi u ∧
      spatialH1Operator v =
        nativeLocalGraphCutoffOutput K hn ell z₀ b c hR A hA hreg beta hbeta chi u ∧
      ‖v‖ ≤ ‖nativeLocalGraphCutoffValue K hn ell z₀ b c hR A hA hreg chi u‖ +
        (2 * Real.pi)⁻¹ *
          ‖nativeLocalGraphCutoffOutput K hn ell z₀ b c hR A hA hreg beta hbeta chi u‖ := by
  have hw : (nativeGraphValue K hnpos z₀ A hA hreg u,
      nativeGraphOutput K hnpos z₀ A hA hreg u) ∈
      (maximalHessian K hnpos z₀ A hA hreg).graph :=
    LinearPMap.le_graph_of_le (minimalHessian_le_maximal K hnpos z₀ A hA hreg) u.property
  simpa only [nativeLocalGraphCutoffValue_apply, nativeLocalGraphCutoffOutput_apply,
    nativeLocalGraphL2_apply, nativeLocalGraphPrincipalL2,
    ContinuousLinearMap.comp_apply, sub_apply,
    regularArclengthPullbackCLM_apply] using
    native_maximal_arclength_local_H1 K hn ell z₀ b c hR0 hR hRS A hA hreg
      q hcompat beta hbeta hcollar
      (nativeGraphValue K hnpos z₀ A hA hreg u)
      (nativeGraphOutput K hnpos z₀ A hA hreg u) hw chi hc hs

/-- The unique genuine Bessel H¹ representative of the localized native
graph value.  Its existence is proved by the actual native weak equation. -/
def nativeLocalGraphH1 (u : D) : SpatialH1 :=
  (nativeLocalGraph_exists_H1 K hn ell z₀ b c hR0 hR hRS A hA hreg q hcompat
    beta hbeta hcollar chi hc hs u).choose

@[simp] theorem nativeLocalGraphH1_value (u : D) :
    EuclideanDerivatives.value
      (nativeLocalGraphH1 K hn ell z₀ b c hR0 hR hRS A hA hreg q hcompat
        beta hbeta hcollar chi hc hs u) =
      nativeLocalGraphCutoffValue K hn ell z₀ b c hR A hA hreg chi u :=
  (nativeLocalGraph_exists_H1 K hn ell z₀ b c hR0 hR hRS A hA hreg q hcompat
    beta hbeta hcollar chi hc hs u).choose_spec.1

theorem nativeLocalGraphH1_output (u : D) :
    spatialH1Operator
      (nativeLocalGraphH1 K hn ell z₀ b c hR0 hR hRS A hA hreg q hcompat
        beta hbeta hcollar chi hc hs u) =
      nativeLocalGraphCutoffOutput K hn ell z₀ b c hR A hA hreg beta hbeta chi u :=
  (nativeLocalGraph_exists_H1 K hn ell z₀ b c hR0 hR hRS A hA hreg q hcompat
    beta hbeta hcollar chi hc hs u).choose_spec.2.1

theorem nativeLocalGraphH1_energy_bound (u : D) :
    ‖nativeLocalGraphH1 K hn ell z₀ b c hR0 hR hRS A hA hreg q hcompat
      beta hbeta hcollar chi hc hs u‖ ≤
      ‖nativeLocalGraphCutoffValue K hn ell z₀ b c hR A hA hreg chi u‖ +
        (2 * Real.pi)⁻¹ *
          ‖nativeLocalGraphCutoffOutput K hn ell z₀ b c hR A hA hreg beta hbeta chi u‖ :=
  (nativeLocalGraph_exists_H1 K hn ell z₀ b c hR0 hR hRS A hA hreg q hcompat
    beta hbeta hcollar chi hc hs u).choose_spec.2.2

/-- A definite finite constant formed from the actual localized operators.
Every operator in this formula was constructed from native coordinates and
the given physical coefficient/cutoff; none is a regularity certificate. -/
def nativeLocalFirstRegularityConstant : ℝ :=
  ‖nativeLocalGraphCutoffValue K hn ell z₀ b c hR A hA hreg chi‖ +
    (2 * Real.pi)⁻¹ *
      ‖nativeLocalGraphCutoffOutput K hn ell z₀ b c hR A hA hreg beta hbeta chi‖

theorem nativeLocalFirstRegularityConstant_nonneg :
    0 ≤ nativeLocalFirstRegularityConstant K hn ell z₀ b c hR A hA hreg beta hbeta chi := by
  unfold nativeLocalFirstRegularityConstant
  positivity

theorem nativeLocalGraphH1_norm_le (u : D) :
    ‖nativeLocalGraphH1 K hn ell z₀ b c hR0 hR hRS A hA hreg q hcompat
      beta hbeta hcollar chi hc hs u‖ ≤
      nativeLocalFirstRegularityConstant K hn ell z₀ b c hR A hA hreg beta hbeta chi * ‖u‖ := by
  calc
    _ ≤ ‖nativeLocalGraphCutoffValue K hn ell z₀ b c hR A hA hreg chi u‖ +
        (2 * Real.pi)⁻¹ *
          ‖nativeLocalGraphCutoffOutput K hn ell z₀ b c hR A hA hreg beta hbeta chi u‖ :=
      nativeLocalGraphH1_energy_bound K hn ell z₀ b c hR0 hR hRS A hA hreg
        q hcompat beta hbeta hcollar chi hc hs u
    _ ≤ ‖nativeLocalGraphCutoffValue K hn ell z₀ b c hR A hA hreg chi‖ * ‖u‖ +
        (2 * Real.pi)⁻¹ *
          (‖nativeLocalGraphCutoffOutput K hn ell z₀ b c hR A hA hreg beta hbeta chi‖ * ‖u‖) := by
      gcongr
      · exact ContinuousLinearMap.le_opNorm _ u
      · exact ContinuousLinearMap.le_opNorm _ u
    _ = _ := by unfold nativeLocalFirstRegularityConstant; ring

/-- Linearity is forced by the injective actual H¹ value map, not chosen as
additional structure on the native input. -/
def nativeLocalGraphH1Linear : D →ₗ[ℝ] SpatialH1 where
  toFun := nativeLocalGraphH1 K hn ell z₀ b c hR0 hR hRS A hA hreg
    q hcompat beta hbeta hcollar chi hc hs
  map_add' u v := by
    apply EuclideanDerivatives.value_injective
    simp only [map_add, nativeLocalGraphH1_value]
  map_smul' t u := by
    apply EuclideanDerivatives.value_injective
    change EuclideanDerivatives.value
        (nativeLocalGraphH1 K hn ell z₀ b c hR0 hR hRS A hA hreg q hcompat
          beta hbeta hcollar chi hc hs (t • u)) =
      (EuclideanDerivatives.value (E := Spatial) (F := ComplexForm)).restrictScalars ℝ
        (t • nativeLocalGraphH1 K hn ell z₀ b c hR0 hR hRS A hA hreg q hcompat
          beta hbeta hcollar chi hc hs u)
    rw [nativeLocalGraphH1_value, map_smul]
    rw [map_smul]
    change _ = t • EuclideanDerivatives.value (E := Spatial) (F := ComplexForm) _
    rw [nativeLocalGraphH1_value]

/-- The actual native graph-to-local-Bessel map is bounded in the original
max graph norm. This is one proved input to the future spatial Rellich step. -/
def nativeLocalGraphH1CLM : D →L[ℝ] SpatialH1 :=
  (nativeLocalGraphH1Linear K hn ell z₀ b c hR0 hR hRS A hA hreg
    q hcompat beta hbeta hcollar chi hc hs).mkContinuous
      (nativeLocalFirstRegularityConstant K hn ell z₀ b c hR A hA hreg beta hbeta chi)
      (nativeLocalGraphH1_norm_le K hn ell z₀ b c hR0 hR hRS A hA hreg
        q hcompat beta hbeta hcollar chi hc hs)

@[simp] theorem nativeLocalGraphH1CLM_apply (u : D) :
    nativeLocalGraphH1CLM K hn ell z₀ b c hR0 hR hRS A hA hreg
      q hcompat beta hbeta hcollar chi hc hs u =
    nativeLocalGraphH1 K hn ell z₀ b c hR0 hR hRS A hA hreg
      q hcompat beta hbeta hcollar chi hc hs u := rfl

theorem nativeLocalGraphH1CLM_norm_le :
    ‖nativeLocalGraphH1CLM K hn ell z₀ b c hR0 hR hRS A hA hreg
      q hcompat beta hbeta hcollar chi hc hs‖ ≤
    nativeLocalFirstRegularityConstant K hn ell z₀ b c hR A hA hreg beta hbeta chi := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (nativeLocalFirstRegularityConstant_nonneg K hn ell z₀ b c hR A hA hreg beta hbeta chi)
  exact nativeLocalGraphH1_norm_le K hn ell z₀ b c hR0 hR hRS A hA hreg
    q hcompat beta hbeta hcollar chi hc hs

/-- Exact factorization of the original localized native L² map through its
proved Bessel H¹ realization.  Compactness of this factor is not assumed. -/
theorem nativeLocalGraphH1CLM_value :
    ((EuclideanDerivatives.value (E := Spatial) (F := ComplexForm)).restrictScalars ℝ).comp
      (nativeLocalGraphH1CLM K hn ell z₀ b c hR0 hR hRS A hA hreg
        q hcompat beta hbeta hcollar chi hc hs) =
      nativeLocalGraphCutoffValue K hn ell z₀ b c hR A hA hreg chi := by
  ext u : 1
  exact nativeLocalGraphH1_value K hn ell z₀ b c hR0 hR hRS A hA hreg
    q hcompat beta hbeta hcollar chi hc hs u

/-- The local H¹ value vanishes outside the single supplied compact cutoff
support.  This support is independent of the native graph vector. -/
theorem nativeLocalGraphH1CLM_value_support (u : D) :
    ∀ᵐ x : Spatial ∂volume, x ∉ tsupport chi →
      (EuclideanDerivatives.value
        (nativeLocalGraphH1CLM K hn ell z₀ b c hR0 hR hRS A hA hreg
          q hcompat beta hbeta hcollar chi hc hs u)) x = 0 := by
  rw [nativeLocalGraphH1CLM_apply, nativeLocalGraphH1_value,
    nativeLocalGraphCutoffValue_apply]
  filter_upwards [schwartzL2Product_ae (realSchwartz chi)
    (nativeLocalGraphL2 K hn ell z₀ b c hR A hA hreg u)] with x hx hxs
  rw [hx, realSchwartz_apply, image_eq_zero_of_notMem_tsupport hxs,
    Complex.ofReal_zero, zero_smul]

/-- A bounded native graph set has a uniformly bounded H¹ image with the
same fixed spatial support.  Rellich compactness remains a separate theorem. -/
theorem nativeLocalGraphH1CLM_unit_bound (u : D) (hu : ‖u‖ ≤ 1) :
    ‖nativeLocalGraphH1CLM K hn ell z₀ b c hR0 hR hRS A hA hreg
      q hcompat beta hbeta hcollar chi hc hs u‖ ≤
    nativeLocalFirstRegularityConstant K hn ell z₀ b c hR A hA hreg beta hbeta chi := by
  calc
    _ ≤ nativeLocalFirstRegularityConstant K hn ell z₀ b c hR A hA hreg beta hbeta chi * ‖u‖ :=
      nativeLocalGraphH1_norm_le K hn ell z₀ b c hR0 hR hRS A hA hreg
        q hcompat beta hbeta hcollar chi hc hs u
    _ ≤ _ := mul_le_of_le_one_right
      (nativeLocalFirstRegularityConstant_nonneg K hn ell z₀ b c hR A hA hreg beta hbeta chi) hu

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
