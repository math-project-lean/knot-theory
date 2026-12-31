import Pro002V004.OriginalProductL2ProfileEquivalence
import KnotHolonomy.ProofExecution20261113.OriginalASDTwoEndsHaveTheSameHigherAdjointsAndLeftCutoffDefects

/- The actual product profile equivalence is imported without
duplicating its declaration. The following not-yet-validated units are
compiled together; their original namespace names are retained. -/

/- V004 draft unit: OriginalCylinderGraphGreenIdentity -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 400000

open private weakTime_inner_ibp l2_spatial_pairing from
  KnotHolonomy.ProofExecution20261113.OriginalASDTwoEndsHaveTheSameHigherAdjointsAndLeftCutoffDefects

namespace Pro002V004.OriginalCylinderGraphGreenIdentity

open KnotHolonomy.ProofExecution20261021
open Task0606TimeConvolution Task0606GenericRegularity

/-- The actual full-cylinder graph gives its Green identity against every
other member of that same graph. Both terms use the original weak-time and
original spatial operator graphs, including their complete kernel sectors. -/
theorem same_actual_first_cylinder_graph_has_its_signed_Green_identity
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →ₗ.[ℝ] E) (hT : T.adjoint = T) (σ shift : ℝ)
    (u du bu v dv bv : TimeL2 E)
    (hu : WeakTimeDerivative E u du) (hv : WeakTimeDerivative E v dv)
    (hbu : ∀ᵐ t : ℝ ∂volume, (u t,bu t) ∈ T.graph)
    (hbv : ∀ᵐ t : ℝ ∂volume, (v t,bv t) ∈ T.graph) :
    inner ℝ (σ • du + bu + shift • u) v =
      inner ℝ u ((-σ) • dv + bv + shift • v) := by
  have ht := weakTime_inner_ibp E u du v dv hu hv
  have hx := l2_spatial_pairing E T (LinearPMap.isSelfAdjoint_def.mpr hT)
    u bu v bv hbu hbv
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [ht,hx]
  ring

/-- A solution of the retained signed cylinder equation therefore satisfies
the actual weak adjoint equation against every admitted native core test
after its proven cylinder read. No additional weak-equation premise is added. -/
theorem same_cylinder_solution_supplies_its_actual_weak_test_pairing
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →ₗ.[ℝ] E) (hT : T.adjoint = T) (σ shift : ℝ)
    (u du bu f : TimeL2 E)
    (hu : WeakTimeDerivative E u du)
    (hbu : ∀ᵐ t : ℝ ∂volume, (u t,bu t) ∈ T.graph)
    (hEquation : σ • du + bu + shift • u = f)
    (v dv bv : TimeL2 E)
    (hv : WeakTimeDerivative E v dv)
    (hbv : ∀ᵐ t : ℝ ∂volume, (v t,bv t) ∈ T.graph) :
    inner ℝ f v = inner ℝ u ((-σ) • dv + bv + shift • v) := by
  rw [← hEquation]
  exact same_actual_first_cylinder_graph_has_its_signed_Green_identity
    E T hT σ shift u du bu v dv bv hu hv hbu hbv

end Pro002V004.OriginalCylinderGraphGreenIdentity

end -- noncomputable section for OriginalCylinderGraphGreenIdentity

/- V004 draft unit: OriginalCylinderProductWeakEquation -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 600000

namespace Pro002V004.OriginalCylinderProductWeakEquation

open KnotHolonomy.ProofExecution20261021
open Task0606TimeConvolution Task0606GenericRegularity
open Pro002V004.OriginalProductL2ProfileEquivalence
open Pro002V004.OriginalCylinderGraphGreenIdentity

/-- Every solution in the actual full cylinder supplies its literal product
weak row. The product representatives are obtained by the inverse of the
same retained profile isometry, and the tests use exactly its original time
and spatial graphs. No weak equation is added as a separate assumption. -/
theorem same_actual_cylinder_solution_has_its_literal_product_weak_equation
    {B E : Type} [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (μ : Measure B) [SFinite μ] [IsSeparable μ]
    (T : Lp E 2 μ →ₗ.[ℝ] Lp E 2 μ) (hT : T.adjoint = T)
    (σ shift : ℝ)
    (u du bu f : TimeL2 (Lp E 2 μ))
    (hu : WeakTimeDerivative (Lp E 2 μ) u du)
    (hbu : ∀ᵐ t : ℝ ∂volume, (u t,bu t) ∈ T.graph)
    (hEquation : σ • du + bu + shift • u = f) :
    let U : Lp E 2 (μ.prod volume) := profileEquivalence.symm u
    let F : Lp E 2 (μ.prod volume) := profileEquivalence.symm f
    (∀ᵐ t : ℝ ∂volume, ∀ᵐ b ∂μ, U (b,t) = u t b ∧ F (b,t) = f t b) ∧
    ∀ (v dv bv : Lp E 2 (μ.prod volume)),
      WeakTimeDerivative (Lp E 2 μ)
        (profileEquivalence v) (profileEquivalence dv) →
      (∀ᵐ t : ℝ ∂volume,
        (profileEquivalence v t,profileEquivalence bv t) ∈ T.graph) →
      (∫ p, inner ℝ (F p) (v p) ∂μ.prod volume) =
        ∫ p, inner ℝ (U p) ((-σ) • dv p + bv p + shift • v p) ∂μ.prod volume := by
  intro U F
  refine ⟨?_,?_⟩
  · filter_upwards [same_profile_inverse_has_its_literal_product_coefficients u,
      same_profile_inverse_has_its_literal_product_coefficients f] with t hut hft
    exact hut.and hft
  · intro v dv bv hv hbv
    let e : Lp E 2 (μ.prod volume) ≃ₗᵢ[ℝ] TimeL2 (Lp E 2 μ) := profileEquivalence
    let g : Lp E 2 (μ.prod volume) := (-σ) • dv + bv + shift • v
    have hGreen := same_cylinder_solution_supplies_its_actual_weak_test_pairing
      (Lp E 2 μ) T hT σ shift u du bu f hu hbu hEquation
        (e v) (e dv) (e bv) hv hbv
    have hG : e g = (-σ) • e dv + e bv + shift • e v := by
      simp only [g,map_add,map_smul]
    have hIntegral : (∫ p, inner ℝ (U p) (g p) ∂μ.prod volume) =
        ∫ p, inner ℝ (U p) ((-σ) • dv p + bv p + shift • v p) ∂μ.prod volume := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add ((-σ) • dv + bv) (shift • v),
        Lp.coeFn_add ((-σ) • dv) bv,Lp.coeFn_smul (-σ) dv,Lp.coeFn_smul shift v]
        with p hp hq hd hv
      change inner ℝ (U p) (((-σ) • dv + bv + shift • v) p) = _
      rw [hp]
      change inner ℝ (U p)
        ((((-σ) • dv + bv) p) + (shift • v) p) = _
      rw [hq]
      change inner ℝ (U p)
        (((-σ) • dv) p + bv p + (shift • v) p) = _
      rw [hd,hv]
      rfl
    calc
      (∫ p, inner ℝ (F p) (v p) ∂μ.prod volume) = inner ℝ F v := (L2.inner_def F v).symm
      _ = inner ℝ (e F) (e v) := (e.inner_map_map F v).symm
      _ = inner ℝ f (e v) := by rw [e.apply_symm_apply]
      _ = inner ℝ u ((-σ) • e dv + e bv + shift • e v) := hGreen
      _ = inner ℝ u (e g) := by rw [hG]
      _ = inner ℝ (e U) (e g) := by rw [e.apply_symm_apply]
      _ = inner ℝ U g := e.inner_map_map U g
      _ = ∫ p, inner ℝ (U p) (g p) ∂μ.prod volume := L2.inner_def U g
      _ = ∫ p, inner ℝ (U p) ((-σ) • dv p + bv p + shift • v p) ∂μ.prod volume := hIntegral

end Pro002V004.OriginalCylinderProductWeakEquation

end -- noncomputable section for OriginalCylinderProductWeakEquation
