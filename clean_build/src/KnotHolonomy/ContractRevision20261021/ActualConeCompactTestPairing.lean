import KnotHolonomy.ContractRevision20261021.ActualConeProductWeakTests
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
SOURCE ONLY.  Time differentiation of a literal original compact-core
test is carried through the scalar pairing with the SAME arbitrary u in
the original fixed-cone H.  No derivative, H1 admission, or additional
regularity of u is assumed.

The derivative gTime belongs to the test: hDiff identifies it pointwise
with the time derivative of the SAME actual fixed-frame core coordinates.
Its joint continuity and compact support supply the dominating constant;
that constant is not an input to Raw or the public contract.  The retained
finite patched cone measure and the actual u : L2 supply integrability.

This avoids requiring an unproved Hilbert-valued derivative of the core
curve.  It does not claim that every physical four-dimensional compact
test has already been converted into such a curve.  Actual slice support,
J_sigma/Q_sigma, product-measure Fubini, and the full physical weak rows
remain separate suppliers.  All paired sources below remain the SAME w.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff InnerProductSpace LinearPMap ENNReal Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261021.ActualConeCompactTestPairing
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open ActualConeProductWeakTests

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)

theorem actualCore_value_ae (v : nativeCompactSmoothCore K nu z₀) :
    ((nativeCompactCoreValueMap K hnu z₀ v : H K nu) : Complement K → RealForm)
      =ᵐ[patchedConeMeasure K nu] nativeCompactCoreCoordinateMap K z₀ v := by
  exact (nativeCompactCoreCoordinateMap_memLp K hnu z₀ v).coeFn_toLp

theorem actualCore_inner_eq_integral (u : H K nu)
    (v : nativeCompactSmoothCore K nu z₀) :
    inner ℝ u (nativeCompactCoreValueMap K hnu z₀ v) =
      ∫ p, inner ℝ (u p) (nativeCompactCoreCoordinateMap K z₀ v p)
        ∂patchedConeMeasure K nu := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [actualCore_value_ae K hnu z₀ v] with p hp
  rw [hp]

private theorem compactTest_norm_bound
    (g : ℝ → Complement K → RealForm)
    (hg : Continuous (fun z : ℝ × Complement K => g z.1 z.2))
    (hc : HasCompactSupport (fun z : ℝ × Complement K => g z.1 z.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t p, ‖g t p‖ ≤ C := by
  obtain ⟨C,hC⟩ :=
    (show IsCompact (tsupport (fun z : ℝ × Complement K => g z.1 z.2)) from hc).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro t p
  by_cases hz : g t p = 0
  · simpa only [hz,norm_zero] using (le_max_right C 0)
  · exact (hC (t,p) (subset_tsupport _ hz)).trans (le_max_left _ _)

include hnu in
/-- A compact smooth-test coefficient family has continuous pairing
with every actual original L2 element; no continuity of that element is
assumed.  Both AE measurability factors are supplied independently. -/
theorem actualTest_compact_pairing_continuous
    (u : H K nu) (g : ℝ → Complement K → RealForm)
    (hg : Continuous (fun z : ℝ × Complement K => g z.1 z.2))
    (hc : HasCompactSupport (fun z : ℝ × Complement K => g z.1 z.2)) :
    Continuous (fun t => ∫ p, inner ℝ (u p) (g t p) ∂patchedConeMeasure K nu) := by
  letI := patchedConeMeasure_isFinite K hnu
  obtain ⟨C,hC,hbound⟩ := compactTest_norm_bound K g hg hc
  have hu : Integrable (fun p => ‖u p‖) (patchedConeMeasure K nu) :=
    (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.memLp u)).norm
  apply continuous_of_dominated (bound := fun p => ‖u p‖ * C)
  · intro t
    exact (Lp.aestronglyMeasurable u).inner
      ((hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · intro t
    exact ae_of_all _ (fun p => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hbound t p) (norm_nonneg _)))
  · exact hu.mul_const C
  · exact ae_of_all _ (fun p => continuous_const.inner
      (hg.comp (continuous_id.prodMk continuous_const)))

/-- The same literal time derivative of the actual core coordinates may
be moved through pairing with an arbitrary rough original L2 element.
The global derivative bound is derived from compact test support above. -/
theorem actualCore_time_pairing_hasDerivAt
    (u : H K nu) (v : ℝ → nativeCompactSmoothCore K nu z₀)
    (gTime : ℝ → Complement K → RealForm)
    (hgTime : Continuous (fun z : ℝ × Complement K => gTime z.1 z.2))
    (hcTime : HasCompactSupport (fun z : ℝ × Complement K => gTime z.1 z.2))
    (hDiff : ∀ t p, HasDerivAt
      (fun s => nativeCompactCoreCoordinateMap K z₀ (v s) p) (gTime t p) t)
    (t : ℝ) :
    HasDerivAt (fun s => inner ℝ u (nativeCompactCoreValueMap K hnu z₀ (v s)))
      (∫ p, inner ℝ (u p) (gTime t p) ∂patchedConeMeasure K nu) t := by
  letI := patchedConeMeasure_isFinite K hnu
  obtain ⟨C,hC,hbound⟩ := compactTest_norm_bound K gTime hgTime hcTime
  have hu : Integrable (fun p => ‖u p‖) (patchedConeMeasure K nu) :=
    (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.memLp u)).norm
  have hmeas (s : ℝ) : AEStronglyMeasurable
      (fun p => inner ℝ (u p) (nativeCompactCoreCoordinateMap K z₀ (v s) p))
      (patchedConeMeasure K nu) :=
    (Lp.aestronglyMeasurable u).inner
      (nativeCompactCoreCoordinateMap_memLp K hnu z₀ (v s)).aestronglyMeasurable
  have hint : Integrable
      (fun p => inner ℝ (u p) (nativeCompactCoreCoordinateMap K z₀ (v t) p))
      (patchedConeMeasure K nu) := by
    apply (L2.integrable_inner (𝕜 := ℝ) u
      (nativeCompactCoreValueMap K hnu z₀ (v t))).congr
    filter_upwards [actualCore_value_ae K hnu z₀ (v t)] with p hp
    rw [hp]
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := patchedConeMeasure K nu) (s := Set.univ)
    (F := fun s p => inner ℝ (u p) (nativeCompactCoreCoordinateMap K z₀ (v s) p))
    (F' := fun s p => inner ℝ (u p) (gTime s p))
    (bound := fun p => ‖u p‖ * C) (x₀ := t)
    (by simp) (Filter.Eventually.of_forall hmeas) hint
    ((Lp.aestronglyMeasurable u).inner
      ((hgTime.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
    (ae_of_all _ (fun p s _ => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hbound s p) (norm_nonneg _))))
    (hu.mul_const C)
    (ae_of_all _ (fun p s _ => by
      simpa only [inner_zero_left,add_zero] using
        (hasDerivAt_const s (u p)).inner ℝ (hDiff s p)))
  simpa only [← actualCore_inner_eq_integral K hnu z₀ u] using hderiv.2

theorem actualCore_time_pairing_continuous
    (u : H K nu) (v : ℝ → nativeCompactSmoothCore K nu z₀)
    (gTime : ℝ → Complement K → RealForm)
    (hgTime : Continuous (fun z : ℝ × Complement K => gTime z.1 z.2))
    (hcTime : HasCompactSupport (fun z : ℝ × Complement K => gTime z.1 z.2))
    (hDiff : ∀ t p, HasDerivAt
      (fun s => nativeCompactCoreCoordinateMap K z₀ (v s) p) (gTime t p) t) :
    Continuous (fun t => inner ℝ u (nativeCompactCoreValueMap K hnu z₀ (v t))) :=
  continuous_iff_continuousAt.mpr (fun t =>
    (actualCore_time_pairing_hasDerivAt K hnu z₀ u v gTime hgTime hcTime hDiff t).continuousAt)

variable (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- The SAME maximal pair satisfies the product time-test identity from
literal pointwise derivatives of the test coordinates.  In particular,
the hypothesis is not a Hilbert derivative or an H1 assumption on u. -/
theorem actualMaximalGraph_product_pairingTimeTest
    (u w : H K nu)
    (huw : (u,w) ∈ (nativeClosedConeHessian K hnu z₀ A hA hreg)†.graph)
    (v : ℝ → nativeCompactSmoothCore K nu z₀)
    (gTime : ℝ → Complement K → RealForm)
    (hgTime : Continuous (fun z : ℝ × Complement K => gTime z.1 z.2))
    (hcTime : HasCompactSupport (fun z : ℝ × Complement K => gTime z.1 z.2))
    (hDiff : ∀ t p, HasDerivAt
      (fun s => nativeCompactCoreCoordinateMap K z₀ (v s) p) (gTime t p) t)
    (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hchiCompact : HasCompactSupport chi)
    (sigma : ℝ) :
    (∫ t : ℝ,
      -(chi t * ∫ p, inner ℝ (u p) (gTime t p) ∂patchedConeMeasure K nu) +
      (sigma * chi t) * inner ℝ u
        (nativeCompactCoreHessianMap K hnu z₀ A hA hreg (v t))) =
      ∫ t : ℝ, inner ℝ (chiTime t • u + (sigma * chi t) • w)
        (nativeCompactCoreValueMap K hnu z₀ (v t)) := by
  let q := fun t => inner ℝ u (nativeCompactCoreValueMap K hnu z₀ (v t))
  let qTime := fun t => ∫ p, inner ℝ (u p) (gTime t p) ∂patchedConeMeasure K nu
  let r := fun t => inner ℝ w (nativeCompactCoreValueMap K hnu z₀ (v t))
  have hq : Continuous q :=
    actualCore_time_pairing_continuous K hnu z₀ u v gTime hgTime hcTime hDiff
  have hr : Continuous r :=
    actualCore_time_pairing_continuous K hnu z₀ w v gTime hgTime hcTime hDiff
  have hqt : Continuous qTime :=
    actualTest_compact_pairing_continuous K hnu u gTime hgTime hcTime
  have hqd (t : ℝ) : HasDerivAt q (qTime t) t :=
    actualCore_time_pairing_hasDerivAt K hnu z₀ u v gTime hgTime hcTime hDiff t
  have hc : Continuous chi := continuous_iff_continuousAt.mpr
    (fun t => (hchi t).continuousAt)
  have hct : HasCompactSupport chiTime := by
    have he : deriv chi = chiTime := funext (fun t => (hchi t).deriv)
    exact he ▸ hchiCompact.deriv
  have hiTime : Integrable (fun t => chi t * qTime t) :=
    (hc.mul hqt).integrable_of_hasCompactSupport hchiCompact.mul_right
  have hiDeriv : Integrable (fun t => chiTime t * q t) :=
    (hchiTime.mul hq).integrable_of_hasCompactSupport hct.mul_right
  have hiValue : Integrable (fun t => chi t * q t) :=
    (hc.mul hq).integrable_of_hasCompactSupport hchiCompact.mul_right
  have hiSource : Integrable (fun t => (sigma * chi t) * r t) :=
    ((continuous_const.mul hc).mul hr).integrable_of_hasCompactSupport
      hchiCompact.mul_left.mul_right
  have hparts : (∫ t : ℝ, chi t * qTime t) = -(∫ t : ℝ, chiTime t * q t) :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun t _ => hchi t) (fun t _ => hqd t) hiTime hiDeriv hiValue
  have hslice (t : ℝ) :
      inner ℝ u (nativeCompactCoreHessianMap K hnu z₀ A hA hreg (v t)) = r t :=
    actualMaximalGraph_timeTest_slice K hnu z₀ A hA hreg u w huw v t
  simp_rw [hslice]
  change (∫ t : ℝ, -(chi t * qTime t) + (sigma * chi t) * r t) = _
  calc
    _ = -(∫ t : ℝ, chi t * qTime t) + ∫ t : ℝ, (sigma * chi t) * r t :=
      (integral_add hiTime.neg hiSource).trans
        (congrArg (fun x : ℝ => x + ∫ t : ℝ, (sigma * chi t) * r t)
          (integral_neg (fun t : ℝ => chi t * qTime t)))
    _ = (∫ t : ℝ, chiTime t * q t) + ∫ t : ℝ, (sigma * chi t) * r t := by
      rw [hparts,neg_neg]
    _ = ∫ t : ℝ, chiTime t * q t + (sigma * chi t) * r t :=
      (integral_add hiDeriv hiSource).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with t
      simp only [inner_add_left,real_inner_smul_left,q,r]

#print axioms actualCore_value_ae
#print axioms actualCore_inner_eq_integral
#print axioms actualTest_compact_pairing_continuous
#print axioms actualCore_time_pairing_hasDerivAt
#print axioms actualCore_time_pairing_continuous
#print axioms actualMaximalGraph_product_pairingTimeTest
end KnotHolonomy.ContractRevision20261021.ActualConeCompactTestPairing
