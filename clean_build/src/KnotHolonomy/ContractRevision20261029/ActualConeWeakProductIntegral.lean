import KnotHolonomy.ContractRevision20261029.ActualParametricConeHessian
import KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2

/-! Actual product integrability and Fubini for the SAME original maximal
pair and literal compact test transpose. Every L1 premise used below is
proved from original L2 and the actual compact test, with no H1 admission. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Bundle Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace LinearPMap Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261029.ActualConeWeakProductIntegral
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261021.ActualConeProductCompactTests
open KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2
open ActualParametricConeHessian

/-- Original L2 fields give an actual absolutely integrable real pairing. -/
theorem actualMemLp_two_inner_integrable
    {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (mu : Measure X) {f g : X → V} (hf : MemLp f 2 mu) (hg : MemLp g 2 mu) :
    Integrable (fun x => inner ℝ (f x) (g x)) mu := by
  apply (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
  exact ae_of_all _ (fun x => norm_inner_le_norm _ _)

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ x v, A x v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (g : Complement K × ℝ → RealForm)
  (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,RealForm) ∞ g)
  (hc : HasCompactSupport g)

/-- The actual test transpose has the minus time sign and the SAME B. -/
def actualProductTestTranspose (c : ℝ) (p : Complement K × ℝ) : RealForm :=
  -actualProductTestTimeDerivative K g p +
    c • nativeCompactCoreHessianCoordinateMap K hnu z₀ A hA hreg
      (actualProductTestCore K hnu z₀ g hg hc p.2) p.1

include hnu hg hc in
theorem actualProductCompactTest_memLp :
    MemLp g 2 ((patchedConeMeasure K nu).prod (volume : Measure ℝ)) := by
  letI := patchedConeMeasure_isFinite K hnu
  exact hg.continuous.memLp_of_hasCompactSupport hc

include hnu hg hc in
theorem actualProductCompactTest_time_memLp :
    MemLp (actualProductTestTimeDerivative K g) 2
      ((patchedConeMeasure K nu).prod (volume : Measure ℝ)) := by
  letI := patchedConeMeasure_isFinite K hnu
  exact (actualProductTestTimeDerivative_contMDiff K g hg).continuous.memLp_of_hasCompactSupport
    (actualProductTestTimeDerivative_hasCompactSupport K g hc)

theorem actualProductTestTranspose_memLp (c : ℝ) :
    MemLp (actualProductTestTranspose K hnu z₀ A hA hreg g hg hc c) 2
      ((patchedConeMeasure K nu).prod (volume : Measure ℝ)) :=
  (actualProductCompactTest_time_memLp K hnu g hg hc).neg.add
    ((actualProductTestHessian_memLp K hnu z₀ A hA hreg g hg hc).const_smul c)

theorem actualMaximalProduct_test_pairing_integrable
    (u : H K nu) (chi : ℝ → ℝ) (hchi : Continuous chi) (hcchi : HasCompactSupport chi)
    (c : ℝ) :
    Integrable (fun p : Complement K × ℝ =>
      inner ℝ (actualConeProductField K u chi p)
        (actualProductTestTranspose K hnu z₀ A hA hreg g hg hc c p))
      ((patchedConeMeasure K nu).prod (volume : Measure ℝ)) :=
  actualMemLp_two_inner_integrable _
    (actualConeProductField_compact_memLp K hnu u chi hchi hcchi)
    (actualProductTestTranspose_memLp K hnu z₀ A hA hreg g hg hc c)

include hnu hg hc in
theorem actualMaximalProduct_source_pairing_integrable
    (u w : H K nu) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi) (c : ℝ) :
    Integrable (fun p : Complement K × ℝ =>
      inner ℝ (actualConeProductSource K u w chi chiTime c p) (g p))
      ((patchedConeMeasure K nu).prod (volume : Measure ℝ)) :=
  actualMemLp_two_inner_integrable _
    (actualConeProductSource_memLp K hnu u w chi chiTime hchi hchiTime hcchi c)
    (actualProductCompactTest_memLp K hnu g hg hc)

/-- The original iterated maximal equation is an actual product-measure
weak identity. Fubini is justified for BOTH full integrands beforehand. -/
theorem actualMaximalGraph_productIntegral
    (u w : H K nu)
    (huw : (u,w) ∈ (nativeClosedConeHessian K hnu z₀ A hA hreg)†.graph)
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi) (c : ℝ) :
    (∫ p : Complement K × ℝ,
      inner ℝ (actualConeProductField K u chi p)
        (actualProductTestTranspose K hnu z₀ A hA hreg g hg hc c p)
      ∂((patchedConeMeasure K nu).prod (volume : Measure ℝ))) =
    ∫ p : Complement K × ℝ,
      inner ℝ (actualConeProductSource K u w chi chiTime c p) (g p)
      ∂((patchedConeMeasure K nu).prod (volume : Measure ℝ)) := by
  letI := patchedConeMeasure_isFinite K hnu
  have hcont : Continuous chi := continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)
  have hleft := actualMaximalProduct_test_pairing_integrable K hnu z₀ A hA hreg g hg hc
    u chi hcont hcchi c
  have hright := actualMaximalProduct_source_pairing_integrable K hnu g hg hc
    u w chi chiTime hchi hchiTime hcchi c
  rw [integral_prod_symm _ hleft,integral_prod_symm _ hright]
  have h := actualMaximalGraph_compactProductTest K hnu z₀ A hA hreg u w huw g hg hc
    chi chiTime hchi hchiTime hcchi c
  have hgs (t : ℝ) : MemLp (fun x : Complement K => g (x,t)) 2 (patchedConeMeasure K nu) :=
    (actualProductTest_slice_contMDiff K g hg t).continuous.memLp_of_hasCompactSupport
      (actualProductTest_slice_hasCompactSupport K g hc t)
  have hds (t : ℝ) : MemLp (fun x : Complement K => actualProductTestTimeDerivative K g (x,t)) 2
      (patchedConeMeasure K nu) :=
    (actualProductTest_slice_contMDiff K (actualProductTestTimeDerivative K g)
      (actualProductTestTimeDerivative_contMDiff K g hg) t).continuous.memLp_of_hasCompactSupport
        (actualProductTest_slice_hasCompactSupport K (actualProductTestTimeDerivative K g)
          (actualProductTestTimeDerivative_hasCompactSupport K g hc) t)
  have hLS (t : ℝ) :
      (∫ x, inner ℝ (actualConeProductField K u chi (x,t))
        (actualProductTestTranspose K hnu z₀ A hA hreg g hg hc c (x,t)) ∂patchedConeMeasure K nu) =
      -(chi t * ∫ x, inner ℝ (u x) (actualProductTestTimeDerivative K g (x,t)) ∂patchedConeMeasure K nu) +
      (c * chi t) * ∫ x, inner ℝ (u x)
        (nativeCompactCoreHessianCoordinateMap K hnu z₀ A hA hreg
          (actualProductTestCore K hnu z₀ g hg hc t) x) ∂patchedConeMeasure K nu := by
    have hd := actualMemLp_two_inner_integrable (patchedConeMeasure K nu) (Lp.memLp u) (hds t)
    have hb := actualMemLp_two_inner_integrable (patchedConeMeasure K nu) (Lp.memLp u)
      (nativeCompactCoreHessianCoordinateMap_memLp K hnu z₀ A hA hreg
        (actualProductTestCore K hnu z₀ g hg hc t))
    calc
      _ = ∫ x, -(chi t * inner ℝ (u x) (actualProductTestTimeDerivative K g (x,t))) +
          (c * chi t) * inner ℝ (u x)
            (nativeCompactCoreHessianCoordinateMap K hnu z₀ A hA hreg
              (actualProductTestCore K hnu z₀ g hg hc t) x) ∂patchedConeMeasure K nu := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp only [actualConeProductField,actualProductTestTranspose,inner_add_right,
          inner_neg_right,real_inner_smul_left,real_inner_smul_right]
        ring
      _ = _ := by
        have he := integral_add (hd.const_mul (chi t)).neg (hb.const_mul (c * chi t))
        refine he.trans ?_
        simp only [Pi.neg_apply]
        rw [integral_neg,integral_const_mul,integral_const_mul]
  have hRS (t : ℝ) :
      (∫ x, inner ℝ (actualConeProductSource K u w chi chiTime c (x,t)) (g (x,t))
        ∂patchedConeMeasure K nu) =
      chiTime t * (∫ x, inner ℝ (u x) (g (x,t)) ∂patchedConeMeasure K nu) +
      (c * chi t) * (∫ x, inner ℝ (w x) (g (x,t)) ∂patchedConeMeasure K nu) := by
    have hu := actualMemLp_two_inner_integrable (patchedConeMeasure K nu) (Lp.memLp u) (hgs t)
    have hw := actualMemLp_two_inner_integrable (patchedConeMeasure K nu) (Lp.memLp w) (hgs t)
    calc
      _ = ∫ x, chiTime t * inner ℝ (u x) (g (x,t)) +
          (c * chi t) * inner ℝ (w x) (g (x,t)) ∂patchedConeMeasure K nu := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp only [actualConeProductSource,inner_add_left,real_inner_smul_left]
      _ = _ := by
        rw [integral_add (hu.const_mul (chiTime t)) (hw.const_mul (c * chi t)),
          integral_const_mul,integral_const_mul]
  simp_rw [hLS,hRS]
  exact h

#print axioms actualProductTestTranspose_memLp
#print axioms actualMaximalProduct_test_pairing_integrable
#print axioms actualMaximalProduct_source_pairing_integrable
#print axioms actualMaximalGraph_productIntegral
end KnotHolonomy.ContractRevision20261029.ActualConeWeakProductIntegral
end
