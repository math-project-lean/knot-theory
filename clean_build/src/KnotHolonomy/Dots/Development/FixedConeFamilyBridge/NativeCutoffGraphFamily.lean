import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeDifferenceMultiplier
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeBoundedRealization
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Actual cutoff Hessians on a fixed native graph domain

The bounded formula below is identified on every point of the original
minimal graph and on the genuine compact core.  Thus its time regularity is
regularity of the actual native Hessian.  The source graph may be the birth
reference graph; its inclusion in the current reference domain is provided
by CP021 in the parameter consumer.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open FixedConeBridge
open KnotHolonomy.Analysis.SU2AngularConnection

private theorem affineTime_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L V : E) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) :
    ContDiff ℝ 1 (fun t => L + (1 - χ t) • V) :=
  contDiff_const.add ((contDiff_const.sub hχ).smul contDiff_const)

private theorem affineTime_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L V : E) (χ : ℝ → ℝ) (t χ' : ℝ) (hχ : HasDerivAt χ χ' t) :
    HasDerivAt (fun s => L + (1 - χ s) • V) ((-χ') • V) t := by
  simpa only [zero_add, Pi.add_def] using
    (hasDerivAt_const t L).add ((hχ.const_sub 1).smul_const V)

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (G : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hG : ∀ p v, G p v ∈ su2)
  (hregG : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => G z.proj z.2))
  (A₀ A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA₀ : ∀ p v, A₀ p v ∈ su2) (hA : ∀ p v, A p v ∈ su2)
  (hreg₀ : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A₀ z.proj z.2))
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hd : (minimalHessian K hnu z₀ G hG hregG).domain ≤
    (minimalHessian K hnu z₀ A₀ hA₀ hreg₀).domain)
  (C : ℝ)
  (hb : ∀ᵐ p ∂patchedConeMeasure K nu,
    ‖nativeDifferenceCoefficient K A₀ A hA₀ hA hreg₀ hreg nu z₀ p‖ ≤ C)

/-- The actual spatial remainder acting from the fixed native graph. -/
def nativeGraphRemainder : NativeGraphDomain K hnu z₀ G hG hregG →L[ℝ] H K nu :=
  (nativeDifferenceMultiplier K hnu z₀ A₀ A hA₀ hA hreg₀ hreg C hb).comp
    (nativeGraphValue K hnu z₀ G hG hregG)

/-- The exact affine Hessian formula on the fixed actual graph carrier. -/
def nativeAffineGraphOutput (c : ℝ) :
    NativeGraphDomain K hnu z₀ G hG hregG →L[ℝ] H K nu :=
  nativeGraphHessian K hnu z₀ G hG hregG A₀ hA₀ hreg₀ hd +
    c • nativeGraphRemainder K hnu z₀ G hG hregG A₀ A hA₀ hA hreg₀ hreg C hb

include hd C hb in
/-- Membership in the original interpolated domain is proved from the
actual coefficient bound and actual graph closure transfer. -/
theorem nativeAffineGraphOutput_mem_domain (c : ℝ)
    (u : NativeGraphDomain K hnu z₀ G hG hregG) :
    nativeGraphValue K hnu z₀ G hG hregG u ∈
      (minimalHessian K hnu z₀ (nativeAffineConnection K A₀ A c)
        (nativeAffineConnection_mem_su2 K A₀ A hA₀ hA c)
        (nativeAffineConnection_contMDiff K A₀ A hreg₀ hreg c)).domain := by
  rw [nativeDifferenceMultiplier_domain_eq K hnu z₀ A₀
    (nativeAffineConnection K A₀ A c) hA₀
    (nativeAffineConnection_mem_su2 K A₀ A hA₀ hA c) hreg₀
    (nativeAffineConnection_contMDiff K A₀ A hreg₀ hreg c) (|c| * C)
    (nativeDifferenceCoefficient_affine_bound K A₀ A hA₀ hA hreg₀ hreg nu z₀ C hb c)]
  exact hd (nativeGraphValue_mem_domain K hnu z₀ G hG hregG u)

/-- The bounded formula is the original minimal Hessian on every element
of the complete fixed native graph domain. -/
theorem nativeAffineGraphOutput_apply (c : ℝ)
    (u : NativeGraphDomain K hnu z₀ G hG hregG) :
    nativeAffineGraphOutput K hnu z₀ G hG hregG A₀ A hA₀ hA hreg₀ hreg hd C hb c u =
      minimalHessian K hnu z₀ (nativeAffineConnection K A₀ A c)
        (nativeAffineConnection_mem_su2 K A₀ A hA₀ hA c)
        (nativeAffineConnection_contMDiff K A₀ A hreg₀ hreg c)
        ⟨nativeGraphValue K hnu z₀ G hG hregG u,
          nativeAffineGraphOutput_mem_domain K hnu z₀ G hG hregG A₀ A hA₀ hA
            hreg₀ hreg hd C hb c u⟩ := by
  have hv := nativeDifferenceMultiplier_minimal K hnu z₀ A₀
    (nativeAffineConnection K A₀ A c) hA₀
    (nativeAffineConnection_mem_su2 K A₀ A hA₀ hA c) hreg₀
    (nativeAffineConnection_contMDiff K A₀ A hreg₀ hreg c) (|c| * C)
    (nativeDifferenceCoefficient_affine_bound K A₀ A hA₀ hA hreg₀ hreg nu z₀ C hb c)
    (nativeGraphValue K hnu z₀ G hG hregG u)
    (hd (nativeGraphValue_mem_domain K hnu z₀ G hG hregG u))
    (nativeAffineGraphOutput_mem_domain K hnu z₀ G hG hregG A₀ A hA₀ hA hreg₀ hreg hd C hb c u)
  rw [nativeDifferenceMultiplier_affine K hnu z₀ A₀ A hA₀ hA hreg₀ hreg C hb c] at hv
  simpa only [nativeAffineGraphOutput, nativeGraphRemainder,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, nativeGraphHessian_apply] using hv.symm

/-- On the genuine compact core, the fixed-domain formula is the original
compact Hessian of the actual interpolated native connection. -/
theorem nativeAffineGraphOutput_core (c : ℝ) (u : compactSmoothCore K nu z₀) :
    nativeAffineGraphOutput K hnu z₀ G hG hregG A₀ A hA₀ hA hreg₀ hreg hd C hb c
      (nativeCompactCoreToGraph K hnu z₀ G hG hregG u) =
    compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu
      (nativeAffineConnection K A₀ A c)
      (nativeAffineConnection_mem_su2 K A₀ A hA₀ hA c)
      (nativeAffineConnection_contMDiff K A₀ A hreg₀ hreg c) u) := by
  have hv := nativeDifferenceMultiplier_core K hnu z₀ A₀
    (nativeAffineConnection K A₀ A c) hA₀
    (nativeAffineConnection_mem_su2 K A₀ A hA₀ hA c) hreg₀
    (nativeAffineConnection_contMDiff K A₀ A hreg₀ hreg c) (|c| * C)
    (nativeDifferenceCoefficient_affine_bound K A₀ A hA₀ hA hreg₀ hreg nu z₀ C hb c) u
  rw [nativeDifferenceMultiplier_affine K hnu z₀ A₀ A hA₀ hA hreg₀ hreg C hb c] at hv
  simpa only [nativeAffineGraphOutput, nativeGraphRemainder,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, nativeGraphHessian_core,
    nativeCompactCoreToGraph_value] using hv.symm

/-- Uniform graph-to-H norm bound for the physical regular remainder. -/
theorem nativeGraphRemainder_norm_le (hC : 0 ≤ C) :
    ‖nativeGraphRemainder K hnu z₀ G hG hregG A₀ A hA₀ hA hreg₀ hreg C hb‖ ≤ 4 * C := by
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  calc
    _ ≤ (4 * C) * 1 := mul_le_mul
      (nativeDifferenceMultiplier_norm_le K hnu z₀ A₀ A hA₀ hA hreg₀ hreg C hb hC)
      (norm_nativeGraphValue_le K hnu z₀ G hG hregG)
      (ContinuousLinearMap.opNorm_nonneg (nativeGraphValue K hnu z₀ G hG hregG)) (by positivity)
    _ = _ := mul_one _

/-- The actual default cutoff family, with one unchanged source graph. -/
def nativeCutoffGraphOutput (χ : ℝ → ℝ) (t : ℝ) :
    NativeGraphDomain K hnu z₀ G hG hregG →L[ℝ] H K nu :=
  nativeAffineGraphOutput K hnu z₀ G hG hregG A₀ A hA₀ hA hreg₀ hreg hd C hb (1 - χ t)

/-- C¹ in operator norm follows from the actual cutoff, after the native
value identification above. -/
theorem nativeCutoffGraphOutput_contDiff (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) :
    ContDiff ℝ 1 (nativeCutoffGraphOutput K hnu z₀ G hG hregG A₀ A hA₀ hA
      hreg₀ hreg hd C hb χ) := by
  exact affineTime_contDiff
    (nativeGraphHessian K hnu z₀ G hG hregG A₀ hA₀ hreg₀ hd)
    (nativeGraphRemainder K hnu z₀ G hG hregG A₀ A hA₀ hA hreg₀ hreg C hb) χ hχ

/-- The time derivative is the actual native physical commutator multiplier
composed with the actual graph inclusion, with the correct negative sign. -/
theorem nativeCutoffGraphOutput_hasDerivAt (χ : ℝ → ℝ) (t χ' : ℝ)
    (hχ : HasDerivAt χ χ' t) :
    HasDerivAt (nativeCutoffGraphOutput K hnu z₀ G hG hregG A₀ A hA₀ hA
      hreg₀ hreg hd C hb χ)
      ((-χ') • nativeGraphRemainder K hnu z₀ G hG hregG A₀ A hA₀ hA hreg₀ hreg C hb) t := by
  exact affineTime_hasDerivAt
    (nativeGraphHessian K hnu z₀ G hG hregG A₀ hA₀ hreg₀ hd)
    (nativeGraphRemainder K hnu z₀ G hG hregG A₀ A hA₀ hA hreg₀ hreg C hb) χ t χ' hχ

/-- On the left of the slab, the actual Hessian is the original A-Hessian. -/
theorem nativeCutoffGraphOutput_left (χ : ℝ → ℝ) (t : ℝ) (hχ : χ t = 0) :
    nativeCutoffGraphOutput K hnu z₀ G hG hregG A₀ A hA₀ hA hreg₀ hreg hd C hb χ t =
      nativeAffineGraphOutput K hnu z₀ G hG hregG A₀ A hA₀ hA hreg₀ hreg hd C hb 1 := by
  simp only [nativeCutoffGraphOutput, hχ, sub_zero]

/-- On the right of the slab, the actual Hessian is the reference Hessian. -/
theorem nativeCutoffGraphOutput_right (χ : ℝ → ℝ) (t : ℝ) (hχ : χ t = 1) :
    nativeCutoffGraphOutput K hnu z₀ G hG hregG A₀ A hA₀ hA hreg₀ hreg hd C hb χ t =
      nativeGraphHessian K hnu z₀ G hG hregG A₀ hA₀ hreg₀ hd := by
  apply ContinuousLinearMap.ext
  intro u
  change nativeGraphHessian K hnu z₀ G hG hregG A₀ hA₀ hreg₀ hd u +
    (1 - χ t) • (nativeGraphRemainder K hnu z₀ G hG hregG A₀ A hA₀ hA hreg₀ hreg C hb u) = _
  rw [hχ, sub_self, zero_smul, add_zero]

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
