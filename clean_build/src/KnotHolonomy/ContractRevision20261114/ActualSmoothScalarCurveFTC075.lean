import KnotHolonomy.ContractRevision20261114.ActualSmoothScalarPeriod075
import KnotHolonomy.ContractRevision20261114.ScalarSubdivisionFTC075
import KnotHolonomy.ContractRevision20261031.ActualNormalMeridianScalarLimit
import KnotHolonomy.ContractRevision20261031.NativeActualMeridianCurve

/-!
Real FTC readback of the NEW eta-free scalar path value against the SAME
original matrix connection. Actual patch gradients supply every segment
derivative; original smooth-boundary regularity supplies integrability.
The adapted partition is internal. A smooth curve is generic lemma data,
not an added SOURCE premise: the final native-meridian specialization
uses the already derived original curve smoothness and literal path.
No real period value, late hR, phase action or holonomy is assumed here.
SOURCE_ONLY/UNBUILT; no legacy zero-eta object is identified by this result.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261114.ActualSmoothScalarCurveFTC075
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis ReferenceConnection
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Family.KnotBoundaryTorus KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryScalarConnection
open KnotHolonomy.ContractRevision20261031.ActualNormalMeridianScalarLimit
open KnotHolonomy.ContractRevision20261031.NativeActualMeridianCurve
open ActualSmoothBoundaryPhaseAtlas075 ActualSmoothScalarPeriod075
open ScalarPathSubdivision075 ScalarSubdivisionFTC075

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

/-- Only the curve's actual smoothness at this point is consumed; the
coefficient is the original boundary matrix evaluated on its actual tangent. -/
theorem smoothScalarPhasePatch_curve_hasDerivAt
    (side : Bool) {a : Complement (ASDGeometry.endKnot (K := K) side)}
    (A : SmoothScalarPhasePatch S side a)
    (gamma : ℝ → Complement (ASDGeometry.endKnot (K := K) side))
    (t : ℝ) (hgamma : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 3) ∞ gamma t)
    (hpatch : gamma t ∈ A.domain) :
    HasDerivAt (fun s => A.phase (gamma s))
      (actualBoundaryCurveScalarIntegrand S side gamma t) t := by
  have hA : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ) A.phase (gamma t) :=
    (A.phase_smooth.contMDiffAt (A.domain_isOpen.mem_nhds hpatch)).mdifferentiableAt (by simp)
  have hgd : MDifferentiableAt 𝓘(ℝ,ℝ) (𝓡 3) gamma t :=
    hgamma.mdifferentiableAt (by simp)
  have hdiff : DifferentiableAt ℝ (fun s => A.phase (gamma s)) t := by
    simpa only [Function.comp_def] using (hA.comp t hgd).differentiableAt
  have hc := mvfderiv_comp_apply t hA hgd (1 : TangentSpace 𝓘(ℝ,ℝ) t)
  have hn : mvfderiv 𝓘(ℝ,ℝ) (fun s => A.phase (gamma s)) t 1 =
      actualBoundaryCurveScalarIntegrand S side gamma t := by
    calc
      _ = mvfderiv (𝓡 3) A.phase (gamma t)
          (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) gamma t 1) := by
        simpa only [Function.comp_def] using hc
      _ = matrixDiagonalImag ((S.boundary side).val (gamma t)
          (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) gamma t 1)) := by
        convert! A.phase_gradient (gamma t) hpatch
          (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) gamma t 1) using 1 <;> rfl
      _ = actualBoundaryCurveScalarIntegrand S side gamma t := rfl
  have hderiv : deriv (fun s => A.phase (gamma s)) t =
      actualBoundaryCurveScalarIntegrand S side gamma t := by
    rw [mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply] at hn
    change (fderiv ℝ (fun s => A.phase (gamma s)) t) 1 = _
    convert! hn using 1 <;> rfl
  exact hderiv ▸ hdiff.hasDerivAt

/-- A literal parametrized smooth curve computes the selected real path
value by the original scalar integral. All partition/derivative/integrability
suppliers are internal; hread is a literal parametrization readback. -/
theorem actualSmoothScalarPathValue_eq_intervalIntegral
    (hAb : AbelianBoundary S) (side : Bool)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (p : Path x y)
    (gamma : ℝ → Complement (ASDGeometry.endKnot (K := K) side))
    (hgamma : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ gamma)
    (length : ℝ) (hlength : 0 < length)
    (hread : ∀ t : unitInterval, p t = gamma (length*(t : ℝ))) :
    actualSmoothScalarPathValue S hAb side p =
      ∫ t in (0 : ℝ)..length, actualBoundaryCurveScalarIntegrand S side gamma t := by
  let P := actualSmoothScalarPhaseFamily S hAb side
  obtain ⟨t,ht0,ht,N,htN,chart,hchart⟩ := exists_scalarPathCoverSubdivision p p.continuous
    (fun a => (P a).domain) (fun a => (P a).domain_isOpen)
    (fun s => ⟨p s,(P (p s)).center_mem⟩)
  have hint : IntervalIntegrable (actualBoundaryCurveScalarIntegrand S side gamma)
      volume 0 length :=
    (actualBoundaryCurveScalarIntegrand_continuous S side gamma hgamma).intervalIntegrable 0 length
  have hd (i : ℕ) (hi : i < N) (s : ℝ)
      (hs : s ∈ uIcc (length*(t i : ℝ)) (length*(t (i+1) : ℝ))) :
      HasDerivAt (fun z => (P (chart i)).phase (gamma z))
        (actualBoundaryCurveScalarIntegrand S side gamma s) s := by
    have hends : length*(t i : ℝ) ≤ length*(t (i+1) : ℝ) :=
      mul_le_mul_of_nonneg_left (ht (Nat.le_succ i)) hlength.le
    rw [uIcc_of_le hends] at hs
    have hs0 : 0 ≤ s := (mul_nonneg hlength.le (t i).property.1).trans hs.1
    have hs1 : s ≤ length := hs.2.trans
      (mul_le_of_le_one_right hlength.le (t (i+1)).property.2)
    let v : unitInterval := ⟨s/length,div_nonneg hs0 hlength.le,(div_le_one hlength).mpr hs1⟩
    have hv : v ∈ Icc (t i) (t (i+1)) := by
      constructor
      · change (t i : ℝ) ≤ s/length
        apply (le_div_iff₀ hlength).mpr
        simpa only [mul_comm] using hs.1
      · change s/length ≤ (t (i+1) : ℝ)
        apply (div_le_iff₀ hlength).mpr
        simpa only [mul_comm] using hs.2
    have hscale : length*(v : ℝ) = s := by
      dsimp only [v]
      field_simp [ne_of_gt hlength] <;> ring
    have hp := hchart i hi hv
    rw [hread,hscale] at hp
    exact smoothScalarPhasePatch_curve_hasDerivAt S side (P (chart i)) gamma s (hgamma s) hp
  rw [actualSmoothScalarPathValue_eq_sum S hAb side p t ht0 ht N htN chart hchart]
  unfold scalarSubdivisionSum
  simp only [hread]
  exact scalarSubdivision_FTC gamma length hlength t ht0 ht N htN chart
    (fun a => (P a).phase) (actualBoundaryCurveScalarIntegrand S side gamma) hint hd

/-- The already constructed positive ORIGINAL meridian loop, with its
literal radius/longitude/2*pi parametrization, reads back its REAL period.
No late-hR value or desired holonomy is inserted into this theorem. -/
theorem actualSmoothScalarNativeMeridian_realPeriod
    (hAb : AbelianBoundary S) (side : Bool) (s : TubeAngle)
    (r : TubeRadial (ASDGeometry.endKnot (K := K) side)) :
    Multiplicative.toAdd (actualSmoothScalarPeriodHom S hAb side
      (nativeActualMeridianCurve (ASDGeometry.endKnot (K := K) side) s r 0)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (nativeActualMeridianLoop (ASDGeometry.endKnot (K := K) side) s r)))) =
      actualBoundaryCurveScalarPeriod S side
        (nativeActualMeridianCurve (ASDGeometry.endKnot (K := K) side) s r) := by
  change actualSmoothScalarPathValue S hAb side
      (nativeActualMeridianLoop (ASDGeometry.endKnot (K := K) side) s r) =
    ∫ t in (0 : ℝ)..(2*Real.pi), actualBoundaryCurveScalarIntegrand S side
      (nativeActualMeridianCurve (ASDGeometry.endKnot (K := K) side) s r) t
  exact actualSmoothScalarPathValue_eq_intervalIntegral S hAb side
    (nativeActualMeridianLoop (ASDGeometry.endKnot (K := K) side) s r)
    (nativeActualMeridianCurve (ASDGeometry.endKnot (K := K) side) s r)
    (nativeActualMeridianCurve_contMDiff (ASDGeometry.endKnot (K := K) side) s r)
    (2*Real.pi) Real.two_pi_pos (fun _ => rfl)

end KnotHolonomy.ContractRevision20261114.ActualSmoothScalarCurveFTC075
end
