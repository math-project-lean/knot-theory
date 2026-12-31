import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.TheActualThreeBallWeitzenbockFieldHasItsSignedDivergenceAndBoundarySquare

universe u

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev basis := EuclideanSpace.basisFun (Fin 3) ℝ

private def divergence (a : Space → Space) (p : Space) : ℝ :=
  ∑ i : Fin 3, ⟪basis i, fderiv ℝ a p (basis i)⟫_ℝ

private def gradientSquare (a : Space → Space) (p : Space) : ℝ :=
  ∑ i : Fin 3, ‖fderiv ℝ a p (basis i)‖ ^ 2

private def divCurlEnergy (a : Space → Space) (p : Space) : ℝ :=
  (divergence a p) ^ 2 + (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
    (⟪basis j, fderiv ℝ a p (basis i)⟫_ℝ -
      ⟪basis i, fderiv ℝ a p (basis j)⟫_ℝ) ^ 2

private def flux (a : Space → Space) (p : Space) : Space :=
  divergence a p • a p - fderiv ℝ a p (a p)

private theorem flux_contDiff (a : Space → Space) (ha : ContDiff ℝ 2 a) :
    ContDiff ℝ 1 (flux a) := by
  have ha₁ : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have hD : ContDiff ℝ 1 (fderiv ℝ a) := ha.fderiv_right (by norm_num)
  have hδ : ContDiff ℝ 1 (divergence a) := by
    unfold divergence
    exact ContDiff.sum (fun i _ =>
      contDiff_const.inner ℝ (hD.clm_apply contDiff_const))
  exact (hδ.smul ha₁).sub (hD.clm_apply ha₁)

/-- The two second-derivative traces agree by Hessian symmetry. The residual
first-derivative contraction is the difference of the curl and gradient squares. -/
private theorem divergence_flux (a : Space → Space) (ha : ContDiff ℝ 2 a) (p : Space) :
    divergence (flux a) p = divCurlEnergy a p - gradientSquare a p := by
  let D := fderiv ℝ a
  let H := fderiv ℝ D p
  let δ := divergence a
  let L := fderiv ℝ δ p
  let m (i j : Fin 3) := ⟪basis j, D p (basis i)⟫_ℝ
  have ha' : HasFDerivAt a (D p) p := (ha.differentiable (by norm_num) p).hasFDerivAt
  have hD₁ : ContDiff ℝ 1 D := ha.fderiv_right (by norm_num)
  have hD' : HasFDerivAt D H p := (hD₁.differentiable one_ne_zero p).hasFDerivAt
  have hrow (i : Fin 3) :
      HasFDerivAt (fun x => ⟪basis i, D x (basis i)⟫_ℝ)
        ((innerSL ℝ (basis i)).comp ((ContinuousLinearMap.apply ℝ Space (basis i)).comp H)) p := by
    exact (innerSL ℝ (basis i)).hasFDerivAt.comp p
      ((ContinuousLinearMap.apply ℝ Space (basis i)).hasFDerivAt.comp p hD')
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hrow i)
  have hδ' : HasFDerivAt δ (∑ i : Fin 3,
      (innerSL ℝ (basis i)).comp ((ContinuousLinearMap.apply ℝ Space (basis i)).comp H)) p :=
    hsum
  have hδ : HasFDerivAt δ L p := hδ'.differentiableAt.hasFDerivAt
  have hL (v : Space) : L v = ∑ i : Fin 3, ⟪basis i, H v (basis i)⟫_ℝ := by
    unfold L
    rw [hδ'.fderiv]
    simp
  have hflux (v : Space) : fderiv ℝ (flux a) p v =
      δ p • D p v + L v • a p - (H v (a p) + D p (D p v)) := by
    have ht := (hδ.smul ha').sub (hD'.clm_apply ha')
    change HasFDerivAt (flux a) _ p at ht
    rw [ht.fderiv]
    simp [add_comm]
  have hsecond :
      (∑ i : Fin 3, L (basis i) * ⟪basis i, a p⟫_ℝ) =
        ∑ i : Fin 3, ⟪basis i, H (basis i) (a p)⟫_ℝ := by
    have hsym := (ha.contDiffAt (x := p)).isSymmSndFDerivAt (by norm_num)
    calc
      _ = L (a p) := by
        have hspan := congrArg L (basis.sum_repr' (a p))
        simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using hspan
      _ = ∑ i : Fin 3, ⟪basis i, H (a p) (basis i)⟫_ℝ := hL (a p)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show H (a p) (basis i) = H (basis i) (a p) from hsym.eq _ _]
  have htrace (i : Fin 3) :
      ⟪basis i, D p (D p (basis i))⟫_ℝ = ∑ j : Fin 3, m i j * m j i := by
    have hexp := congrArg (fun v => ⟪basis i, D p v⟫_ℝ)
      (basis.sum_repr' (D p (basis i)))
    simpa only [m, map_sum, map_smul, inner_sum, real_inner_smul_right] using hexp.symm
  have hnorm (i : Fin 3) : ‖D p (basis i)‖ ^ 2 = ∑ j : Fin 3, m i j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have hp := basis.sum_inner_mul_inner (D p (basis i)) (D p (basis i))
    simpa only [m, pow_two, real_inner_comm (D p (basis i))] using hp.symm
  have hswap : (∑ i : Fin 3, ∑ j : Fin 3, m j i ^ 2) =
      ∑ i : Fin 3, ∑ j : Fin 3, m i j ^ 2 := Finset.sum_comm
  have hskew : (1 / 2 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3, (m i j - m j i)^2) =
      (∑ i : Fin 3, ∑ j : Fin 3, m i j ^ 2) - ∑ i : Fin 3, ∑ j : Fin 3, m i j * m j i := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum, hswap]
    ring
  have hfirst :
      (∑ i : Fin 3, δ p * ⟪basis i, D p (basis i)⟫_ℝ) = (δ p)^2 := by
    simp only [← Finset.mul_sum, pow_two, δ, divergence, D]
  calc
    divergence (flux a) p =
        (∑ i : Fin 3, δ p * ⟪basis i, D p (basis i)⟫_ℝ) +
        (∑ i : Fin 3, L (basis i) * ⟪basis i, a p⟫_ℝ) -
        ((∑ i : Fin 3, ⟪basis i, H (basis i) (a p)⟫_ℝ) +
          ∑ i : Fin 3, ⟪basis i, D p (D p (basis i))⟫_ℝ) := by
      simp only [divergence, hflux, inner_sub_right, inner_add_right,
        real_inner_smul_right, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = (δ p)^2 - ∑ i : Fin 3, ∑ j : Fin 3, m i j * m j i := by
      simp_rw [hfirst, hsecond, htrace]
      ring
    _ = divCurlEnergy a p - gradientSquare a p := by
      change _ = (δ p)^2 + (1 / 2 : ℝ) *
        (∑ i : Fin 3, ∑ j : Fin 3, (m i j - m j i)^2) -
          ∑ i : Fin 3, ‖D p (basis i)‖ ^ 2
      simp_rw [hnorm]
      rw [hskew]
      ring

/-- Differentiate the tangency equation on the normalized tangent line. -/
private theorem flux_normal_square (a : Space → Space) (ha : ContDiff ℝ 2 a)
    (htan : ∀ p : Space, ‖p‖ = 1 → ⟪p, a p⟫_ℝ = 0)
    (p : Space) (hp : ‖p‖ = 1) :
    ⟪p, flux a p⟫_ℝ = ‖a p‖ ^ 2 := by
  let v := a p
  let line := fun t : ℝ => p + t • v
  let curve := fun t : ℝ => ‖line t‖⁻¹ • line t
  have hline0 : line 0 = p := by simp [line]
  have hv : ⟪p, v⟫_ℝ = 0 := htan p hp
  have hline : HasDerivAt line v 0 := by
    simpa only [line, id_eq, one_smul, zero_add] using
      ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hr : ‖line 0‖ = 1 := by rw [hline0, hp]
  have hnorm : HasDerivAt (fun t : ℝ => ‖line t‖) 0 0 := by
    have hs := hline.norm_sq.sqrt (by rw [hr]; norm_num)
    simpa only [Real.sqrt_sq (norm_nonneg _), hline0, hv, mul_zero, zero_div] using hs
  have hcurve0 : curve 0 = p := by
    change ‖line 0‖⁻¹ • line 0 = p
    rw [hr, inv_one, one_smul, hline0]
  have hcurve : HasDerivAt curve v 0 := by
    have hh := (hnorm.inv (by rw [hr]; norm_num)).smul hline
    change HasDerivAt curve (‖line 0‖⁻¹ • v + (-(0 : ℝ) / ‖line 0‖ ^ 2) • line 0) 0 at hh
    simpa only [hr, neg_zero, zero_div, inv_one, zero_smul, one_smul, add_zero] using hh
  have heventually : ∀ᶠ t : ℝ in 𝓝 0, ‖curve t‖ = 1 := by
    have hn : ∀ᶠ t : ℝ in 𝓝 0, 0 < ‖line t‖ :=
      hnorm.continuousAt (Ioi_mem_nhds (show 0 < ‖line 0‖ by rw [hr]; norm_num))
    filter_upwards [hn] with t ht
    show ‖‖line t‖⁻¹ • line t‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_cancel₀ ht.ne']
  have ha' : HasDerivAt (fun t => a (curve t)) (fderiv ℝ a p v) 0 := by
    have had : HasFDerivAt a (fderiv ℝ a (curve 0)) (curve 0) :=
      (ha.differentiable (by norm_num) (curve 0)).hasFDerivAt
    simpa only [hcurve0, Function.comp_def] using had.comp_hasDerivAt 0 hcurve
  have hpair := hcurve.inner ℝ ha'
  have hzero : HasDerivAt (fun t : ℝ => ⟪curve t, a (curve t)⟫_ℝ) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [heventually] with t ht
    exact htan (curve t) ht
  have hvanish := hpair.unique hzero
  rw [hcurve0, real_inner_self_eq_norm_sq] at hvanish
  simp only [flux, inner_sub_right, real_inner_smul_right, htan p hp, mul_zero, zero_sub]
  change -⟪p, fderiv ℝ a p v⟫_ℝ = ‖v‖ ^ 2
  linarith

/-- Parseval and Cauchy–Schwarz bound the derivative in the radial direction. -/
private theorem radial_gradient_bound (a : Space → Space)
    (p : Space) (hp : p ∈ Metric.ball (0 : Space) 1) :
    ‖fderiv ℝ a p p‖ ^ 2 ≤ gradientSquare a p := by
  let L := fderiv ℝ a p
  let c (i : Fin 3) := |basis.repr p i|
  let b (i : Fin 3) := ‖L (basis i)‖
  have hreconstruct : L p = ∑ i : Fin 3, basis.repr p i • L (basis i) := by
    simpa only [map_sum, map_smul] using (congrArg L (basis.sum_repr p)).symm
  have hnorm : ‖L p‖ ≤ ∑ i : Fin 3, c i * b i := by
    rw [hreconstruct]
    simpa only [c, b, norm_smul, Real.norm_eq_abs] using
      norm_sum_le (Finset.univ : Finset (Fin 3)) (fun i => basis.repr p i • L (basis i))
  have hparseval : (∑ i : Fin 3, c i ^ 2) = ‖p‖ ^ 2 := by
    rw [← basis.repr.norm_map p, EuclideanSpace.real_norm_sq_eq]
    simp only [c, sq_abs]
  have hbound : ‖p‖ ≤ 1 := le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hp)
  calc
    ‖L p‖ ^ 2 ≤ (∑ i : Fin 3, c i * b i) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∑ i : Fin 3, c i ^ 2) * ∑ i : Fin 3, b i ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c b
    _ = ‖p‖ ^ 2 * gradientSquare a p := by rw [hparseval]; rfl
    _ ≤ gradientSquare a p := by
      have hs := pow_le_pow_left₀ (norm_nonneg p) hbound 2
      have hg : 0 ≤ gradientSquare a p := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      simpa only [one_pow, one_mul] using mul_le_mul_of_nonneg_right hs hg

theorem the_actual_three_ball_weitzenboeck_flux_has_the_exact_signed_square_and_radial_bound :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let div := fun (G : E → E) (p : E) =>
      ∑ i, ⟪e i, fderiv ℝ G p (e i)⟫_ℝ
    let B := Metric.ball (0 : E) 1
    let grad := fun (a : E → E) (p : E) =>
      ∑ i, ‖fderiv ℝ a p (e i)‖ ^ 2
    let d := fun (a : E → E) (p : E) (i j : Fin 3) =>
      ⟪e j, fderiv ℝ a p (e i)⟫_ℝ - ⟪e i, fderiv ℝ a p (e j)⟫_ℝ
    let energy := fun (a : E → E) (p : E) =>
      (div a p)^2 + (1 / 2 : ℝ) * ∑ i, ∑ j, (d a p i j)^2
    ∀ a : E → E, ContDiff ℝ 2 a → (∀ p, ‖p‖ = 1 → ⟪p, a p⟫_ℝ = 0) →
    let G := fun p => div a p • a p - fderiv ℝ a p (a p)
    ContDiff ℝ 1 G ∧
      (∀ p, div G p = energy a p - grad a p) ∧
      (∀ p, ‖p‖ = 1 → ⟪p, G p⟫_ℝ = ‖a p‖ ^ 2) ∧
      (∀ p ∈ B, ‖fderiv ℝ a p p‖ ^ 2 ≤ grad a p) := by
  dsimp only
  intro a ha htan
  have hb (i : Fin 3) : basis i = EuclideanSpace.single i (1 : ℝ) := by
    rw [basis, EuclideanSpace.basisFun_apply]
  have hfluxEq : flux a = fun p : Space =>
      (∑ i : Fin 3, ⟪EuclideanSpace.single i (1 : ℝ),
          fderiv ℝ a p (EuclideanSpace.single i (1 : ℝ))⟫_ℝ) • a p -
        fderiv ℝ a p (a p) := by
    funext p
    simp only [flux, divergence, hb]
  simpa only [hfluxEq, divergence, divCurlEnergy, gradientSquare, hb] using
    (show ContDiff ℝ 1 (flux a) ∧
        (∀ p, divergence (flux a) p = divCurlEnergy a p - gradientSquare a p) ∧
        (∀ p, ‖p‖ = 1 → ⟪p, flux a p⟫_ℝ = ‖a p‖ ^ 2) ∧
        (∀ p ∈ Metric.ball (0 : Space) 1, ‖fderiv ℝ a p p‖ ^ 2 ≤ gradientSquare a p) from
      ⟨flux_contDiff a ha, divergence_flux a ha, flux_normal_square a ha htan,
        radial_gradient_bound a⟩)

end KnotHolonomy.ProofExecution20261113.TheActualThreeBallWeitzenbockFieldHasItsSignedDivergenceAndBoundarySquare
