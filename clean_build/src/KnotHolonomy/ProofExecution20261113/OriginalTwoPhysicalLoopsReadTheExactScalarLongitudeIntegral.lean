import KnotHolonomy.ProofExecution20261113.OriginalFlatDiagonalCurveTransportReadsItsActualScalarIntegral
import KnotHolonomy.FullContracts20261013.BoundaryModelRetained
import KnotHolonomy.Dots.Development.FlatCorrespondence.AbelianNormalizedRealization
import KnotHolonomy.Dots.Development.FlatCorrespondence.PeripheralTorusLoops
import KnotHolonomy.Topology.CircleFundamentalGroup

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
open MeasureTheory
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.ReferenceConnection
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 14000000
set_option maxRecDepth 10800
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SmoothTorusDescent
open KnotHolonomy.Topology.CircleFundamentalGroup
set_option maxHeartbeats 16000000
open KnotHolonomy.ProofExecution20261113.OriginalFlatDiagonalCurveTransportReadsItsActualScalarIntegral
set_option maxHeartbeats 21100000
set_option maxRecDepth 15200

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoPhysicalLoopsReadTheExactScalarLongitudeIntegral

private def axisLine (a b : ℝ) (t : ℝ) : Plane := (a*t, b*t)

private def torusLine (a b : ℝ) : ℝ → TorusSource := planeToTorus ∘ axisLine a b

private theorem line_smooth (a b : ℝ) : ContDiff ℝ ∞ (axisLine a b) :=
  (contDiff_const.mul contDiff_id).prodMk (contDiff_const.mul contDiff_id)

private theorem torus_smooth (a b : ℝ) : ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ (torusLine a b) :=
  planeToTorus_contMDiff.comp (line_smooth a b).contMDiff

private theorem line_rate (a b t : ℝ) :
    torusAngularForm (torusLine a b t) (realCurveTangent torusModel (torusLine a b) t) =
      (a,b) := by
  have hd : HasDerivAt (axisLine a b) (a,b) t := by
    change HasDerivAt (fun x : ℝ => (a * x, b * x)) (a,b) t
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id t).const_mul a).prodMk ((hasDerivAt_id t).const_mul b)
  let u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (1 : ℝ)
  have hc := mfderiv_comp_apply (f := axisLine a b) (g := planeToTorus) t
    ((planeToTorus_contMDiff _).mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt u
  change torusAngularForm (planeToTorus (axisLine a b t))
    (mfderiv 𝓘(ℝ, ℝ) torusModel (planeToTorus ∘ axisLine a b) t u) = _
  rw [hc, ← ContinuousLinearMap.comp_apply, torusAngularForm_pullback]
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (axisLine a b t))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (axisLine a b t)).symm
      (fderiv ℝ (axisLine a b) t ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t) u))) = _
  unfold u
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    fderiv_apply_one_eq_deriv, hd.deriv]

private theorem line_fst (a b t : ℝ) :
    (realCurveTangent torusModel (torusLine a b) t).1 =
      realCurveTangent (𝓡 1) (fun x => Circle.exp (b*x)) t := by
  have hfst : MDifferentiableAt torusModel (𝓡 1) Prod.fst (torusLine a b t) :=
    mdifferentiableAt_fst
  have hh := mfderiv_comp_apply (f := torusLine a b) (g := Prod.fst) t hfst
    (((torus_smooth a b) t).mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (1 : ℝ))
  rw [mfderiv_fst] at hh
  exact hh.symm

theorem the_actual_small_circle_paths_have_simultaneous_deck_values_with_the_negative_native_longitude_period :
  ∀ (K : Representative) (A : FlatConnection K) (freq : ℝ)
    (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (r : ℝ) (hr : 0 < r) (ht : r < tubeRadius K),
    (∀ (q : TorusSource) (u : TangentSpace torusModel q),
      A.val.val (radialTubePoint K r hr ht q)
        (mfderiv torusModel (𝓡 3) (radialTubePoint K r hr ht) q u) =
          (-freq * (torusAngularForm q u).1 + β q.1 u.1) •
            KnotHolonomy.Analysis.SU2AngularConnection.H) →
    let y := radialTubePoint K r hr ht (1, 1)
    let z : ℝ → Circle := fun t => Circle.exp (2 * Real.pi * t)
    let c := fun t => β (z t) (realCurveTangent (𝓡 1) z t)
    let v := -(∫ t in (0 : ℝ)..1, c t) / (2 * Real.pi)
    Continuous c ∧
    ∀ μ lon : Path y y,
      (∀ t, (μ t).val = tubeMap K (1, r • circleCoordinates (positiveLoop t))) →
      (∀ t, (lon t).val = tubeMap K (positiveLoop t, r • circleCoordinates 1)) →
      holonomy A y (FundamentalGroup.fromPath ⟦μ⟧) =
        deckHolonomy freq v (Multiplicative.ofAdd (1, 0)) ∧
      holonomy A y (FundamentalGroup.fromPath ⟦lon⟧) =
        deckHolonomy freq v (Multiplicative.ofAdd (0, 1)) := by
  intro K A freq β r hr ht hA y z c v
  let P := radialTubePoint K r hr ht
  have hP : ContMDiff torusModel (𝓡 3) ∞ P := radialTubePoint_contMDiff K r hr ht
  let γ (a b : ℝ) : C(ℝ, Complement K) :=
    ⟨P ∘ torusLine a b, hP.continuous.comp (torus_smooth a b).continuous⟩
  have hs (a b : ℝ) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ a b) :=
    hP.comp (torus_smooth a b)
  have hline (a b t : ℝ) :
      A.val.val (γ a b t) (realCurveTangent (𝓡 3) (γ a b) t) =
        (-freq * a + β (Circle.exp (b*t))
          (realCurveTangent (𝓡 1) (fun x => Circle.exp (b*x)) t)) •
          KnotHolonomy.Analysis.SU2AngularConnection.H := by
    have htan : realCurveTangent (𝓡 3) (γ a b) t =
        mfderiv torusModel (𝓡 3) P (torusLine a b t)
          (realCurveTangent torusModel (torusLine a b) t) :=
      mfderiv_comp_apply (f := torusLine a b) (g := P) t
        ((hP _).mdifferentiableAt (by simp)) (((torus_smooth a b) t).mdifferentiableAt (by simp))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (1 : ℝ))
    rw [htan]
    refine (hA (torusLine a b t) (realCurveTangent torusModel (torusLine a b) t)).trans ?_
    rw [line_rate, line_fst]
    rfl
  let τ := 2 * Real.pi
  have hτ : 0 < τ := mul_pos zero_lt_two Real.pi_pos
  have hμ (t : ℝ) : A.val.val (γ τ 0 t) (realCurveTangent (𝓡 3) (γ τ 0) t) =
      (-freq * τ) • KnotHolonomy.Analysis.SU2AngularConnection.H := by
    have hz (g : ℝ → Circle) (hg : g = fun _ => Circle.exp 0) :
        realCurveTangent (𝓡 1) g t = 0 := by
      subst g
      unfold realCurveTangent
      rw [mfderiv_const, zero_apply]
    have ht0 := hz (fun x => Circle.exp (0 * x)) (by funext x; rw [zero_mul])
    rw [hline, ht0, map_zero, add_zero]
  have hl (t : ℝ) : A.val.val (γ 0 τ t) (realCurveTangent (𝓡 3) (γ 0 τ) t) =
      c t • KnotHolonomy.Analysis.SU2AngularConnection.H := by
    rw [hline, mul_zero, zero_add]
  have hc : Continuous c := by
    have hcoeff := (curveCoefficient_contDiff (𝓡 3) A.val.val A.val.property.2
      (γ 0 τ) (hs 0 τ)).continuous
    have heq : (fun t => (curveCoefficient (𝓡 3) A.val.val (γ 0 τ) t 0 0).im) = c := by
      funext t
      unfold curveCoefficient
      rw [hl]
      change (c t • Complex.I).im = c t
      simp
    rw [← heq]
    exact Complex.continuous_im.comp (hcoeff.matrix_elem 0 0)
  refine ⟨hc, ?_⟩
  intro μ lon hm hn
  constructor
  · have hint : (∫ _t in (0 : ℝ)..1, -freq * τ) =
        -(2 * Real.pi) * (freq * ((1 : ℤ) : ℝ) + v * ((0 : ℤ) : ℝ)) := by
      rw [intervalIntegral.integral_const]
      simp only [τ, sub_zero, one_smul, Int.cast_one, Int.cast_zero]
      ring
    apply (the_actual_diagonal_coefficient_on_a_smooth_real_curve_gives_the_exact_deck_element_on_the_interval_and_every_matching_loop
      K A (γ τ 0) (hs τ 0) (fun _ => -freq * τ) continuous_const hμ freq v 1 0 hint).2 y μ
    intro t
    apply Subtype.ext
    change (μ t).val = tubeMap K (Circle.exp (0 * (t : ℝ)), r • circleCoordinates (positiveLoop t))
    rw [zero_mul, Circle.exp_zero]
    exact hm t
  · have hint : (∫ t in (0 : ℝ)..1, c t) =
        -(2 * Real.pi) * (freq * ((0 : ℤ) : ℝ) + v * ((1 : ℤ) : ℝ)) := by
      simp only [Int.cast_zero, Int.cast_one, mul_zero, zero_add, mul_one]
      change _ = -τ * (-(∫ t in (0 : ℝ)..1, c t) / τ)
      rw [neg_mul, mul_div_cancel₀ _ hτ.ne', neg_neg]
    apply (the_actual_diagonal_coefficient_on_a_smooth_real_curve_gives_the_exact_deck_element_on_the_interval_and_every_matching_loop
      K A (γ 0 τ) (hs 0 τ) c hc hl freq v 0 1 hint).2 y lon
    intro t
    apply Subtype.ext
    change (lon t).val = tubeMap K (positiveLoop t, r • circleCoordinates (Circle.exp (0 * (t : ℝ))))
    rw [zero_mul, Circle.exp_zero]
    exact hn t

end KnotHolonomy.ProofExecution20261113.OriginalTwoPhysicalLoopsReadTheExactScalarLongitudeIntegral
