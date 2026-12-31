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

namespace KnotHolonomy.ProofExecution20261113.AUniformPolynomialKernelHasPolynomialConvolutionsWithAllCompactDensities

universe u

private abbrev ThreeSpace := EuclideanSpace ℝ (Fin 3)

private abbrev CoordinatePolynomial := MvPolynomial (Fin 3) ℝ

private abbrev evaluate (q : CoordinatePolynomial) (x : ThreeSpace) : ℝ :=
  MvPolynomial.eval (fun i => x i) q

private theorem evaluate_continuous_map {A : Type*} [TopologicalSpace A]
    (coordinates : Fin 3 → C(A, ℝ)) (q : CoordinatePolynomial) (x : A) :
    (MvPolynomial.aeval coordinates q) x =
      MvPolynomial.eval (fun i => coordinates i x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
      simp only [map_add, ContinuousMap.add_apply, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, ContinuousMap.mul_apply, MvPolynomial.aeval_X,
        MvPolynomial.eval_X, hp]

private theorem evaluation_continuous (q : CoordinatePolynomial) :
    Continuous (evaluate q) := by
  let coordinates : Fin 3 → C(ThreeSpace, ℝ) := fun i =>
    ⟨fun x => x i, PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i⟩
  have heq : (⇑(MvPolynomial.aeval coordinates q) : ThreeSpace → ℝ) = evaluate q := by
    funext x
    exact evaluate_continuous_map coordinates q x
  exact heq ▸ (MvPolynomial.aeval coordinates q).continuous

private theorem approximate_on_compact (K : Set ThreeSpace) (hK : IsCompact K)
    (k : ThreeSpace → ℝ) (hk : Continuous k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : CoordinatePolynomial, ∀ y ∈ K, ‖evaluate q y - k y‖ < δ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let coordinates : Fin 3 → C(K, ℝ) := fun i =>
    ⟨fun y => y.val i,
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_subtype_val⟩
  let polynomialMap : CoordinatePolynomial →ₐ[ℝ] C(K, ℝ) :=
    MvPolynomial.aeval coordinates
  let polynomials : Subalgebra ℝ C(K, ℝ) := polynomialMap.range
  have separates : polynomials.SeparatesPoints := by
    intro x y hxy
    have hcoord : ∃ i : Fin 3, x.val i ≠ y.val i := by
      by_contra h
      push Not at h
      exact hxy (Subtype.ext (PiLp.ext h))
    obtain ⟨i, hi⟩ := hcoord
    refine ⟨_, ⟨coordinates i, ?_, rfl⟩, hi⟩
    exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X coordinates i⟩
  obtain ⟨g, hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      polynomials separates (fun y : K => k y.val)
      (hk.comp continuous_subtype_val) δ hδ
  obtain ⟨q, hq⟩ := (show (g : C(K, ℝ)) ∈ polynomialMap.range from g.property)
  refine ⟨q, fun y hy => ?_⟩
  have hgy : (g : C(K, ℝ)) ⟨y, hy⟩ = evaluate q y := by
    rw [← hq]
    exact evaluate_continuous_map coordinates q ⟨y, hy⟩
  simpa only [hgy] using hg (⟨y, hy⟩ : K)

private theorem coordinate_times_integral (p : CoordinatePolynomial)
    (i : Fin 3) (x : ThreeSpace) (f : ThreeSpace → ℝ)
    (hf : Continuous f) (hcf : HasCompactSupport f) :
    (∫ y : ThreeSpace, evaluate (p * MvPolynomial.X i) (x - y) * f y) =
      x i * (∫ y : ThreeSpace, evaluate p (x - y) * f y) -
        (∫ y : ThreeSpace, evaluate p (x - y) * (y i * f y)) := by
  let translated : ThreeSpace → ℝ := fun y => evaluate p (x - y)
  have htranslated : Continuous translated :=
    (evaluation_continuous p).comp (continuous_const.sub continuous_id)
  have hcoordinate : Continuous (fun y : ThreeSpace => y i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hmoment : HasCompactSupport (fun y : ThreeSpace => y i * f y) :=
    hcf.mul_left
  have hfirst : Integrable (fun y : ThreeSpace => x i * (translated y * f y)) :=
    (continuous_const.mul (htranslated.mul hf)).integrable_of_hasCompactSupport
      hcf.mul_left.mul_left
  have hsecond : Integrable (fun y : ThreeSpace => translated y * (y i * f y)) :=
    (htranslated.mul (hcoordinate.mul hf)).integrable_of_hasCompactSupport
      hmoment.mul_left
  have integrands (y : ThreeSpace) :
      evaluate (p * MvPolynomial.X i) (x - y) * f y =
        x i * (translated y * f y) - translated y * (y i * f y) := by
    simp only [evaluate, translated, map_mul, MvPolynomial.eval_X, PiLp.sub_apply]
    ring
  calc
    (∫ y : ThreeSpace, evaluate (p * MvPolynomial.X i) (x - y) * f y) =
        ∫ y : ThreeSpace, (x i * (translated y * f y) - translated y * (y i * f y)) :=
      integral_congr_ae (Eventually.of_forall integrands)
    _ = (∫ y : ThreeSpace, x i * (translated y * f y)) -
        (∫ y : ThreeSpace, translated y * (y i * f y)) :=
      integral_sub hfirst hsecond
    _ = _ := by rw [integral_const_mul]

private theorem convolution_polynomial (q : CoordinatePolynomial) :
    ∀ f : ThreeSpace → ℝ, Continuous f → HasCompactSupport f →
      ∃ g : CoordinatePolynomial, ∀ x : ThreeSpace,
        evaluate g x = ∫ y : ThreeSpace, evaluate q (x - y) * f y := by
  induction q using MvPolynomial.induction_on with
  | C a =>
      intro f _ _
      refine ⟨MvPolynomial.C (a * ∫ y : ThreeSpace, f y), fun x => ?_⟩
      simpa only [evaluate, MvPolynomial.eval_C] using
        (integral_const_mul (μ := volume) a f).symm
  | add p q hp hq =>
      intro f hf hcf
      obtain ⟨g, hg⟩ := hp f hf hcf
      obtain ⟨h, hh⟩ := hq f hf hcf
      refine ⟨g + h, fun x => ?_⟩
      have integrable (r : CoordinatePolynomial) :
          Integrable (fun y : ThreeSpace => evaluate r (x - y) * f y) := by
        have htranslate : Continuous (fun y : ThreeSpace => evaluate r (x - y)) :=
          (evaluation_continuous r).comp (continuous_const.sub continuous_id)
        exact (htranslate.mul hf).integrable_of_hasCompactSupport hcf.mul_left
      calc
        evaluate (g + h) x = evaluate g x + evaluate h x := map_add _ _ _
        _ = (∫ y : ThreeSpace, evaluate p (x - y) * f y) +
            (∫ y : ThreeSpace, evaluate q (x - y) * f y) := by rw [hg, hh]
        _ = ∫ y : ThreeSpace, (evaluate p (x - y) * f y + evaluate q (x - y) * f y) :=
          (integral_add (integrable p) (integrable q)).symm
        _ = _ := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun y => by simp only [evaluate, map_add, add_mul])
  | mul_X p i hp =>
      intro f hf hcf
      have hcoordinate : Continuous (fun y : ThreeSpace => y i) :=
        PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
      obtain ⟨g, hg⟩ := hp f hf hcf
      obtain ⟨h, hh⟩ := hp (fun y => y i * f y) (hcoordinate.mul hf) hcf.mul_left
      refine ⟨MvPolynomial.X i * g - h, fun x => ?_⟩
      calc
        evaluate (MvPolynomial.X i * g - h) x = x i * evaluate g x - evaluate h x := by
          simp only [evaluate, map_sub, map_mul, MvPolynomial.eval_X]
        _ = x i * (∫ y : ThreeSpace, evaluate p (x - y) * f y) -
            (∫ y : ThreeSpace, evaluate p (x - y) * (y i * f y)) := by rw [hg, hh]
        _ = _ := (coordinate_times_integral p i x f hf hcf).symm

theorem each_continuous_kernel_has_a_uniform_polynomial_approximation_with_genuine_polynomial_convolutions :
  let E := EuclideanSpace ℝ (Fin 3)
    let R := MvPolynomial (Fin 3) ℝ
    let ev := fun (q : R) (x : E) => MvPolynomial.eval (fun i => x i) q
    ∀ (K : Set E), IsCompact K → ∀ k : E → ℝ, Continuous k → ∀ δ : ℝ, 0 < δ →
      ∃ q : R, (∀ y ∈ K, ‖ev q y - k y‖ < δ) ∧
        ∀ f : E → ℝ, Continuous f → HasCompactSupport f →
          ∃ g : R, ∀ x : E, ev g x = ∫ y : E, ev q (x - y) * f y := by
  intro E R ev K hK k hk δ hδ
  obtain ⟨q, hq⟩ := approximate_on_compact K hK k hk δ hδ
  exact ⟨q, hq, convolution_polynomial q⟩

end KnotHolonomy.ProofExecution20261113.AUniformPolynomialKernelHasPolynomialConvolutionsWithAllCompactDensities
