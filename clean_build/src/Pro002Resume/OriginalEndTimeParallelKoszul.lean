import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian
import KnotHolonomy.ProofExecution20261113.LeviCivitaKoszul

noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Pro002Resume.OriginalEndTimeParallelKoszul

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]

private theorem scalar_constant_germ_has_zero_native_derivative
    (f : M → ℝ) (q : M) (c : ℝ)
    (h : f =ᶠ[𝓝 q] fun _ => c) : mvfderiv (𝓡 4) f q = 0 := by
  have hd : mfderiv (𝓡 4) 𝓘(ℝ,ℝ) f q = 0 := by
    simpa only [mfderiv_const,ContinuousLinearMap.comp_zero] using
      h.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ))
  simp only [mvfderiv,hd,ContinuousLinearMap.comp_zero]

/-- The actual native Koszul formula turns the literal product-coordinate
metric germs into parallel time. This is the algebraic assembly step: the
coordinate smoothness, commutation and product metric germs are explicit
inputs and must be supplied from the original end, not added to V003. -/
theorem same_native_connection_has_parallel_time_from_product_coordinate_germs
    (g : SmoothMetric M) (q : M)
    (X : Model 3 × ℝ → CovariantSobolev.VectorField (n := 4) (M := M))
    (hSmooth : ∀ v, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun y => (⟨y,X v y⟩ : TangentBundle (𝓡 4) M)) q)
    (hSpan : Surjective (fun v => X v q))
    (hCommute : ∀ v w, VectorField.mlieBracket (𝓡 4) (X v) (X w) q = 0)
    (hTimePair : ∀ v,
      (fun y => g.tensor y (X v y) (X (0,1) y)) =ᶠ[𝓝 q] fun _ => v.2)
    (hTimeMetric : ∀ v w,
      mvfderiv (𝓡 4) (fun y => g.tensor y (X v y) (X w y)) q (X (0,1) q) = 0) :
    (∀ v, CovariantSobolev.leviCivitaFormula g (X (0,1)) (X v) q = 0) ∧
    (∀ v, CovariantSobolev.leviCivitaFormula g (X v) (X (0,1)) q = 0) := by
  have hPairDeriv (v : Model 3 × ℝ) :
      mvfderiv (𝓡 4) (fun y => g.tensor y (X v y) (X (0,1) y)) q = 0 :=
    scalar_constant_germ_has_zero_native_derivative _ q v.2 (hTimePair v)
  have hReversePair (v : Model 3 × ℝ) :
      (fun y => g.tensor y (X (0,1) y) (X v y)) =ᶠ[𝓝 q] fun _ => v.2 := by
    filter_upwards [hTimePair v] with y hy
    exact (g.symmetric y (X (0,1) y) (X v y)).trans hy
  have hReverseDeriv (v : Model 3 × ℝ) :
      mvfderiv (𝓡 4) (fun y => g.tensor y (X (0,1) y) (X v y)) q = 0 :=
    scalar_constant_germ_has_zero_native_derivative _ q v.2 (hReversePair v)
  have hLCpair (v w : Model 3 × ℝ) :
      g.tensor q (CovariantSobolev.leviCivitaFormula g (X (0,1)) (X v) q) (X w q) = 0 := by
    rw [LeviCivitaKoszul.koszul g q (X v) (X (0,1)) (X w)
      (hSmooth v) (hSmooth (0,1)) (hSmooth w)]
    rw [hReverseDeriv w,hTimeMetric w v,hPairDeriv v]
    simp only [ContinuousLinearMap.zero_apply,hCommute,map_zero,zero_add,
      zero_sub,sub_zero,zero_div]
  have hFirst (v : Model 3 × ℝ) :
      CovariantSobolev.leviCivitaFormula g (X (0,1)) (X v) q = 0 := by
    by_contra hv
    have hpos := g.positive q
      (CovariantSobolev.leviCivitaFormula g (X (0,1)) (X v) q) hv
    obtain ⟨w,hw⟩ := hSpan (CovariantSobolev.leviCivitaFormula g (X (0,1)) (X v) q)
    change X w q = CovariantSobolev.leviCivitaFormula g (X (0,1)) (X v) q at hw
    have hz := hLCpair v w
    rw [hw] at hz
    exact (ne_of_gt hpos) hz
  refine ⟨hFirst,?_⟩
  intro v
  have ht := LeviCivitaKoszul.torsion_free g q (X v) (X (0,1))
    (hSmooth v) (hSmooth (0,1))
  rw [hFirst v,hCommute v (0,1),zero_sub] at ht
  exact neg_eq_zero.mp ht

end Pro002Resume.OriginalEndTimeParallelKoszul

/- Exact additional existing parent inputs for the following actual-end
instantiation. These checks do not assert that its premises are yet supplied. -/
open private coordinate_inverse_differentials smooth_constant_coordinate_section
  same_spatial_end_metric scalar_germ_mvfderiv from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian

#check coordinate_inverse_differentials
#check smooth_constant_coordinate_section
#check same_spatial_end_metric
#check scalar_germ_mvfderiv
