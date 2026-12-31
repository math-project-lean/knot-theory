import Pro002Resume.OriginalEndTimeParallelKoszul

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
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open private scalar_constant_germ_has_zero_native_derivative from
  Pro002Resume.OriginalEndTimeParallelKoszul

namespace Pro002Resume.OriginalNativeIndexedParallelKoszul

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The already used native Koszul argument depends only on a spanning
index family, a distinguished time index and constant pairing values.
This removes any identification of the original coordinate Pi model
with the Euclidean tangent model; no new Raw hypothesis is asserted. -/
theorem same_native_connection_has_parallel_vector_from_indexed_metric_germs
    {ι : Type*} (time : ι) (c : ι → ℝ)
    (g : SmoothMetric M) (q : M)
    (X : ι → CovariantSobolev.VectorField (n := 4) (M := M))
    (hSmooth : ∀ v, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun y => (⟨y,X v y⟩ : TangentBundle (𝓡 4) M)) q)
    (hSpan : Surjective (fun v => X v q))
    (hCommute : ∀ v w, VectorField.mlieBracket (𝓡 4) (X v) (X w) q = 0)
    (hTimePair : ∀ v,
      (fun y => g.tensor y (X v y) (X time y)) =ᶠ[𝓝 q] fun _ => c v)
    (hTimeMetric : ∀ v w,
      mvfderiv (𝓡 4) (fun y => g.tensor y (X v y) (X w y)) q (X time q) = 0) :
    (∀ v, CovariantSobolev.leviCivitaFormula g (X time) (X v) q = 0) ∧
    (∀ v, CovariantSobolev.leviCivitaFormula g (X v) (X time) q = 0) := by
  have hPairDeriv (v : ι) :
      mvfderiv (𝓡 4) (fun y => g.tensor y (X v y) (X time y)) q = 0 :=
    scalar_constant_germ_has_zero_native_derivative _ q (c v) (hTimePair v)
  have hReversePair (v : ι) :
      (fun y => g.tensor y (X time y) (X v y)) =ᶠ[𝓝 q] fun _ => c v := by
    filter_upwards [hTimePair v] with y hy
    exact (g.symmetric y (X time y) (X v y)).trans hy
  have hReverseDeriv (v : ι) :
      mvfderiv (𝓡 4) (fun y => g.tensor y (X time y) (X v y)) q = 0 :=
    scalar_constant_germ_has_zero_native_derivative _ q (c v) (hReversePair v)
  have hLCpair (v w : ι) :
      g.tensor q (CovariantSobolev.leviCivitaFormula g (X time) (X v) q) (X w q) = 0 := by
    rw [LeviCivitaKoszul.koszul g q (X v) (X time) (X w)
      (hSmooth v) (hSmooth time) (hSmooth w)]
    rw [hReverseDeriv w,hTimeMetric w v,hPairDeriv v]
    simp only [ContinuousLinearMap.zero_apply,hCommute,map_zero,zero_add,
      zero_sub,sub_zero,zero_div]
  have hFirst (v : ι) :
      CovariantSobolev.leviCivitaFormula g (X time) (X v) q = 0 := by
    by_contra hv
    have hpos := g.positive q
      (CovariantSobolev.leviCivitaFormula g (X time) (X v) q) hv
    obtain ⟨w,hw⟩ := hSpan (CovariantSobolev.leviCivitaFormula g (X time) (X v) q)
    change X w q = CovariantSobolev.leviCivitaFormula g (X time) (X v) q at hw
    have hz := hLCpair v w
    rw [hw] at hz
    exact (ne_of_gt hpos) hz
  refine ⟨hFirst,?_⟩
  intro v
  have ht := LeviCivitaKoszul.torsion_free g q (X v) (X time)
    (hSmooth v) (hSmooth time)
  rw [hFirst v,hCommute v time,zero_sub] at ht
  exact neg_eq_zero.mp ht


end Pro002Resume.OriginalNativeIndexedParallelKoszul
