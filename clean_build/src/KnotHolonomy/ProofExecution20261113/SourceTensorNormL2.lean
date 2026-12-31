import KnotHolonomy.ProofExecution20261113.SourceTensorBorelReadout
import KnotHolonomy.ProofExecution20261113.TensorHSBasisChange

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Bundle Manifold MeasureTheory
open scoped BigOperators Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.SourceTensorBorelReadout
open KnotHolonomy.ProofExecution20261113.GlobalTrivialTensorReadout
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open KnotHolonomy.ProofExecution20261113.PhysicalTensorReadout
open KnotHolonomy.ProofExecution20261113.LocalTensorChartReadout
open KnotHolonomy.ProofExecution20261113.ChartSmoothMetricFrame
open KnotHolonomy.ProofExecution20261113.TensorHSReadout
open KnotHolonomy.ProofExecution20261113.TensorHSBasisChange
run_cmd Lean.logInfo "SOURCE_TENSOR_NORM:BEGIN_NOT_PASS"
namespace KnotHolonomy.ProofExecution20261113.SourceTensorNormL2

local instance (K : Representative) : SecondCountableTopology (Complement K) := sourceSecondCountable K

abbrev CombinedValue := WithLp 2 (EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) 0) ×
  EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) 1))

def combinedReadout (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (u : SmoothExtended K) : Complement K → CombinedValue :=
  fun q => WithLp.toLp 2 (scalarReadout K nu hnu u q, oneReadout K nu hnu u q)

theorem combinedReadout_full_value : combinedReadout =
    fun (K : Representative) (nu : ℝ) (hnu : nu ≠ 0) (u : SmoothExtended K) (q : Complement K) =>
      WithLp.toLp 2 (scalarReadout K nu hnu u q, oneReadout K nu hnu u q) := rfl

private def oldFrame (K : Representative) (nu : ℝ) (hnu : nu ≠ 0) (q : Complement K)
    (i : Fin 3) : PhysicalTangent (BoundaryConeMetric.metric K nu hnu) q :=
  ⟨patchedConeFrame K nu 1 q i⟩

private theorem oldFrame_orthonormal (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (q : Complement K) : Orthonormal ℝ (oldFrame K nu hnu q) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  simpa only [oldFrame, PhysicalTangent.inner_eq_g, BoundaryConeMetric.metric_tensor_apply] using
    patchedConeFrame_inner K hnu 1 q i j

private theorem oldFrame_basis_exists (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (q : Complement K) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ (PhysicalTangent (BoundaryConeMetric.metric K nu hnu) q),
      ∀ i, b i = oldFrame K nu hnu q i := by
  have h := (oldFrame_orthonormal K nu hnu q).comp
    (fun i : (Set.univ : Set (Fin 3)) => i.val) Subtype.val_injective
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq
    (physical_finrank (BoundaryConeMetric.metric K nu hnu) q)
  exact ⟨b, fun i => hb i (Set.mem_univ i)⟩

private def oldONB (K : Representative) (nu : ℝ) (hnu : nu ≠ 0) (q : Complement K) :
    OrthonormalBasis (Fin 3) ℝ (PhysicalTangent (BoundaryConeMetric.metric K nu hnu) q) :=
  Classical.choose (oldFrame_basis_exists K nu hnu q)

private theorem oldONB_value (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (q : Complement K) (i : Fin 3) : oldONB K nu hnu q i = oldFrame K nu hnu q i :=
  Classical.choose_spec (oldFrame_basis_exists K nu hnu q) i

private theorem readout_norm_old (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (q : Complement K) {p : ℕ}
    (T : KnotHolonomy.ProofExecution20261113.LocalTensorChartReadout.NativeField
      (n := 3) (p := p) (M := Complement K) (F := HilbertSU2)) :
    ‖globalReadout (BoundaryConeMetric.metric K nu hnu) coefficientONB T q‖ ^ 2 =
      ∑ a : Fin p → Fin 3, ‖PhysicalTangent.physicalTensor (BoundaryConeMetric.metric K nu hnu) q
        (T q) (fun j => oldONB K nu hnu q (a j))‖ ^ 2 := by
  obtain ⟨a, hs, h⟩ := globalReadout_selected_norm_sq
    (BoundaryConeMetric.metric K nu hnu) coefficientONB T q
  rw [h]
  let b := (((extChartAt (𝓡 3) a).left_inv hs ▸
    physicalONB (BoundaryConeMetric.metric K nu hnu) a (extChartAt (𝓡 3) a q)
      ((extChartAt (𝓡 3) a).map_source hs)) :
        OrthonormalBasis (Fin 3) ℝ (PhysicalTangent (BoundaryConeMetric.metric K nu hnu) q))
  rw [← coord_norm_sq b coefficientONB, ← coord_norm_sq (oldONB K nu hnu q) coefficientONB]
  rw [coord_norm_basis_independent b (oldONB K nu hnu q) coefficientONB coefficientONB]

run_cmd Lean.logInfo "SOURCE_TENSOR_NORM:FRAME_NOT_PASS"

theorem combinedReadout_point_norm (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (u : SmoothExtended K) (q : Complement K) :
    ‖combinedReadout K nu hnu u q‖ =
      ‖fieldCoordinates K nu 1 (smoothNativeField K u) q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hs := readout_norm_old K nu hnu q (BoundaryOrbifoldSobolev.scalarTensor K u)
  have ho := readout_norm_old K nu hnu q (BoundaryOrbifoldSobolev.oneTensor K u.2)
  rw [show ‖combinedReadout K nu hnu u q‖ ^ 2 =
    ‖scalarReadout K nu hnu u q‖ ^ 2 + ‖oneReadout K nu hnu u q‖ ^ 2 by
      exact WithLp.prod_norm_sq_eq_of_L2 _]
  change ‖scalarReadout K nu hnu u q‖ ^ 2 = _ at hs
  change ‖oneReadout K nu hnu u q‖ ^ 2 = _ at ho
  rw [hs, ho]
  simp [fieldCoordinates, fiberCoordinates, smoothNativeField, BoundaryOrbifoldSobolev.scalarTensor,
    BoundaryOrbifoldSobolev.oneTensor, PhysicalTangent.physicalTensor_apply, oldONB_value, oldFrame,
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  let e : (Fin 1 → Fin 3) ≃ Fin 3 :=
    { toFun := fun f => f 0
      invFun := fun i _ => i
      left_inv := by intro f; funext j; fin_cases j; rfl
      right_inv := by intro i; rfl }
  calc
    (∑ x : Fin 1 → Fin 3, ‖u.2 q (patchedConeFrame K nu 1 q (x 0))‖ ^ 2) =
        ∑ i : Fin 3, ‖u.2 q (patchedConeFrame K nu 1 q i)‖ ^ 2 :=
      Fintype.sum_equiv e _ _ (by intro x; rfl)
    _ = _ := by simp [Fin.sum_univ_succ]

run_cmd Lean.logInfo "SOURCE_TENSOR_NORM:POINT_NOT_PASS"

theorem combinedReadout_stronglyMeasurable (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (u : SmoothExtended K) : StronglyMeasurable (combinedReadout K nu hnu u) := by
  have hs := scalarReadout_stronglyMeasurable K nu hnu u
  have ho := oneReadout_stronglyMeasurable K nu hnu u
  have hm := (WithLp.prod_continuous_toLp 2 _ _).comp_stronglyMeasurable (hs.prodMk ho)
  have heq : (inferInstance : MeasurableSpace (Complement K)) = borel (Complement K) :=
    BorelSpace.measurable_eq
  rw [← heq] at hm
  exact hm

theorem combinedReadout_memLp (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (u : SmoothExtended K) (hu : RegularCoverSmooth K n ell (smoothNativeField K u)) :
    MemLp (combinedReadout K (n : ℝ) hn u) 2 (patchedConeMeasure K (n : ℝ)) := by
  have hold := regularCoverSmooth_memL2 K (by exact_mod_cast hn) ell 1 u hu
  have hm : AEStronglyMeasurable (combinedReadout K (n : ℝ) hn u) (patchedConeMeasure K (n : ℝ)) :=
    (combinedReadout_stronglyMeasurable K (n : ℝ) hn u).aestronglyMeasurable
  change eLpNorm (combinedReadout K (n : ℝ) hn u) 2 (patchedConeMeasure K (n : ℝ)) < ⊤
  rw [eLpNorm_congr_norm_ae hm hold.aestronglyMeasurable
    (Filter.Eventually.of_forall (combinedReadout_point_norm K (n : ℝ) hn u))]
  exact hold

theorem combinedReadout_toLp_norm (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (u : SmoothExtended K) (hu : RegularCoverSmooth K n ell (smoothNativeField K u)) :
    ‖(combinedReadout_memLp K n ell hn u hu).toLp (combinedReadout K (n : ℝ) hn u)‖ =
      ‖BoundaryOrbifoldSobolev.physicalValue K n ell hn u hu‖ := by
  rw [BoundaryOrbifoldSobolev.physicalValue, toH, Lp.norm_toLp, Lp.norm_toLp]
  apply congrArg ENNReal.toReal
  exact eLpNorm_congr_norm_ae (combinedReadout_memLp K n ell hn u hu).aestronglyMeasurable
    (regularCoverSmooth_memL2 K (by exact_mod_cast hn) ell 1 u hu).aestronglyMeasurable
    (Filter.Eventually.of_forall (combinedReadout_point_norm K (n : ℝ) hn u))

run_cmd Lean.logInfo "SOURCE_TENSOR_NORM:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.SourceTensorNormL2





