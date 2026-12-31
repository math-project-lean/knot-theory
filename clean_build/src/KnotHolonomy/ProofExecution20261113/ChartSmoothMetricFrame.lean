import KnotHolonomy.ProofExecution20261113.ChartMetricCoefficients
import KnotHolonomy.ProofExecution20261113.VaryingMetricGramSchmidt
import KnotHolonomy.ProofExecution20261113.PhysicalTensorReadout

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Bundle Manifold Module
open scoped BigOperators Topology ContDiff Manifold Matrix InnerProductSpace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.ChartMetricCoefficients
open KnotHolonomy.ProofExecution20261113.VaryingMetricGramSchmidt
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open KnotHolonomy.ProofExecution20261113.PhysicalTensorReadout
run_cmd Lean.logInfo "CHART_SMOOTH_FRAME:BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.ChartSmoothMetricFrame
universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

-- Actual matrix assumptions, supplied by the chart metric itself.
theorem actual_sym (g : SmoothMetric (n := n) M) (a : M) :
    ∀ x ∈ (extChartAt (𝓡 n) a).target, ∀ i j,
      chartMetric g a x i j = chartMetric g a x j i := by
  intro x hx i j
  exact chartMetric_symmetric g a x i j

theorem actual_pos (g : SmoothMetric (n := n) M) (a : M) :
    ∀ x ∈ (extChartAt (𝓡 n) a).target, ∀ v : Vec n, v ≠ 0 →
      0 < metricPair (chartMetric g a x) v v := by
  intro x hx v hv
  apply chartMetric_positive g a x hx (fun i => v i)
  intro h
  apply hv
  ext i
  exact congrFun h i

run_cmd Lean.logInfo "CHART_SMOOTH_FRAME:ACTUAL_MATRIX_NOT_PASS"

def frameCoeff (g : SmoothMetric (n := n) M) (a : M) (x : Model n) (i : Fin n) : Vec n :=
  normalizedFrame (chartMetric g a x) i

theorem frameCoeff_full_value :
    (frameCoeff (n := n) (M := M)) =
      (fun (g : SmoothMetric (n := n) M) (a : M) (x : Model n) (i : Fin n) =>
        normalizedFrame (chartMetric g a x) i) := rfl

theorem frameCoeff_smooth (g : SmoothMetric (n := n) M) (a : M) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun x : Model n => frameCoeff g a x i)
      (extChartAt (𝓡 n) a).target := by
  exact normalizedFrame_smooth _ (chartMetric g a) (actual_sym g a) (actual_pos g a)
    (chartMetric_smooth g a) i

theorem frameCoeff_entry_smooth (g : SmoothMetric (n := n) M) (a : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x : Model n => frameCoeff g a x i j)
      (extChartAt (𝓡 n) a).target := by
  exact (contDiffOn_piLp 2).1 (frameCoeff_smooth g a i) j

def nativeFrame (g : SmoothMetric (n := n) M) (a : M) (x : Model n) (i : Fin n) :
    TangentSpace (𝓡 n) ((extChartAt (𝓡 n) a).symm x) :=
  ∑ j, (frameCoeff g a x i j) • chartFrame a x j

theorem nativeFrame_full_value :
    (nativeFrame (n := n) (M := M)) =
      (fun (g : SmoothMetric (n := n) M) (a : M) (x : Model n) (i : Fin n) =>
        ∑ j, (frameCoeff g a x i j) • chartFrame a x j) := rfl

theorem nativeFrame_pair (g : SmoothMetric (n := n) M) (a : M) (x : Model n)
    (hx : x ∈ (extChartAt (𝓡 n) a).target) (i j : Fin n) :
    g.tensor ((extChartAt (𝓡 n) a).symm x) (nativeFrame g a x i) (nativeFrame g a x j) =
      if i = j then 1 else 0 := by
  have h := normalizedFrame_pair (extChartAt (𝓡 n) a).target (chartMetric g a)
    (actual_sym g a) (actual_pos g a) x hx i j
  rw [show metricPair (chartMetric g a x) (normalizedFrame (chartMetric g a x) i)
      (normalizedFrame (chartMetric g a x) j) =
      g.tensor ((extChartAt (𝓡 n) a).symm x) (nativeFrame g a x i) (nativeFrame g a x j) by
        exact chartMetric_bilinear g a x _ _] at h
  exact h

def physicalFrame (g : SmoothMetric (n := n) M) (a : M) (x : Model n) (i : Fin n) :
    PhysicalTangent g ((extChartAt (𝓡 n) a).symm x) :=
  (PhysicalTangent.toNative g ((extChartAt (𝓡 n) a).symm x)).symm (nativeFrame g a x i)

theorem physicalFrame_full_value :
    (physicalFrame (n := n) (M := M)) =
      (fun (g : SmoothMetric (n := n) M) (a : M) (x : Model n) (i : Fin n) =>
        (PhysicalTangent.toNative g ((extChartAt (𝓡 n) a).symm x)).symm (nativeFrame g a x i)) := rfl

theorem physicalFrame_pair (g : SmoothMetric (n := n) M) (a : M) (x : Model n)
    (hx : x ∈ (extChartAt (𝓡 n) a).target) (i j : Fin n) :
    ⟪physicalFrame g a x i, physicalFrame g a x j⟫_ℝ = if i = j then 1 else 0 := by
  simpa only [physicalFrame, PhysicalTangent.inner_eq_g, PhysicalTangent.toNative_symm_apply] using
    nativeFrame_pair g a x hx i j

theorem physicalFrame_orthonormal (g : SmoothMetric (n := n) M) (a : M) (x : Model n)
    (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    Orthonormal ℝ (physicalFrame g a x) := by
  apply orthonormal_iff_ite.mpr
  exact physicalFrame_pair g a x hx

theorem physicalFrame_basis_exists (g : SmoothMetric (n := n) M) (a : M) (x : Model n)
    (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (PhysicalTangent g ((extChartAt (𝓡 n) a).symm x)),
      ∀ i, b i = physicalFrame g a x i := by
  have h := (physicalFrame_orthonormal g a x hx).comp
    (fun i : (Set.univ : Set (Fin n)) => i.val) Subtype.val_injective
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq
    (physical_finrank g ((extChartAt (𝓡 n) a).symm x))
  exact ⟨b, fun i => hb i (Set.mem_univ i)⟩

def physicalONB (g : SmoothMetric (n := n) M) (a : M) (x : Model n)
    (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    OrthonormalBasis (Fin n) ℝ (PhysicalTangent g ((extChartAt (𝓡 n) a).symm x)) :=
  Classical.choose (physicalFrame_basis_exists g a x hx)

theorem physicalONB_data_value :
    (physicalONB (n := n) (M := M)) =
      (fun (g : SmoothMetric (n := n) M) (a : M) (x : Model n)
        (hx : x ∈ (extChartAt (𝓡 n) a).target) =>
          Classical.choose (physicalFrame_basis_exists g a x hx)) := rfl

theorem physicalONB_full_value (g : SmoothMetric (n := n) M) (a : M) (x : Model n)
    (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    ⇑(physicalONB g a x hx) = physicalFrame g a x := by
  funext i
  exact Classical.choose_spec (physicalFrame_basis_exists g a x hx) i

run_cmd Lean.logInfo "CHART_SMOOTH_FRAME:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.ChartSmoothMetricFrame


