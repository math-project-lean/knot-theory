import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeComplex
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open SC01
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

def pointWeight (k : ℕ) (w : M → ℝ) (a : PointForms (M := M) I k) :
    PointForms (M := M) I k := fun p => w p • a p

theorem pointWeight_coordinate (k : ℕ) (w : M → ℝ) (a : PointForms (M := M) I k)
    (p : M) (z : E) :
    nativeCoordinate I k (pointWeight I k w a) p z =
      w ((extChartAt I p).symm z) • nativeCoordinate I k a p z := rfl

def smoothWeight (k : ℕ) (w : M → ℝ) (hw : ContMDiff I 𝓘(ℝ,ℝ) ∞ w)
    (a : NativeSmooth (M := M) I k) : NativeSmooth (M := M) I k :=
  ⟨pointWeight I k w a.val, by
    intro p
    have hW : ContDiffOn ℝ ∞ (fun z => w ((extChartAt I p).symm z)) (extChartAt I p).target :=
      (hw.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I:=I) (n:=∞) p)).contDiffOn
    exact (hW.smul (a.property p)).congr (fun z _ => pointWeight_coordinate I k w a.val p z)⟩

theorem pointWeight_zero_off_support (k : ℕ) (w : M → ℝ) (a : PointForms (M := M) I k) (p : M)
    (hp : p ∉ tsupport w) : pointWeight I k w a p = 0 := by
  have hz : w p = 0 := by
    by_contra hn
    exact hp (subset_closure hn)
  rw [pointWeight,hz]
  let b : E [⋀^Fin k]→L[ℝ] ℂ := a p
  exact (show (0 : ℝ) • b = 0 from zero_smul ℝ b)

#print axioms smoothWeight
#print axioms pointWeight_zero_off_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
