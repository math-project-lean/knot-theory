import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10NativeFilledWedge
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
open SC01 SC03
open KnotHolonomy.Dots.SharedGeometry
variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E4 H) [IsManifold I ∞ M]
local notation "NF" => (NativeSmooth (M:=M) I)
local notation "J" => Complex.conjCLE.toContinuousLinearMap

theorem filledFirstConj_coordinate (k : ℕ) (a : NF k) (p : M) :
    nativeCoordinate I k (smoothFirstConj I k a).val p =
      postmapAltCLM J k ∘ nativeCoordinate I k a.val p := by
  funext z
  ext v
  rfl

/-- This is the exact SC01 derivative of the filled conjugate, including
boundary chart points; conjugation is real-linear on the native fibres. -/
theorem nativeD_smoothFirstConj (k : ℕ) (a : NF k) :
    nativeD I k (smoothFirstConj I k a) = smoothFirstConj I (k+1) (nativeD I k a) := by
  apply Subtype.ext
  funext p
  let e := extChartAt I p
  let z := e p
  have hz : z ∈ e.target := e.map_source (mem_extChartAt_source p)
  apply nativeCoordinate_center_injective I (k+1) p
  change nativeCoordinate I (k+1) (nativeRawD I k (smoothFirstConj I k a).val) p z =
    nativeCoordinate I (k+1) (smoothFirstConj I (k+1) (nativeD I k a)).val p z
  rw [nativeCoordinate_nativeRawD I k (smoothFirstConj I k a) p z hz,
    filledFirstConj_coordinate,filledFirstConj_coordinate]
  change _ = postmapAltCLM J (k+1) (nativeCoordinate I (k+1) (nativeRawD I k a.val) p z)
  rw [nativeCoordinate_nativeRawD I k a p z hz]
  exact extDerivWithin_postmap J k (nativeCoordinate I k a.val p) e.target z
    (((a.property p).differentiableOn (by simp)) z hz)
    (uniqueDiffOn_extChartAt_target p z hz)

#print axioms nativeD_smoothFirstConj
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
