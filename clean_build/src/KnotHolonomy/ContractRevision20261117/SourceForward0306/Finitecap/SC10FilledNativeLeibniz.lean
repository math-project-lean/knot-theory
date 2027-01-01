import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10NativeFilledWedge
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03LocalWedgeLeibnizOneTwo
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
open SC01 SC03 SC06
open KnotHolonomy.ContractRevision20261114
open ActualCapInteriorProductForms075 ActualCapComplexGlobalD029 ActualCapComplexLinearDifferential030
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
local notation "NF" => (NativeSmooth (M := M) I)

theorem filled_scalar_coordinate (k : ℕ) (a : NF 0) (b : NF k) (p : M) :
    nativeCoordinate I k (nativeScalarWedge I k a b).val p =
      fun z => complexWedge₀ k (nativeCoordinate I 0 a.val p z) (nativeCoordinate I k b.val p z) :=
  funext (fun _ => complexWedge₀_comp (E := E) (F := E) _ _ _ _)

theorem filled_one_coordinate (k : ℕ) (a : NF 1) (b : NF k) (p : M) :
    nativeCoordinate I (k+1) (smoothOneWedge I k a b).val p =
      fun z => complexWedge₁ k (nativeCoordinate I 1 a.val p z) (nativeCoordinate I k b.val p z) :=
  funext (fun _ => complexWedge₁_comp (E := E) (F := E) _ _ _ _)

theorem filled_middle_coordinate (a b : NF 2) (p : M) :
    nativeCoordinate I 4 (smoothMiddleWedge I a b).val p =
      fun z => complexWedge₂₂ (nativeCoordinate I 2 a.val p z) (nativeCoordinate I 2 b.val p z) :=
  funext (fun _ => complexWedge₂₂_comp _ _ _)

theorem filled_nativeD_coordinate (k : ℕ) (a : NF k) (p : M) (z : E)
    (hz : z ∈ (extChartAt I p).target) :
    nativeCoordinate I (k+1) (nativeD I k a).val p z =
      extDerivWithin (nativeCoordinate I k a.val p) (extChartAt I p).target z :=
  nativeCoordinate_nativeRawD I k a p z hz

theorem filled_nativeScalar_leibniz (k : ℕ) (a : NF 0) (b : NF k) :
    nativeD I k (nativeScalarWedge I k a b) =
      smoothOneWedge I k (nativeD I 0 a) b + nativeScalarWedge I (k+1) a (nativeD I k b) := by
  apply Subtype.ext
  funext p
  let e := extChartAt I p
  let z := e p
  have hz : z ∈ e.target := e.map_source (mem_extChartAt_source p)
  apply nativeCoordinate_center_injective I (k+1) p
  change nativeCoordinate I (k+1) (nativeD I k (nativeScalarWedge I k a b)).val p z =
    nativeCoordinate I (k+1)
      ((smoothOneWedge I k (nativeD I 0 a) b).val + (nativeScalarWedge I (k+1) a (nativeD I k b)).val) p z
  rw [filled_nativeD_coordinate I k _ p z hz,nativeCoordinate_add,Pi.add_apply,
    filled_scalar_coordinate,filled_one_coordinate,filled_scalar_coordinate]
  change _ = complexWedge₁ k (nativeCoordinate I 1 (nativeD I 0 a).val p z)
      (nativeCoordinate I k b.val p z) +
    complexWedge₀ (k+1) (nativeCoordinate I 0 a.val p z)
      (nativeCoordinate I (k+1) (nativeD I k b).val p z)
  rw [filled_nativeD_coordinate I 0 a p z hz, filled_nativeD_coordinate I k b p z hz]
  exact localWedgeLeibniz₀ k _ _ e.target z (a.property p) (b.property p) hz
    (uniqueDiffOn_extChartAt_target p z hz)

theorem filledCoordinate_sub (k : ℕ) (a b : PointForms (M := M) I k) (p : M) :
    nativeCoordinate I k (a-b) p = nativeCoordinate I k a p - nativeCoordinate I k b p := rfl

theorem filled_nativeOneTwo_leibniz (a : NF 1) (b : NF 2) :
    nativeD I 3 (smoothOneWedge I 2 a b) =
      smoothMiddleWedge I (nativeD I 1 a) b - smoothOneWedge I 3 a (nativeD I 2 b) := by
  apply Subtype.ext
  funext p
  let e := extChartAt I p
  let z := e p
  have hz : z ∈ e.target := e.map_source (mem_extChartAt_source p)
  apply nativeCoordinate_center_injective I 4 p
  change nativeCoordinate I 4 (nativeD I 3 (smoothOneWedge I 2 a b)).val p z =
    nativeCoordinate I 4
      ((smoothMiddleWedge I (nativeD I 1 a) b).val - (smoothOneWedge I 3 a (nativeD I 2 b)).val) p z
  rw [filled_nativeD_coordinate I 3 _ p z hz,filledCoordinate_sub,Pi.sub_apply,
    filled_one_coordinate,filled_middle_coordinate,filled_one_coordinate]
  change _ = complexWedge₂₂ (nativeCoordinate I 2 (nativeD I 1 a).val p z) (nativeCoordinate I 2 b.val p z) -
    complexWedge₁ 3 (nativeCoordinate I 1 a.val p z) (nativeCoordinate I 3 (nativeD I 2 b).val p z)
  rw [filled_nativeD_coordinate I 1 a p z hz, filled_nativeD_coordinate I 2 b p z hz]
  exact localWedgeLeibniz₁₂ _ _ e.target z (a.property p) (b.property p) hz
    (uniqueDiffOn_extChartAt_target p z hz)

#print axioms filled_nativeScalar_leibniz
#print axioms filled_nativeOneTwo_leibniz
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
