import P053NativeOrderInclusion
import GeometryRawChartNorms
import GeometryChartBoundsTransfer
import GeometryLocalizedOrderMap
import RellichLocalizedCompletion

/-! Original native compact-chart Rellich at every tensor degree.
The completed spaces carry exactly I02's physical finite-jet form. The
coordinate equivalence is derived from its actual connection, metric and
density; no norm-comparison or elliptic estimate is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 1
set_option maxHeartbeats 800000
open Set Function MeasureTheory
open scoped ContDiff Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeEuclideanL2 NativeCompactMultipliers NativeSobolevCompletion
open P038.LocalizedCompletion

namespace P053.RellichNativeOrdered
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (C : LocalConnectionCoefficients A V)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (g : NativeMetricData A) (i : A.Chart) (q r : ℕ)
  (Rq : NativeOrderedTensorData A V B q)
  (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
  (L : NativeOrdered A.dimension q (V i) ≃L[ℝ] NativeE r)
  (χ ρ : A.Model → ℝ)
  (hχc : Continuous χ) (hχcompact : HasCompactSupport χ)
  (hχU : tsupport χ ⊆ A.domain i) (hχnonneg : ∀ z, 0 ≤ χ z)
  (hρ : ContinuousOn ρ (A.domain i))
  (hρpos : ∀ z ∈ A.domain i, 0 < ρ z)
  (hχone : ∀ z ∈ K, χ z = 1)

local instance nativeCoreAddGroup : AddCommGroup
    (NativeCompactCore.Core A (fun j => NativeOrdered A.dimension q (V j))
      Rq.toNativeLinearTransport) := by
  letI (j : A.Chart) : AddCommGroup (NativeOrdered A.dimension q (V j)) :=
    (inferInstance : NormedAddCommGroup (NativeOrdered A.dimension q (V j))).toAddCommGroup
  exact Submodule.addCommGroup _
local instance stageAdd : AddCommGroup (P038.RawChartCore.Stage Rq i K) :=
  Submodule.addCommGroup _
local instance stageModule : Module ℝ (P038.RawChartCore.Stage Rq i K) := inferInstance

local notation "J[" m "]" => P038.RawChartNorms.physicalInsertion B C hC hΓ g i q m Rq K
  χ ρ hχc hχcompact hχU hχnonneg hρ hρpos
local notation "T[" m "]" => P038.RawChartCore.graph Rq i K hK hKU L m
local notation "F[" m "]" => P038.RawChartNorms.physicalForm B C hC hΓ g i q m Rq
  χ ρ hχc hχcompact hχU hχnonneg hρ hρpos

/- Exact physical order inclusion before restriction to compact support. -/
def ambientDrop (m : ℕ) : completedCore (F[m+1]) →L[ℝ] completedCore (F[m]) :=
  NativeOrder.inclusion Rq C g hC hΓ (fun _ : Unit => i) (fun _ => χ) (fun _ => ρ)
    (fun _ => volume) (fun _ => hχc) (fun _ => hχcompact) (fun _ => hχU)
    (fun _ => hρ) (fun _ => hχnonneg) (fun _ z hz => (hρpos z hz).le) m (m+1)

theorem ambientDrop_core (m : ℕ) (s : P038.RawChartCore.Stage Rq i K) :
    ambientDrop B C hC hΓ g i q Rq χ ρ hχc hχcompact hχU hχnonneg hρ hρpos m
      (J[m+1] s) = J[m] s :=
  NativeOrder.inclusion_core Rq C g hC hΓ (fun _ : Unit => i) (fun _ => χ) (fun _ => ρ)
    (fun _ => volume) (fun _ => hχc) (fun _ => hχcompact) (fun _ => hχU)
    (fun _ => hρ) (fun _ => hχnonneg) (fun _ z hz => (hρpos z hz).le)
    m (m+1) (Nat.le_succ m) s.val

/- Restriction to the closure of precisely the same original compact core. -/
def drop (m : ℕ) : closedStage (J[m+1]) →L[ℝ] closedStage (J[m]) :=
  P038.LocalizedOrderMap.restrict (J[m]) (J[m+1])
    (ambientDrop B C hC hΓ g i q Rq χ ρ hχc hχcompact hχU hχnonneg hρ hρpos m)
    (ambientDrop_core B C hC hΓ g i q Rq K χ ρ hχc hχcompact hχU hχnonneg hρ hρpos m)

@[simp] theorem drop_core (m : ℕ) (s : P038.RawChartCore.Stage Rq i K) :
    drop B C hC hΓ g i q Rq K χ ρ hχc hχcompact hχU hχnonneg hρ hρpos m
      (stageInsertion (J[m+1]) s) = stageInsertion (J[m]) s :=
  P038.LocalizedOrderMap.restrict_core ..

theorem drop_original (m : ℕ) (u : closedStage (J[m+1])) :
    (drop B C hC hΓ g i q Rq K χ ρ hχc hχcompact hχU hχnonneg hρ hρpos m u).val =
      ambientDrop B C hC hΓ g i q Rq χ ρ hχc hχcompact hχU hχnonneg hρ hρpos m u.val := rfl

/- The finite constants are supplied by the existing proved physical
jet comparison, retaining the original chart-order divisor and density. -/
include hχone in
theorem coordinate_bounds (m : ℕ) :
    ∃ cf cg : ℝ, 0 ≤ cf ∧ 0 ≤ cg ∧ ∀ s : P038.RawChartCore.Stage Rq i K,
      ‖T[m] s‖ ≤ cf * ‖J[m] s‖ ∧ ‖J[m] s‖ ≤ cg * ‖T[m] s‖ := by
  obtain ⟨cf,cg,hF,hG,hbounds⟩ := P038.RawChartNorms.core_two_sided
    B C hC hΓ g i q r m Rq K hK hKU L χ ρ
    hχc hχcompact hχU hχnonneg hρ hρpos hχone
  exact ⟨cf,cg,hF.le,hG.le,hbounds⟩

def coordinates (m : ℕ) : closedStage (J[m]) ≃L[ℝ] closedStage (T[m]) :=
  P038.ChartBoundsTransfer.fromBounds (J[m]) (T[m])
    (coordinate_bounds B C hC hΓ g i q r Rq K hK hKU L χ ρ
      hχc hχcompact hχU hχnonneg hρ hρpos hχone m)

@[simp] theorem coordinates_core (m : ℕ) (s : P038.RawChartCore.Stage Rq i K) :
    coordinates B C hC hΓ g i q r Rq K hK hKU L χ ρ
      hχc hχcompact hχU hχnonneg hρ hρpos hχone m (stageInsertion (J[m]) s) =
      stageInsertion (T[m]) s :=
  P038.ChartBoundsTransfer.fromBounds_core ..

theorem schwartz_support (s : P038.RawChartCore.Stage Rq i K) :
    tsupport (P038.RawChartCore.schwartz Rq i K hK hKU L s) ⊆ K := by
  apply closure_minimal _ hK.isClosed
  intro z hz
  by_contra hzK
  exact hz (P038.RawChartCore.field_zero_outside Rq i K L s z hzK)

/- Actual native H^(m+1) to H^m compactness, with a constructed physical
order inclusion and derived coordinates on the same fixed compact chart. -/
include hK hKU L hχone in
theorem drop_compact (m : ℕ) : IsCompactOperator
    (drop B C hC hΓ g i q Rq K χ ρ hχc hχcompact hχU hχnonneg hρ hρpos m) :=
  P038.RellichLocalizedCompletion.orderDrop_isCompact A.dimension r m K hK
    (J[m]) (J[m+1]) (T[m]) (T[m+1])
    (coordinates B C hC hΓ g i q r Rq K hK hKU L χ ρ
      hχc hχcompact hχU hχnonneg hρ hρpos hχone m)
    (coordinates B C hC hΓ g i q r Rq K hK hKU L χ ρ
      hχc hχcompact hχU hχnonneg hρ hρpos hχone (m+1))
    (coordinates_core B C hC hΓ g i q r Rq K hK hKU L χ ρ
      hχc hχcompact hχU hχnonneg hρ hρpos hχone m)
    (coordinates_core B C hC hΓ g i q r Rq K hK hKU L χ ρ
      hχc hχcompact hχU hχnonneg hρ hρpos hχone (m+1))
    (P038.RawChartCore.schwartz Rq i K hK hKU L)
    (fun _ => rfl) (fun _ => rfl)
    (drop B C hC hΓ g i q Rq K χ ρ hχc hχcompact hχU hχnonneg hρ hρpos m)
    (drop_core B C hC hΓ g i q Rq K χ ρ hχc hχcompact hχU hχnonneg hρ hρpos m)
    (schwartz_support B i q r Rq K hK hKU L)

end P053.RellichNativeOrdered
