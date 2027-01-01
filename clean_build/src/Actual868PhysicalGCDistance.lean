import Actual868NativeMinimizer
import Source867FiniteCostSet
import Unit866Equivalence
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeNormalCoverMetricRegularity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open GC03 GC04 GC05 GC06 Geometry.GG02 Geometry.Native782
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)
local notation "g₈" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
variable (e : Coord 4 ≃L[ℝ] Model 4)
local notation "T₈" => fun q => tensorMatrix (originalTensor x d S p e q)


/-- Equality of the actual finite candidate sets. Both directions transport all legs and joins. -/
theorem source868_GC_native_iff (O : Set (Coord 4)) (a b : Coord 4) (l : ℝ) :
    PiecewiseLength T₈ O a b l ↔ ambientPathLength 𝓘(ℝ,Model 4) g₈ (e '' O) (e a) (e b) l :=
  piecewise_iff_unit866.trans (source867_all_unit_competitors x d S p e O a b l)

/-- A true GC minimizer, not an unqualified finite-infimum assertion. -/
theorem source868_ofReal_actual_distance_of_least (O : Set (Coord 4)) (a b : Coord 4) (μ : ℝ)
    (hl : IsLeast {l | PiecewiseLength T₈ O a b l} μ) :
    ambientIntrinsic 𝓘(ℝ,Model 4) g₈ (e '' O) (e a) (e b) =
      ENNReal.ofReal (intrinsicBoxDistance T₈ O a b) := by
  change (⨅ l : {j : ℝ // ambientPathLength 𝓘(ℝ,Model 4) g₈ (e '' O) (e a) (e b) j},
    ENNReal.ofReal l.val) = ENNReal.ofReal (sInf {j | PiecewiseLength T₈ O a b j})
  rw [hl.csInf_eq]
  apply le_antisymm
  · exact iInf_le (fun l : {j : ℝ // ambientPathLength 𝓘(ℝ,Model 4) g₈ (e '' O) (e a) (e b) j} =>
      ENNReal.ofReal l.val) ⟨μ,(source868_GC_native_iff x d S p e O a b μ).1 hl.1⟩
  · apply le_iInf
    intro l
    exact ENNReal.ofReal_le_ofReal (hl.2 ((source868_GC_native_iff x d S p e O a b l.val).2 l.property))

theorem source868_actual_full_chart_distance (hS : S.GeometryConditions) (K O : Set (Coord 4))
    (hK : IsCompact K) (hKO : K ⊆ O) (ho : IsOpen O) :
    ∃ r > 0, ∀ c ∈ K, ∀ y : Coord 4, dist y c < r →
      ambientIntrinsic 𝓘(ℝ,Model 4) g₈ (e '' O) (e c) (e y) =
        ENNReal.ofReal (intrinsicBoxDistance T₈ O c y) := by
  obtain ⟨r,hr,hm⟩ := original868_native_squared_minimizer x d S p hS e K O hK hKO ho
  refine ⟨r,hr,?_⟩
  intro c hc y hy
  obtain ⟨μ,hμ⟩ := hm c hc y hy
  exact source868_ofReal_actual_distance_of_least x d S p e O c y μ hμ
#print axioms source868_actual_full_chart_distance
end KnotHolonomy.ContractRevision20261117.SourceForward0306
