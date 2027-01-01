import OriginalOutgoingRelativeCompactTube
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapNativeTubeDiffeomorph

def outgoingNormalStays (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : CapSurface x) (n : ℕ)
    (U : Set (CapFilledCarrier x d n)) (q : CapSmoothFullDomain x d p) (w : E2) : Prop :=
  (q.2.val+w∈Metric.ball (0:E2) (capLocalNativeRadius x d)) ∧
    ∀ h : q.2.val+w∈Metric.ball (0:E2) (capLocalNativeRadius x d),
      capFullChartMap x d n p (q.1,⟨q.2.val+w,h⟩)∈U

theorem originalOutgoingRelativeFamilyTube
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : CapSurface x) (n : ℕ) (hn : 0<n)
    {J : Type*} (q : J → ℝ → CapSmoothFullDomain x d p) (a b : CapSmoothFullDomain x d p)
    (K : Set (CapSmoothFullDomain x d p)) (hK : IsCompact K)
    (qa : a∈K) (qb : b∈K) (qK : ∀ i t,q i t∈K)
    (U : Set (CapFilledCarrier x d n)) (hU : IsOpen U)
    (inside : ∀ q∈K,capFullChartMap x d n p q∈U) :
    ∃ R : ℝ,0<R ∧ ∀ w : E2,‖w‖<R →
      (∀ i t,outgoingNormalStays x d p n U (q i t) w) ∧
      (∀ t,outgoingNormalStays x d p n U a (Real.smoothTransition t • w)) ∧
      (∀ t,outgoingNormalStays x d p n U b (Real.smoothTransition t • w)) := by
  obtain ⟨R,hR,bd⟩ := originalOutgoingRelativeCompactTube x d p n hn K hK U hU inside
  refine ⟨R,hR,?_⟩
  intro w hw
  have sm (t : ℝ) : ‖Real.smoothTransition t • w‖<R := by
    calc
      ‖Real.smoothTransition t • w‖ = Real.smoothTransition t * ‖w‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
      _ ≤ 1*‖w‖ := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (norm_nonneg _)
      _ < R := by simpa only [one_mul] using hw
  exact ⟨fun i t=>bd w hw _ (qK i t),fun t=>bd _ (sm t) a qa,fun t=>bd _ (sm t) b qb⟩

theorem originalOutgoingFiniteCutoff_relativeTube
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : CapSurface x) (n : ℕ) (hn : 0<n)
    {J : Type*} [Finite J] (q : J → ℝ → CapSmoothFullDomain x d p)
    (s t : ℝ) (hq : ∀ i,ContinuousOn (q i) (Icc s t))
    (ρ : ℝ → ℝ) (hρ : ∀ r,ρ r∈Icc s t) (a b : CapSmoothFullDomain x d p)
    (U : Set (CapFilledCarrier x d n)) (hU : IsOpen U)
    (aU : capFullChartMap x d n p a∈U) (bU : capFullChartMap x d n p b∈U)
    (qU : ∀ i,∀ r∈Icc s t,capFullChartMap x d n p (q i r)∈U) :
    ∃ R : ℝ,0<R ∧ ∀ w : E2,‖w‖<R →
      (∀ i r,outgoingNormalStays x d p n U (q i (ρ r)) w) ∧
      (∀ r,outgoingNormalStays x d p n U a (Real.smoothTransition r • w)) ∧
      (∀ r,outgoingNormalStays x d p n U b (Real.smoothTransition r • w)) := by
  let K : Set (CapSmoothFullDomain x d p) := insert a (insert b (⋃ i,q i '' Icc s t))
  have hk : IsCompact K := ((isCompact_iUnion fun i=>isCompact_Icc.image_of_continuousOn (hq i)).insert b).insert a
  apply originalOutgoingRelativeFamilyTube x d p n hn (fun i r=>q i (ρ r)) a b K hk (Or.inl rfl) (Or.inr (Or.inl rfl))
  · intro i r
    exact Or.inr (Or.inr (mem_iUnion.mpr ⟨i,ρ r,hρ r,rfl⟩))
  · exact hU
  · intro z hz
    rcases hz with rfl | hz
    · exact aU
    rcases hz with rfl | hz
    · exact bU
    obtain ⟨i,r,hr,rfl⟩ := mem_iUnion.mp hz
    exact qU i r hr
#print axioms originalOutgoingRelativeFamilyTube
#print axioms originalOutgoingFiniteCutoff_relativeTube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
