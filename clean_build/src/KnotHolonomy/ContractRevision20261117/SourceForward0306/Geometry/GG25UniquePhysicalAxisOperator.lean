import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25NativeGaugeLipschitzAtDivisor
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
open MeasureTheory
open GG26CanonicalFibre KnotHolonomy.FullContracts20261013.ASDNormalConventions
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
variable {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)
local notation "U" => outgoingPuncture x d S p₁ (a:=a) (r:=r)




open GG21AdjointConjugation
local instance axialFrameNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance axialFrameNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
include hS hAb hPositive D20 post in
theorem actual_outgoing_axial_operator (t₀ : Model 4) (h₀ : t₀ ∈ U) :
    ∃ (u v : Model 4 → Model 4) (dat : PairedPosting x d S p₁ p₂ u v),
    (∀ t ∈ U, u t = t ∧ v t = boxTotal f t) ∧
    ∀ c : Model 4, boxFits a r c → F₁ c ∈ actualEndOpen S.completion true →
      ∃ R : ℝ, 0<R ∧ ∃ (A : C(Model 4,ActualModelEnd)) (L : NNReal),
        LipschitzWith L A ∧
        (∀ t∈Metric.ball c R, normalProjection t ≠ 0 → ∀ l, A t l = gaugeAlong x d S p₁ p₂ u v dat t l) ∧
        (∀ t∈Metric.ball c R, ∀ l, ‖A t l‖=‖l‖) ∧
        ∀ B : C(Model 4,ActualModelEnd),
          (∀ t∈Metric.ball c R, normalProjection t ≠ 0 → ∀ l, B t l = gaugeAlong x d S p₁ p₂ u v dat t l) →
          EqOn B A (Metric.ball c R) := by
  obtain ⟨u,v,dat,uv,ls⟩ := actual_outgoing_gauge_lipschitz x d S p₁ p₂ hS hAb hPositive anchor D20 f post t₀ h₀
  refine ⟨u,v,dat,uv,?_⟩; intro c hc he
  obtain ⟨R,K,hR,hK,law⟩ := ls c hc he
  let T := Metric.ball c R ∩ {t : Model 4 | normalProjection t ≠ 0}
  let J := fun t => (gaugeAlong x d S p₁ p₂ u v dat t).toLinearIsometry.toContinuousLinearMap
  let k : NNReal := ⟨K,hK⟩
  have lis : LipschitzOnWith k J T := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro y hy z hz
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (norm_nonneg _))
    intro l
    by_cases zero : l=0
    · simp [zero]
    have pos := norm_pos_iff.mpr zero
    let h := ‖l‖⁻¹ • l
    have hl : ‖h‖ ≤ 1 := by rw [show h = ‖l‖⁻¹ • l from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
    have est := law z hz.1 y hy.1 hz.2 hy.2 h hl
    have des : ‖l‖ • h = l := by change ‖l‖ • (‖l‖⁻¹ • l) = l; rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
    calc ‖(J y-J z) l‖ = ‖(J y-J z) (‖l‖ • h)‖ := congrArg (fun w => ‖(J y-J z) w‖) des.symm
         _ = ‖l‖ * ‖(J y-J z) h‖ := by rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
         _ ≤ (↑k * ‖y-z‖) * ‖l‖ := (mul_le_mul_of_nonneg_left est pos.le).trans_eq (mul_comm _ _)
  obtain ⟨g,lg,jg⟩ := lis.extend_finite_dimension
  let A : C(Model 4,ActualModelEnd) := ⟨g,lg.continuous⟩
  have reg (t) (ht : t∈T) (l : AdjointModel) : A t l = gaugeAlong x d S p₁ p₂ u v dat t l := congrArg (fun M : ActualModelEnd => M l) (jg ht).symm
  have den : Metric.ball c R ⊆ closure T := actualNormalComplement_dense.open_subset_closure_inter Metric.isOpen_ball
  refine ⟨R,hR,A,_,lg,fun t h n l => reg t ⟨h,n⟩ l,?_,?_⟩
  · intro t ht l
    have eq : EqOn (fun z => ‖A z l‖) (fun _ => ‖l‖) T := fun z hz => (congrArg norm (reg z hz l)).trans ((gaugeAlong x d S p₁ p₂ u v dat z).norm_map l)
    exact eq.closure ((A.continuous.clm_apply continuous_const).norm) continuous_const (den ht)
  · intro B eq
    have same : EqOn B A T := by
      intro t ht; apply ContinuousLinearMap.ext; intro l
      exact (eq t ht.1 ht.2 l).trans (reg t ht l).symm
    exact (same.closure B.continuous A.continuous).mono den
#print axioms actual_outgoing_axial_operator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
