import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01CompactSeedAgreement


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01

open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031062
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
open Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031065 GP031061
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
variable (D7 : GG07Data x d n S hn)
local instance cp030JointAlias1 : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance cp030JointAlias2 : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance cp030JointAlias3 : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance cp030JointAlias4 : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance cp030JointAlias5 : CompactSpace X := (actualGP02 x d n S).compact
local instance cp030JointAlias6 : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)
















open GC03 GC04 Filter
open scoped Topology

/-- Original physical squared length on the actual GP04 quotient:
evaluate the original GC02 auxiliary metric on the canonical orthogonal
section of the actual normal projection. No frame is in the definition. -/
def actualNormalPhysicalSq (y : Sigma) (q : physicalNormalFiber x d n S y) : ℝ :=
  let z := actualOrthogonalRepresentative x d n S hn D7 P g D5 y q
  actualMetricAt x d n S g y z z

theorem actualNormalPhysicalSq_pos (y : Sigma) (q : physicalNormalFiber x d n S y)
    (hq : q ≠ 0) : 0 < actualNormalPhysicalSq x d n S hn D7 P g D5 y q := by
  let L := actualOrthogonalRepresentative x d n S hn D7 P g D5 y
  have hz : L q ≠ 0 := by
    intro h
    have he := actualOrthogonalRepresentative_section x d n S hn D7 P g D5 y q
    change physicalNormalProjection x d n S y (L q) = q at he
    rw [h,map_zero] at he
    exact hq he.symm
  unfold actualNormalPhysicalSq
  apply (actualAuxiliaryMetric x d n S g).metric_pos y.val
  exact hz

theorem actualNormalPhysicalSq_smul (y : Sigma) (a : ℝ) (q : physicalNormalFiber x d n S y) :
    actualNormalPhysicalSq x d n S hn D7 P g D5 y (a • q) =
      a^2 * actualNormalPhysicalSq x d n S hn D7 P g D5 y q := by
  simp only [actualNormalPhysicalSq,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,RingHom.id_apply]
  ring

theorem actualNormalPhysicalSq_zero (y : Sigma) :
    actualNormalPhysicalSq x d n S hn D7 P g D5 y 0 = 0 := by
  simp [actualNormalPhysicalSq]

/-- Continuous raw expression of the frame-free squared norm on the
literal original positive chart, by the exact GC02 metric readback. -/
theorem actualNormalPhysicalSq_positiveChart_continuousOn
    (i : (positiveFrameCover x d n S hn D7 P).Index) :
    let C := positiveFrameCover x d n S hn D7 P
    ContinuousOn
      (fun p : Sigma × V2 => actualNormalPhysicalSq x d n S hn D7 P g D5 p.1 ((C.frame i p.1).symm p.2))
      (C.source i ×ˢ (univ : Set V2)) := by
  intro C
  let U := C.source i ×ˢ (univ : Set V2)
  let m : Sigma × V2 → V4 := fun p =>
    actualAmbientChange x d n S i.1 p.1
      (actualOrthogonalRepresentative x d n S hn D7 P g D5 p.1 ((C.frame i p.1).symm p.2))
  let G : Sigma × V2 → V4 →L[ℝ] V4 →L[ℝ] ℝ := fun p =>
    actualChartMetric x d n S hn D7 P g i p.1
  have hm : ContinuousOn m U :=
    (actualOrthogonalRepresentative_chart_smooth x d n S hn D7 P g D5 i).continuousOn
  have hG : ContinuousOn G U :=
    (actualChartMetric_smooth x d n S hn D7 P g i).continuousOn.comp
      continuous_fst.continuousOn (fun _ hp => hp.1)
  have h : ContinuousOn (fun p => G p (m p) (m p)) U := (hG.clm_apply hm).clm_apply hm
  refine h.congr ?_
  intro p hp
  have hi : p.1 ∈ C.source i := hp.1
  have hchart : p.1.val ∈ (chartAt V4 i.1.val).source :=
    ((actualFrameCover x d n S hn D7 P).signedSource_subset
      (actualNormalForm x d n S hn D7 P) i.1 i.2 hi).1.2
  let R := actualAmbientChange x d n S i.1 p.1
  let z := actualOrthogonalRepresentative x d n S hn D7 P g D5 p.1 ((C.frame i p.1).symm p.2)
  have hR := actualAmbientChange_invertible x d n S hn D7 P i.1 p.1 hchart
  have he := actualChartMetric_readback x d n S hn D7 P g i p.1 hi (R z) (R z)
  change G p (m p) (m p) = actualMetricAt x d n S g p.1 (R.inverse (R z)) (R.inverse (R z)) at he
  rw [hR.inverse_apply_self] at he
  exact he.symm

/-- A single positive coercivity constant for the actual physical
squared norm throughout any compact subpatch of the true signed source. -/
theorem actualNormalPhysicalSq_compactCoercivity
    (i : (positiveFrameCover x d n S hn D7 P).Index)
    (Q : Set Sigma) (hQ : IsCompact Q)
    (hQi : Q ⊆ (positiveFrameCover x d n S hn D7 P).source i) :
    let C := positiveFrameCover x d n S hn D7 P
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ Q, ∀ w : V2,
      c * ‖w‖^2 ≤ actualNormalPhysicalSq x d n S hn D7 P g D5 y ((C.frame i y).symm w) := by
  intro C
  let A : Set (Sigma × V2) := Q ×ˢ Metric.sphere (0 : V2) 1
  let F : Sigma × V2 → ℝ := fun p =>
    actualNormalPhysicalSq x d n S hn D7 P g D5 p.1 ((C.frame i p.1).symm p.2)
  have hA : IsCompact A := hQ.prod (isCompact_sphere _ _)
  have hc : ContinuousOn F A := (actualNormalPhysicalSq_positiveChart_continuousOn
    x d n S hn D7 P g D5 i).mono (fun _ hp => ⟨hQi hp.1,mem_univ _⟩)
  have hp : ∀ p ∈ A, (0 : ℝ) < F p := by
    intro p h
    have hr : ‖p.2‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using h.2
    have hw : p.2 ≠ 0 := by
      intro hz
      rw [hz,norm_zero] at hr
      exact zero_ne_one hr
    apply actualNormalPhysicalSq_pos x d n S hn D7 P g D5
    intro he
    apply hw
    exact ((C.frame i p.1).symm).injective (he.trans (map_zero _).symm)
  obtain ⟨c,hc₀,hcF⟩ := hA.exists_forall_le' hc hp
  refine ⟨c,hc₀,?_⟩
  intro y hy w
  by_cases hw : w = 0
  · simp [hw,actualNormalPhysicalSq_zero]
  let t := ‖w‖
  let u : V2 := t⁻¹ • w
  have ht : 0 < t := norm_pos_iff.mpr hw
  have hu : ‖u‖ = 1 := by
    change ‖t⁻¹ • w‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
    exact inv_mul_cancel₀ ht.ne'
  have huA : (y,u) ∈ A := ⟨hy,by simpa only [Metric.mem_sphere,dist_zero_right] using hu⟩
  have htu : t • u = w := by
    change t • (t⁻¹ • w) = w
    rw [smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
  have he := actualNormalPhysicalSq_smul x d n S hn D7 P g D5 y t ((C.frame i y).symm u)
  rw [← map_smul,htu] at he
  change F (y,w) = t^2 * F (y,u) at he
  calc
    c * ‖w‖^2 = t^2 * c := mul_comm _ _
    _ ≤ t^2 * F (y,u) := mul_le_mul_of_nonneg_left (hcF (y,u) huA) (sq_nonneg t)
    _ = F (y,w) := he.symm

/-- Exact caller that converts physical smallness into raw smallness for
every point of one whole compact CP025 inverse patch. -/
theorem actualNormalCompactSeedPhysicalSmallToRaw
    (y₀ : Sigma) (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 y₀) :
    let C := positiveFrameCover x d n S hn D7 P
    let i := v.val.frameIndex
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ y ∈ closure v.val.innerOpen,
      ∀ q : physicalNormalFiber x d n S y,
        actualNormalPhysicalSq x d n S hn D7 P g D5 y q < c * ε^2 → ‖C.frame i y q‖ < ε := by
  intro C i
  obtain ⟨c,hc,h⟩ := actualNormalPhysicalSq_compactCoercivity x d n S hn D7 P g D5 i
    (closure v.val.innerOpen) v.property.2.2.1 v.property.2.2.2.1
  refine ⟨c,hc,?_⟩
  intro ε hε y hy q hq
  let w := C.frame i y q
  have he := h y hy w
  change c * ‖w‖^2 ≤ actualNormalPhysicalSq x d n S hn D7 P g D5 y ((C.frame i y).symm w) at he
  rw [show (C.frame i y).symm w = q from (C.frame i y).symm_apply_apply q] at he
  by_contra hnot
  have hle : ε ≤ ‖w‖ := le_of_not_gt hnot
  have hsq : ε^2 ≤ ‖w‖^2 := by
    simpa only [pow_two] using mul_le_mul hle hle hε.le (norm_nonneg w)
  exact (not_le_of_gt hq) ((mul_le_mul_of_nonneg_left hsq hc.le).trans he)

#print axioms actualNormalPhysicalSq_pos
#print axioms actualNormalPhysicalSq_smul
#print axioms actualNormalPhysicalSq_zero
#print axioms actualNormalPhysicalSq_positiveChart_continuousOn
#print axioms actualNormalPhysicalSq_compactCoercivity
#print axioms actualNormalCompactSeedPhysicalSmallToRaw
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
