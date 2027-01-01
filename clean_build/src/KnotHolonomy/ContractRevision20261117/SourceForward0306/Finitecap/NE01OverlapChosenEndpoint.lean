import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01OverlapResidence
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas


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
local instance : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance : CompactSpace X := (actualGP02 x d n S).compact
local instance : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)








open GC03 GC04 Filter
open scoped Topology

private theorem ne01_trimmedTime_scaled {T t : ℝ} (hT : 0 < T)
    (ht : t ∈ Ioo (-(3/2:ℝ)) (3/2:ℝ)) : (T/2)*t ∈ Icc (-T) T := by
  have h0 : 0 ≤ T/2 := (half_pos hT).le
  have h1 : (-2:ℝ) ≤ t := by linarith [ht.1]
  have h2 : t ≤ (2:ℝ) := by linarith [ht.2]
  constructor
  · calc
      -T = (T/2)*(-2) := by ring
      _ ≤ (T/2)*t := mul_le_mul_of_nonneg_left h1 h0
  · calc
      (T/2)*t ≤ (T/2)*2 := mul_le_mul_of_nonneg_left h2 h0
      _ = T := by ring

/-- No extra agreement, velocity bound, metric certificate or trajectory
residence premise. Same true chart ODE data and one original physical
normal input in the two original frames. -/
theorem actualNormalExpTwoChartSmallEndpoints
    (i j : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hi : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (hj : y ∈ (positiveFrameCover x d n S hn D7 P).source j)
    (K I O K' I' O' : Set (Coord 4))
    (A : GC03Data (actualNormalExpMetricCoeff x d n S g i.1.val) K I O)
    (B : GC03Data (actualNormalExpMetricCoeff x d n S g j.1.val) K' I' O')
    (A4 : GC04Data A) (B4 : GC04Data B)
    (ho : IsOpen O) (ho' : IsOpen O')
    (hka : actualNormalExpChartBase x d n S hn D7 P i y ∈ K)
    (hkb : actualNormalExpChartBase x d n S hn D7 P j y ∈ K')
    (hoa : actualNormalExpChartBase x d n S hn D7 P i y ∈ O)
    (hob : actualNormalExpChartBase x d n S hn D7 P j y ∈ O') :
    let C := positiveFrameCover x d n S hn D7 P
    let e := actualNormalExpChartEncoding
    let pa := actualNormalExpChartBase x d n S hn D7 P i y
    let pb := actualNormalExpChartBase x d n S hn D7 P j y
    let La := actualNormalExpChartVelocity x d n S hn D7 P g D5 i y
    let Lb := actualNormalExpChartVelocity x d n S hn D7 P g D5 j y
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : V2, ‖w‖ < δ →
      (extChartAt (M := X) I4 i.1.val).symm (e (normalizedExp A pa (A.time/2) (La w))) =
        (extChartAt (M := X) I4 j.1.val).symm
          (e (normalizedExp B pb (B.time/2) (Lb (C.frame j y ((C.frame i y).symm w))))) := by
  intro C e pa pb La Lb
  obtain ⟨δ,hδ,stay⟩ := actualNormalExpTwoChartSmallTrajectoryResidence x d n S hn D7 P g D5
    i j y hi hj K I O K' I' O' A B A4 B4 ho ho' hka hkb hoa hob
  refine ⟨δ,hδ,?_⟩
  intro w hw
  let v := (C.frame i y).symm w
  let wa := La w
  let wb := Lb (C.frame j y v)
  let za := (pa,(A.time/2)⁻¹ • wa)
  let zb := (pb,(B.time/2)⁻¹ • wb)
  let YA := reparam (A.time/2) (A.flow za)
  let YB := reparam (B.time/2) (B.flow zb)
  let a : X := i.1.val
  let b : X := j.1.val
  let F := actualNormalExpOverlapChange x d n S a b
  obtain ⟨hz,hwz,hstay,_⟩ := stay w hw
  have hza : za ∈ Metric.thickening A.radius (phaseZero K) := hz
  have hzb : zb ∈ Metric.thickening B.radius (phaseZero K') := hwz
  have hA : YA 0 = (pa,wa) := by
    have hT : A.time/2 ≠ 0 := (half_pos A.time_pos).ne'
    unfold YA reparam
    rw [mul_zero,A.initial za hza]
    change (pa,(A.time/2) • ((A.time/2)⁻¹ • wa)) = (pa,wa)
    rw [smul_smul,mul_inv_cancel₀ hT,one_smul]
  have hB : YB 0 = (pb,wb) := by
    have hT : B.time/2 ≠ 0 := (half_pos B.time_pos).ne'
    unfold YB reparam
    rw [mul_zero,B.initial zb hzb]
    change (pb,(B.time/2) • ((B.time/2)⁻¹ • wb)) = (pb,wb)
    rw [smul_smul,mul_inv_cancel₀ hT,one_smul]
  have h0 : tangentChange F (YA 0) = YB 0 := by
    rw [hA,hB]
    have hp := actualNormalExpOverlapInitialPhase x d n S hn D7 P g D5 i j y hi hj v
    change tangentChange F (pa,La (C.frame i y v)) = (pb,wb) at hp
    have eqw : C.frame i y v = w := (C.frame i y).apply_symm_apply w
    rw [eqw] at hp
    exact hp
  let J := Ioo (-(3/2:ℝ)) (3/2:ℝ)
  have hJ : J ⊆ actualNormalExpResidenceTimes := fun t ht => ⟨ht.1.le,ht.2.le⟩
  have t0 : (0:ℝ) ∈ J := by norm_num [J]
  have t1 : (1:ℝ) ∈ J := by norm_num [J]
  have stayA (t : ℝ) (ht : t ∈ J) :
      (YA t).1 ∈ actualNormalExpResidenceDomain x d n S a b O' :=
    hstay t (hJ ht)
  have same : EqOn (fun t => tangentChange F (YA t)) YB J :=
    B.unique_in_chart t0 _ _ h0
      (fun t ht => (stayA t ht).2)
      (fun t ht => tangent_change_ode
        (actualNormalExpMetricOverlap x d n S g a b (YA t).1 (stayA t ht).1)
        (reparam_equation _ _ _ _ (A.equation za hza _ (ne01_trimmedTime_scaled A.time_pos ht))))
      (fun t ht => reparam_equation _ _ _ _ (B.equation zb hzb _ (ne01_trimmedTime_scaled B.time_pos ht)))
  have hEq := congrArg Prod.fst (same t1)
  have hEA : (YA 1).1 = normalizedExp A pa (A.time/2) wa := by
    simp [YA,reparam,normalizedExp,za]
  have hEB : (YB 1).1 = normalizedExp B pb (B.time/2) wb := by
    simp [YB,reparam,normalizedExp,zb]
  change F (YA 1).1 = (YB 1).1 at hEq
  change (extChartAt (M := X) I4 a).symm (e (normalizedExp A pa (A.time/2) wa)) =
    (extChartAt (M := X) I4 b).symm (e (normalizedExp B pb (B.time/2) wb))
  rw [←hEA,←hEB]
  let α := extChartAt (M := X) I4 a
  let β := extChartAt (M := X) I4 b
  have hb : α.symm (e (YA 1).1) ∈ β.source := (stayA 1 t1).1.2
  calc
    α.symm (e (YA 1).1) = β.symm (β (α.symm (e (YA 1).1))) := (β.left_inv hb).symm
    _ = β.symm (e (F (YA 1).1)) := by
      change β.symm (β (α.symm (e (YA 1).1))) =
        β.symm (e (e.symm (β (α.symm (e (YA 1).1)))))
      rw [ContinuousLinearEquiv.apply_symm_apply]
    _ = β.symm (e (YB 1).1) := by rw [hEq]

/-- Complete original chart target in the fixed CP011 encoding. -/
def actualNormalExpNativeChartTarget (a : X) : Set (Coord 4) :=
  actualNormalExpChartEncoding ⁻¹' (extChartAt (M := X) I4 a).target

theorem actualNormalExpNativeChartTarget_open (a : X) :
    IsOpen (actualNormalExpNativeChartTarget x d n S a) :=
  (isOpen_extChartAt_target (I := I4) a).preimage actualNormalExpChartEncoding.continuous

/-- Choose the actual GC03 solution on the one-point compact base in the
given original chart, with no free extra metric or ODE existence data. -/
def actualNormalExpChosenDataAt (a : X) (p : Coord 4)
    (hp : p ∈ actualNormalExpNativeChartTarget x d n S a) :
    let U := actualNormalExpNativeChartTarget x d n S a
    GC03Data (actualNormalExpMetricCoeff x d n S g a) {p} U U := by
  intro U
  have hU : IsOpen U := actualNormalExpNativeChartTarget_open x d n S a
  have hsub : ({p} : Set (Coord 4)) ⊆ U := singleton_subset_iff.mpr hp
  exact buildGC03 _ _ _ _ isCompact_singleton hsub hU (subset_refl _) hU
    (fun i j q hq => (actualNormalExpMetricCoeff_contDiffAt x d n S g a q hq i j).contDiffWithinAt)
    (fun q hq => actualNormalExpMetricCoeff_posDef x d n S g a q hq)

theorem actualNormalExpChosenGC04At (a : X) (p : Coord 4)
    (hp : p ∈ actualNormalExpNativeChartTarget x d n S a) :
    GC04Data (actualNormalExpChosenDataAt x d n S g a p hp) := by
  have hU := actualNormalExpNativeChartTarget_open x d n S a
  have hsub : ({p} : Set (Coord 4)) ⊆ actualNormalExpNativeChartTarget x d n S a :=
    singleton_subset_iff.mpr hp
  exact GC04.buildGC04 _ hsub hU (subset_refl _)
    (fun q hq i j => actualNormalExpMetricCoeff_contDiffAt x d n S g a q hq i j)
    (fun q hq => (actualNormalExpMetricCoeff_posDef x d n S g a q hq).det_pos.ne')

/-- Fully chosen genuine original local endpoint agreement at one fixed y
in two actual positive patches. No ODE existence, residence, or metric
agreement hypothesis is required at that point. -/
theorem actualNormalExpTwoChartChosenEndpoints
    (i j : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hi : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (hj : y ∈ (positiveFrameCover x d n S hn D7 P).source j) :
    let C := positiveFrameCover x d n S hn D7 P
    let e := actualNormalExpChartEncoding
    let a : X := i.1.val
    let b : X := j.1.val
    let pa := actualNormalExpChartBase x d n S hn D7 P i y
    let pb := actualNormalExpChartBase x d n S hn D7 P j y
    let Ua := actualNormalExpNativeChartTarget x d n S a
    let Ub := actualNormalExpNativeChartTarget x d n S b
    let La := actualNormalExpChartVelocity x d n S hn D7 P g D5 i y
    let Lb := actualNormalExpChartVelocity x d n S hn D7 P g D5 j y
    ∃ (ha : pa ∈ Ua) (hb : pb ∈ Ub),
      let A := actualNormalExpChosenDataAt x d n S g a pa ha
      let B := actualNormalExpChosenDataAt x d n S g b pb hb
      ∃ δ : ℝ, 0 < δ ∧ ∀ w : V2, ‖w‖ < δ →
        (extChartAt (M := X) I4 a).symm (e (normalizedExp A pa (A.time/2) (La w))) =
          (extChartAt (M := X) I4 b).symm
            (e (normalizedExp B pb (B.time/2) (Lb (C.frame j y ((C.frame i y).symm w))))) := by
  intro C e a b pa pb Ua Ub La Lb
  have hsource (k : C.Index) (hk : y ∈ C.source k) :
      y.val ∈ (extChartAt (M := X) I4 k.1.val).source := by
    have hz := (actualFrameCover x d n S hn D7 P).signedSource_subset
      (actualNormalForm x d n S hn D7 P) k.1 k.2 hk
    rw [extChartAt_source]
    change y.val ∈ (chartAt V4 k.1.val).source
    have h := hz.1.2
    change y.val ∈ (chartAt V4 k.1.val).source at h
    exact h
  have ha : pa ∈ Ua := by
    change e (e.symm (extChartAt (M := X) I4 a y.val)) ∈ (extChartAt (M := X) I4 a).target
    rw [e.apply_symm_apply]
    exact (extChartAt (M := X) I4 a).map_source (hsource i hi)
  have hb : pb ∈ Ub := by
    change e (e.symm (extChartAt (M := X) I4 b y.val)) ∈ (extChartAt (M := X) I4 b).target
    rw [e.apply_symm_apply]
    exact (extChartAt (M := X) I4 b).map_source (hsource j hj)
  let A := actualNormalExpChosenDataAt x d n S g a pa ha
  let B := actualNormalExpChosenDataAt x d n S g b pb hb
  refine ⟨ha,hb,?_⟩
  exact actualNormalExpTwoChartSmallEndpoints x d n S hn D7 P g D5 i j y hi hj
    {pa} Ua Ua {pb} Ub Ub A B
    (actualNormalExpChosenGC04At x d n S g a pa ha)
    (actualNormalExpChosenGC04At x d n S g b pb hb)
    (actualNormalExpNativeChartTarget_open x d n S a)
    (actualNormalExpNativeChartTarget_open x d n S b)
    (mem_singleton pa) (mem_singleton pb) ha hb

#print axioms actualNormalExpTwoChartSmallEndpoints
#print axioms actualNormalExpChosenDataAt
#print axioms actualNormalExpChosenGC04At
#print axioms actualNormalExpTwoChartChosenEndpoints
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
