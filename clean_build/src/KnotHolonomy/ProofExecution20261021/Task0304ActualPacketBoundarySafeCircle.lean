import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.NhdsSet
import Mathlib.Topology.ContinuousOn
import Mathlib.Data.Set.Piecewise
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Homotopy.Lifting
import KnotHolonomy.ProofExecution20261021.Task0304ActualPacketSmoothPolarCircle
import KnotHolonomy.ProofExecution20261021.Task0304ExteriorCircleRealLift
import KnotHolonomy.ProofExecution20261021.Task0304ActualPacketInwardNormalPage
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.TietzeExtension
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
import Batteries.Tactic.OpenPrivate

/-!
SOURCE ONLY: actual original-packet boundary-safe smooth circle producer.
The M414 producer is selected ONCE. Its entire registered 23971-byte conclusion
is retained; inward and exterior-safe constructions use those SAME witnesses.
M420's actual private inward argument, M427's actual given-initial-lift HLP and
M428's compact bad-set radius proof are embedded in this consumer, not assumed
as new desired providers. No standalone fragment/kernel credit is inferred.
No regular-value/fibre, W, Gauss or core-completion result is asserted.
Draft generation is authorized before registration; native/printer/probe is not.
-/
noncomputable section

run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS AFTER_IMPORTS {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function CategoryTheory AlgebraicTopology unitInterval Module InnerProductSpace
open scoped Manifold ContDiff _root_.Topology InnerProductSpace RealInnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualPacketBoundarySafeCircle

open KnotHolonomy.Unknotting
open KnotHolonomy.Geometry
open SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open Task0304BallSafeDependentPacket
open Task0304BallSafeNormalTransitions
open Task0304ActualGeometricPathAvoidance
open Task0304ActualLocalMeridianFunctional
open Task0304ActualProductBallMeridianIso
open Task0304ActualWholeOverlapRelativeAgreement
open Task0304ActualGlobalMeridianFunctional
open Task0304ActualGlobalMeridianMonodromy
open Task0304ActualConvexMeridianCocycle
open Task0304ActualCechPartitionCircle
open Task0304ActualCircleCharacterRealization
open Task0304ActualPacketCircleMeridianMap
open Task0304ActualSameCirclePatchLog
open Task0304ActualCutoffCircleHomotopy
open Task0304ActualPacketNormalPlanes
open Task0304ActualNormalTotalSpace
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Handoff20261011.IntegralHurewiczBackward
open KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
open Task0304BallSafePositiveNormalCircle
open KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint
open KnotHolonomy.Unknotting.SphereChart
open Task0304ActualSmoothNormalProjector

open scoped BigOperators
open Task0304ActualPacketSmoothNormalFrame

open Task0304ActualPacketCoherentPolarComparison
open Task0304ActualPacketPolarCircleGerm


open private
  actual_radial_mem_normal_at_unit_contact
  normalPhase
  normalPhase_mem
  normalPhase_norm
  phase_coordinates
  normalPhase_inner_from_phase
  normalPhase_inward_of_actual_phase
  normalPhase_contMDiff
  actual_packet_compact_embedding_bound
  real_tietze_then_smooth_approx_eighth
  compact_uniform_inward_page_radius
  actual_exterior_lift_inward_page
  from KnotHolonomy.ProofExecution20261021.Task0304ActualPacketInwardNormalPage



run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS CTX_READY {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P01_actual_addcircle_homotopy_real_lift_fixed_on {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem actual_addcircle_homotopy_real_lift_fixed_on
    (X : Type u) [TopologicalSpace X]
    (f g : C(X, AddCircle (1 : ℝ)))
    (H : ContinuousMap.Homotopy f g)
    (L0 : C(X, ℝ))
    (hL0 : ∀ x : X, (L0 x : AddCircle (1 : ℝ)) = f x)
    (S : Set X)
    (hFixed : ∀ (t : I) (x : X), x ∈ S → H (t,x) = f x) :
    ∃ L : C(I × X, ℝ),
      (∀ tx : I × X, (L tx : AddCircle (1 : ℝ)) = H tx) ∧
      (∀ x : X, L (0,x) = L0 x) ∧
      ∃ L1 : C(X, ℝ),
        (∀ x : X, L1 x = L (1,x)) ∧
        (∀ x : X, (L1 x : AddCircle (1 : ℝ)) = g x) ∧
        ∀ (t : I) (x : X), x ∈ S → L (t,x) = L0 x := by
  let cov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)
  let base : C(I × X, AddCircle (1 : ℝ)) := H.toContinuousMap
  have hBase0 (x : X) : base (0,x) = (L0 x : AddCircle (1 : ℝ)) :=
    (H.apply_zero x).trans (hL0 x).symm
  let L : C(I × X, ℝ) := cov.liftHomotopy base L0 hBase0
  have hLift (tx : I × X) : (L tx : AddCircle (1 : ℝ)) = H tx :=
    congr_fun (cov.liftHomotopy_lifts base L0 hBase0) tx
  have hStart (x : X) : L (0,x) = L0 x :=
    cov.liftHomotopy_zero base L0 hBase0 x
  let atOne : C(X, I × X) :=
    (ContinuousMap.const X (1 : I)).prodMk (ContinuousMap.id X)
  let L1 : C(X, ℝ) := L.comp atOne
  have hEnd (x : X) : (L1 x : AddCircle (1 : ℝ)) = g x :=
    (hLift (1,x)).trans (H.apply_one x)
  have hRelative (t : I) (x : X) (hx : x ∈ S) : L (t,x) = L0 x := by
    let ell : I → ℝ := fun s => L (s,x)
    have hEll : Continuous ell :=
      L.continuous.comp
        (show Continuous (fun s : I => (s,x)) from
          continuous_id.prodMk continuous_const)
    have hComp : ∀ s s' : I,
        (ell s : AddCircle (1 : ℝ)) = (ell s' : AddCircle (1 : ℝ)) := by
      intro s s'
      calc
        (ell s : AddCircle (1 : ℝ)) = H (s,x) := hLift (s,x)
        _ = f x := hFixed s x hx
        _ = H (s',x) := (hFixed s' x hx).symm
        _ = (ell s' : AddCircle (1 : ℝ)) := (hLift (s',x)).symm
    have hConst : ell t = ell (0 : I) :=
      cov.const_of_comp hEll hComp t (0 : I)
    exact hConst.trans (hStart x)
  exact ⟨L,hLift,hStart,L1,(fun _ => rfl),hEnd,hRelative⟩


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P02_actual_circle_homotopy_real_lift_fixed_on {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem actual_circle_homotopy_real_lift_fixed_on
    (X : Type u) [TopologicalSpace X]
    (f g : C(X, Circle))
    (H : ContinuousMap.Homotopy f g)
    (L0 : C(X, ℝ))
    (hL0 : ∀ x : X,
      AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
        (L0 x : AddCircle (1 : ℝ)) = f x)
    (S : Set X)
    (hFixed : ∀ (t : I) (x : X), x ∈ S → H (t,x) = f x) :
    ∃ L : C(I × X, ℝ),
      (∀ tx : I × X,
        AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
          (L tx : AddCircle (1 : ℝ)) = H tx) ∧
      (∀ x : X, L (0,x) = L0 x) ∧
      ∃ L1 : C(X, ℝ),
        (∀ x : X, L1 x = L (1,x)) ∧
        (∀ x : X,
          AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
            (L1 x : AddCircle (1 : ℝ)) = g x) ∧
        ∀ (t : I) (x : X), x ∈ S → L (t,x) = L0 x := by
  let hCircle : AddCircle (1 : ℝ) ≃ₜ Circle :=
    AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
  let downCircle : C(Circle, AddCircle (1 : ℝ)) :=
    ⟨hCircle.symm,hCircle.symm.continuous⟩
  let fA : C(X, AddCircle (1 : ℝ)) := downCircle.comp f
  let gA : C(X, AddCircle (1 : ℝ)) := downCircle.comp g
  let HA : ContinuousMap.Homotopy fA gA :=
    { toContinuousMap := downCircle.comp H.toContinuousMap
      map_zero_left := fun x => congrArg hCircle.symm (H.apply_zero x)
      map_one_left := fun x => congrArg hCircle.symm (H.apply_one x) }
  have hL0A (x : X) : (L0 x : AddCircle (1 : ℝ)) = fA x := by
    calc
      (L0 x : AddCircle (1 : ℝ)) =
          hCircle.symm (hCircle (L0 x : AddCircle (1 : ℝ))) :=
        (hCircle.symm_apply_apply _).symm
      _ = hCircle.symm (f x) := congrArg hCircle.symm (hL0 x)
  have hFixedA (t : I) (x : X) (hx : x ∈ S) : HA (t,x) = fA x :=
    congrArg hCircle.symm (hFixed t x hx)
  obtain ⟨L,hLiftA,hStart,L1,hEndLiteral,hEndA,hRelative⟩ :=
    actual_addcircle_homotopy_real_lift_fixed_on X fA gA HA L0 hL0A S hFixedA
  have hLift (tx : I × X) : hCircle (L tx : AddCircle (1 : ℝ)) = H tx := by
    calc
      hCircle (L tx : AddCircle (1 : ℝ)) = hCircle (HA tx) :=
        congrArg hCircle (hLiftA tx)
      _ = H tx := hCircle.apply_symm_apply (H tx)
  have hEnd (x : X) : hCircle (L1 x : AddCircle (1 : ℝ)) = g x := by
    calc
      hCircle (L1 x : AddCircle (1 : ℝ)) = hCircle (gA x) :=
        congrArg hCircle (hEndA x)
      _ = g x := hCircle.apply_symm_apply (g x)
  exact ⟨L,hLift,hStart,L1,hEndLiteral,hEnd,hRelative⟩



run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P03_compact_uniform_exterior_cap_radius {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem compact_uniform_exterior_cap_radius
    {Y : Type u} [TopologicalSpace Y] [CompactSpace Y]
    (a b : C(Y, ℝ))
    (ha : ∀ y : Y, 0 ≤ a y) (hb : ∀ y : Y, b y ≤ 1)
    (U : Set Y) (hU : IsOpen U)
    (hContactHemisphere : ∀ y : Y, a y = 0 → 0 ≤ b y → y ∈ U) :
    ∃ rho : ℝ, 0 < rho ∧
      ∀ y : Y, ∀ r : ℝ, 0 < r → r < rho →
        a y ≤ 2 * r * b y + r ^ 2 → y ∈ U := by
  classical
  let q : Y → ℝ := fun y => max (a y) (-b y)
  have hq : Continuous q := a.continuous.max b.continuous.neg
  have hq_pos (y : Y) (hy : y ∈ Uᶜ) : 0 < q y := by
    by_cases hap : 0 < a y
    · exact lt_of_lt_of_le hap (le_max_left _ _)
    · have haz : a y = 0 := le_antisymm (le_of_not_gt hap) (ha y)
      have hbn : b y < 0 := by
        by_contra h
        exact hy (hContactHemisphere y haz (le_of_not_gt h))
      exact lt_of_lt_of_le (neg_pos.mpr hbn) (le_max_right _ _)
  obtain ⟨m, hm, hm_all⟩ := hU.isClosed_compl.isCompact.exists_forall_le'
    hq.continuousOn hq_pos
  refine ⟨min 1 (m / 4), lt_min zero_lt_one (by linarith), ?_⟩
  intro y r hr hrr hExterior
  by_contra hy
  have hm_q : m ≤ max (a y) (-b y) := hm_all y hy
  have hr_one : r < 1 := lt_of_lt_of_le hrr (min_le_left _ _)
  have hr_m : r < m / 4 := lt_of_lt_of_le hrr (min_le_right _ _)
  rcases le_max_iff.mp hm_q with hgap | hin
  · have h1 : 0 ≤ r * (1 - r) := mul_nonneg hr.le (by linarith)
    have h2 : 0 ≤ r * (1 - b y) := mul_nonneg hr.le (by linarith [hb y])
    nlinarith
  · have h1 : 0 < r * (2 * m - r) := mul_pos hr (by linarith)
    have h2 : 0 ≤ r * (-b y - m) := mul_nonneg hr.le (by linarith)
    nlinarith [ha y]



run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P04_physicalComplement {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private abbrev physicalComplement (K : Set SphereChart.E4) :=
  {x : SphereChart.E4 // x ∉ K}


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P05_physicalClosedExterior {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private abbrev physicalClosedExterior (K : Set SphereChart.E4) :=
  {x : physicalComplement K // 1 ≤ ‖x.val‖}


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P06_actual_closed_exterior_lift {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

/-- Extend the GIVEN exterior lift by an explicit radial collar homotopy.
No simple-connectedness, local-connectedness or nonempty provider is assumed. -/
private theorem actual_closed_exterior_lift
    (K : Set SphereChart.E4) (hK : ∀ x ∈ K, ‖x‖ ≤ 1)
    (Gpolar : C(ULift.{u} (physicalComplement K),AddCircle (1 : ℝ)))
    (outIncl : C(ULift.{u} {x : SphereChart.E4 // 1 < ‖x‖},
      ULift.{u} (physicalComplement K)))
    (hIncl : ∀ x, (outIncl x).down.val = x.down.val)
    (L : C(ULift.{u} {x : SphereChart.E4 // 1 < ‖x‖},ℝ))
    (hL : ∀ x, (L x : AddCircle (1 : ℝ)) = Gpolar (outIncl x)) :
    ∃ Lbar : C(physicalClosedExterior K,ℝ),
      (∀ x, (Lbar x : AddCircle (1 : ℝ)) = Gpolar (ULift.up x.val)) ∧
      ∀ x : physicalClosedExterior K,
        ∀ y : ULift.{u} {x : SphereChart.E4 // 1 < ‖x‖},
          (outIncl y).down = x.val → Lbar x = L y := by
  classical
  let j : I × physicalClosedExterior K → SphereChart.E4 := fun tx =>
    ((‖tx.2.val.val‖ + 1 - (tx.1 : ℝ)) / ‖tx.2.val.val‖) • tx.2.val.val
  have hRadius (tx : I × physicalClosedExterior K) :
      ‖j tx‖ = ‖tx.2.val.val‖ + 1 - (tx.1 : ℝ) := by
    have hr : 0 < ‖tx.2.val.val‖ := lt_of_lt_of_le zero_lt_one tx.2.property
    have hn : 0 < ‖tx.2.val.val‖ + 1 - (tx.1 : ℝ) := by
      linarith [tx.1.property.2]
    dsimp [j]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hn hr)]
    field_simp [ne_of_gt hr]
  have hJcontinuous : Continuous j := by
    have hc : Continuous (fun tx : I × physicalClosedExterior K => tx.2.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    exact ((hc.norm.add continuous_const).sub
      (continuous_subtype_val.comp continuous_fst)).div hc.norm
        (fun tx => ne_of_gt (lt_of_lt_of_le zero_lt_one tx.2.property)) |>.smul hc
  have hJone (x : physicalClosedExterior K) : j (1,x) = x.val.val := by
    dsimp [j]
    have hnum : ‖x.val.val‖ + 1 - (1 : ℝ) = ‖x.val.val‖ := by ring
    rw [hnum,div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one x.property)),one_smul]
  have hOff (tx : I × physicalClosedExterior K) : j tx ∉ K := by
    by_cases ht : (tx.1 : ℝ) = 1
    · have htx : tx.1 = (1 : I) := Subtype.ext ht
      change j (tx.1, tx.2) ∉ K
      rw [htx,hJone]
      exact tx.2.val.property
    · have htlt : (tx.1 : ℝ) < 1 := lt_of_le_of_ne tx.1.property.2 ht
      have he : 1 < ‖j tx‖ := by rw [hRadius]; linarith [tx.2.property]
      exact fun hx => (not_le_of_gt he) (hK _ hx)
  let jO : C(I × physicalClosedExterior K,physicalComplement K) :=
    ⟨fun tx => ⟨j tx,hOff tx⟩,hJcontinuous.subtype_mk hOff⟩
  have hStartOutside (x : physicalClosedExterior K) : 1 < ‖j (0,x)‖ := by
    rw [hRadius]
    change 1 < ‖x.val.val‖ + 1 - (0 : ℝ)
    linarith [x.property]
  let outStart : C(physicalClosedExterior K,
      ULift.{u} {x : SphereChart.E4 // 1 < ‖x‖}) :=
    { toFun := fun x => ULift.up ⟨j (0,x),hStartOutside x⟩
      continuous_toFun := continuous_uliftUp.comp
        ((hJcontinuous.comp (continuous_const.prodMk continuous_id)).subtype_mk hStartOutside) }
  let liftStart : C(physicalClosedExterior K,ℝ) := L.comp outStart
  let upO : C(physicalComplement K,ULift.{u} (physicalComplement K)) :=
    ⟨ULift.up,continuous_uliftUp⟩
  let base : C(I × physicalClosedExterior K,AddCircle (1 : ℝ)) :=
    Gpolar.comp (upO.comp jO)
  let atZero : C(physicalClosedExterior K,I × physicalClosedExterior K) :=
    (ContinuousMap.const _ (0 : I)).prodMk (ContinuousMap.id _)
  let f : C(physicalClosedExterior K,AddCircle (1 : ℝ)) := base.comp atZero
  let g : C(physicalClosedExterior K,AddCircle (1 : ℝ)) :=
    Gpolar.comp (upO.comp ⟨Subtype.val,continuous_subtype_val⟩)
  let H : ContinuousMap.Homotopy f g :=
    { toContinuousMap := base
      map_zero_left := fun _ => rfl
      map_one_left := by
        intro x
        apply congrArg Gpolar
        apply ULift.ext
        exact Subtype.ext (hJone x) }
  have hStart (x : physicalClosedExterior K) : (liftStart x : AddCircle (1 : ℝ)) = f x := by
    calc
      (liftStart x : AddCircle (1 : ℝ)) = Gpolar (outIncl (outStart x)) := hL _
      _ = f x := by
        apply congrArg Gpolar
        apply ULift.ext
        apply Subtype.ext
        exact hIncl (outStart x)
  obtain ⟨liftH,hLiftH,hInitial,Lbar,hLbarLiteral,hLbar,hRelative⟩ :=
    actual_addcircle_homotopy_real_lift_fixed_on (physicalClosedExterior K) f g H liftStart
      hStart ∅ (fun _ _ hx => hx.elim)
  refine ⟨Lbar,hLbar,?_⟩
  intro x y hxy
  have hPhysical : y.down.val = x.val.val :=
    (hIncl y).symm.trans (congrArg Subtype.val hxy)
  have hxStrict : 1 < ‖x.val.val‖ := by
    rw [← hPhysical]
    exact y.down.property
  have hAllStrict (t : I) : 1 < ‖j (t,x)‖ := by
    rw [hRadius]
    linarith [t.property.2]
  let explicit : C(I,ℝ) := L.comp
    { toFun := fun t => ULift.up ⟨j (t,x),hAllStrict t⟩
      continuous_toFun := continuous_uliftUp.comp
        ((hJcontinuous.comp (continuous_id.prodMk continuous_const)).subtype_mk hAllStrict) }
  have hExplicit (t : I) : (explicit t : AddCircle (1 : ℝ)) = H (t,x) := by
    calc
      (explicit t : AddCircle (1 : ℝ)) =
          Gpolar (outIncl (ULift.up ⟨j (t,x),hAllStrict t⟩)) := hL _
      _ = H (t,x) := by
        apply congrArg Gpolar
        apply ULift.ext
        apply Subtype.ext
        exact hIncl _
  have hPaths : (fun t : I => liftH (t,x)) = explicit :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
      (liftH.continuous.comp (continuous_id.prodMk continuous_const)) explicit.continuous
      (funext fun t => (hLiftH (t,x)).trans (hExplicit t).symm)
      (0 : I) (hInitial x)
  calc
    Lbar x = liftH (1,x) := hLbarLiteral x
    _ = explicit 1 := congr_fun hPaths 1
    _ = L y := by
      apply congrArg L
      apply ULift.ext
      apply Subtype.ext
      exact (hJone x).trans hPhysical.symm


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P07_actualUnitNormalAnchor {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

/-- The literal radius-R anchor, with the inherited subtype topology. -/
private def actualUnitNormalAnchor
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (hi : Continuous i) (R : ℝ) :
    C(unitNormalTotalSpace X i,SphereChart.E4) :=
  { toFun := fun v => i v.val.1 + R • v.val.2
    continuous_toFun := by
      have hbase : Continuous (fun v : unitNormalTotalSpace X i => i v.val.1) :=
        hi.comp (continuous_fst.comp continuous_subtype_val)
      have hscale : Continuous (fun _ : unitNormalTotalSpace X i => (R : ℝ)) := continuous_const
      have hvector : Continuous (fun v : unitNormalTotalSpace X i => v.val.2) :=
        continuous_snd.comp continuous_subtype_val
      exact (hbase.add (hscale.smul hvector)).congr (fun _ => rfl) }


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P08_actual_small_exterior_anchor_strip {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

/-- Instantiate the compact bad-set lemma with the ACTUAL normal anchor.
The private hemisphere premise is proved from SAME L/frame data, not supplied
as a new original hypothesis. The conclusion retains the actual real strip. -/
private theorem actual_small_exterior_anchor_strip
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (hi : Continuous i)
    [CompactSpace (unitNormalTotalSpace X i)]
    (hInside : ∀ p : X, ‖i p‖ ≤ 1)
    (R : ℝ) (L : C(ULift.{u} {x : SphereChart.E4 // 1 < ‖x‖},ℝ))
    (angle : C(X,ℝ))
    (hHemisphere : ∀ v : unitNormalTotalSpace X i,
      ‖i v.val.1‖ = 1 → 0 ≤ ⟪i v.val.1,v.val.2⟫_ℝ →
      ∃ hv : 1 < ‖actualUnitNormalAnchor X i hi R v‖,
        -(7 / 8 : ℝ) < L (ULift.up ⟨actualUnitNormalAnchor X i hi R v,hv⟩) - angle v.val.1 ∧
        L (ULift.up ⟨actualUnitNormalAnchor X i hi R v,hv⟩) - angle v.val.1 < -(1 / 8 : ℝ)) :
    ∃ rhoCap : ℝ, 0 < rhoCap ∧
      ∀ v : unitNormalTotalSpace X i, ∀ r : ℝ, 0 < r → r < rhoCap →
        1 ≤ ‖i v.val.1 + r • v.val.2‖ →
        ∃ hv : 1 < ‖actualUnitNormalAnchor X i hi R v‖,
          -(15 / 16 : ℝ) < L (ULift.up ⟨actualUnitNormalAnchor X i hi R v,hv⟩) - angle v.val.1 ∧
          L (ULift.up ⟨actualUnitNormalAnchor X i hi R v,hv⟩) - angle v.val.1 < -(1 / 16 : ℝ) := by
  classical
  let Y := unitNormalTotalSpace X i
  let anchor := actualUnitNormalAnchor X i hi R
  let anchorOutside : Set Y := {v | 1 < ‖anchor v‖}
  have hOutsideOpen : IsOpen anchorOutside :=
    isOpen_lt continuous_const anchor.continuous.norm
  let anchorPoint : C(anchorOutside,ULift.{u} {x : SphereChart.E4 // 1 < ‖x‖}) :=
    { toFun := fun v => ULift.up ⟨anchor v.val,v.property⟩
      continuous_toFun := continuous_uliftUp.comp
        ((anchor.continuous.comp continuous_subtype_val).subtype_mk (fun v => v.property)) }
  let anchorBase : C(anchorOutside,X) :=
    ⟨fun v => v.val.val.1,continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  let anchorPhase : C(anchorOutside,ℝ) := L.comp anchorPoint - angle.comp anchorBase
  let Good : Set Y := (Subtype.val : anchorOutside → Y) ''
    (anchorPhase ⁻¹' Set.Ioo (-(15 / 16 : ℝ)) (-(1 / 16 : ℝ)))
  have hGoodOpen : IsOpen Good :=
    hOutsideOpen.isOpenMap_subtype_val _ (isOpen_Ioo.preimage anchorPhase.continuous)
  let a0 : C(Y,ℝ) :=
    ⟨fun v => 1 - ‖i v.val.1‖ ^ 2,
      continuous_const.sub ((hi.comp (continuous_fst.comp continuous_subtype_val)).norm.pow 2)⟩
  let b0 : C(Y,ℝ) :=
    ⟨fun v => ⟪i v.val.1,v.val.2⟫_ℝ,
      (hi.comp (continuous_fst.comp continuous_subtype_val)).inner
        (continuous_snd.comp continuous_subtype_val)⟩
  have ha0 (v : Y) : 0 ≤ a0 v := by
    dsimp [a0]
    nlinarith [norm_nonneg (i v.val.1),hInside v.val.1]
  have hb0 (v : Y) : b0 v ≤ 1 :=
    (real_inner_le_norm (i v.val.1) v.val.2).trans
      (by simpa only [v.property.2,mul_one] using hInside v.val.1)
  have hGoodHemisphere (v : Y) (ha : a0 v = 0) (hb : 0 ≤ b0 v) : v ∈ Good := by
    have hc : ‖i v.val.1‖ = 1 := by
      dsimp [a0] at ha
      nlinarith [norm_nonneg (i v.val.1),hInside v.val.1]
    obtain ⟨hv,hlo,hhi⟩ := hHemisphere v hc hb
    refine ⟨⟨v,hv⟩,?_,rfl⟩
    change -(15 / 16 : ℝ) < L _ - angle _ ∧ L _ - angle _ < -(1 / 16 : ℝ)
    dsimp only [anchorPoint,anchorBase,anchor,ContinuousMap.coe_mk] 
    constructor <;> linarith
  obtain ⟨rhoCap,hRhoCap,hGood⟩ :=
    compact_uniform_exterior_cap_radius a0 b0 ha0 hb0 Good hGoodOpen hGoodHemisphere
  refine ⟨rhoCap,hRhoCap,?_⟩
  intro v r hr hrr hExterior
  have hExpansion : ‖i v.val.1 + r • v.val.2‖ ^ 2 =
      ‖i v.val.1‖ ^ 2 + 2 * r * b0 v + r ^ 2 := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos hr,v.property.2]
    dsimp [b0]
    ring
  have hInequality : a0 v ≤ 2 * r * b0 v + r ^ 2 := by
    dsimp [a0]
    nlinarith [norm_nonneg (i v.val.1 + r • v.val.2)]
  obtain ⟨v0,hv0,hEq⟩ := hGood v r hr hrr hInequality
  rcases v0 with ⟨v0,hvOut⟩
  change v0 = v at hEq
  subst v0
  exact ⟨hvOut,hv0⟩


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P09_actual_closed_exterior_normal_ray_constant {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

/-- The SAME real lift is constant along an actual outward normal segment,
including a possible norm=1 start point. -/
private theorem actual_closed_exterior_normal_ray_constant
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (hInside : ∀ p : X, ‖i p‖ ≤ 1)
    (K : Set SphereChart.E4) (epsilonTube : ℝ)
    (Ejoint : C((Set.Ioo (0 : ℝ) epsilonTube) × unitNormalTotalSpace X i,
      ULift.{u} (physicalComplement K)))
    (hFormula : ∀ rv, (Ejoint rv).down.val = i rv.2.val.1 + rv.1.val • rv.2.val.2)
    (Gpolar : C(ULift.{u} (physicalComplement K),AddCircle (1 : ℝ)))
    (phi : C(unitNormalTotalSpace X i,AddCircle (1 : ℝ)))
    (R : Set.Ioo (0 : ℝ) epsilonTube)
    (hPolar : ∀ rv, (rv.1 : ℝ) ≤ R → Gpolar (Ejoint rv) = phi rv.2)
    (Lbar : C(physicalClosedExterior K,ℝ))
    (hLbar : ∀ x, (Lbar x : AddCircle (1 : ℝ)) = Gpolar (ULift.up x.val))
    (r : Set.Ioo (0 : ℝ) epsilonTube) (hrR : (r : ℝ) ≤ R)
    (v : unitNormalTotalSpace X i)
    (x0 x1 : physicalClosedExterior K)
    (hx0 : x0.val = (Ejoint (r,v)).down)
    (hx1 : x1.val = (Ejoint (R,v)).down) : Lbar x0 = Lbar x1 := by
  have hrad_mem (t : I) :
      (1 - (t : ℝ)) * (r : ℝ) + (t : ℝ) * (R : ℝ) ∈
        Set.Ioo (0 : ℝ) epsilonTube := by
    have hge := mul_nonneg t.property.1 (sub_nonneg.mpr hrR)
    have hle := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hrR)
    constructor
    · nlinarith [r.property.1,hge]
    · nlinarith [R.property.2,hle]
  let rad : C(I,Set.Ioo (0 : ℝ) epsilonTube) :=
    { toFun := fun t => ⟨(1 - (t : ℝ)) * r + (t : ℝ) * R,hrad_mem t⟩
      continuous_toFun :=
        ((continuous_const.sub continuous_subtype_val).mul continuous_const |>.add
          (continuous_subtype_val.mul continuous_const)).subtype_mk hrad_mem }
  have hRadZero : rad 0 = r := by apply Subtype.ext; simp [rad]
  have hRadOne : rad 1 = R := by apply Subtype.ext; simp [rad]
  have hRadBounds (t : I) : (r : ℝ) ≤ rad t ∧ (rad t : ℝ) ≤ R := by
    change (r : ℝ) ≤ (1 - (t : ℝ)) * r + (t : ℝ) * R ∧
      (1 - (t : ℝ)) * r + (t : ℝ) * R ≤ R
    constructor <;> nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr hrR),
      mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hrR)]
  let b : ℝ := ⟪i v.val.1,v.val.2⟫_ℝ
  have hExpansion (s : ℝ) (hs : 0 < s) :
      ‖i v.val.1 + s • v.val.2‖ ^ 2 = ‖i v.val.1‖ ^ 2 + 2 * s * b + s ^ 2 := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos hs,v.property.2]
    dsimp [b]
    ring
  have hStartExterior : 1 ≤ ‖i v.val.1 + (r : ℝ) • v.val.2‖ := by
    rw [← hFormula (r,v),← hx0]
    exact x0.property
  have hb : -(r.val / 2) ≤ b := by
    have he := hExpansion r r.property.1
    have hi := hInside v.val.1
    have hn := norm_nonneg (i v.val.1)
    by_contra h
    have hp : 2 * r.val * (b + r.val / 2) < 0 :=
      mul_neg_of_pos_of_neg (by linarith [r.property.1]) (by linarith)
    nlinarith [norm_nonneg (i v.val.1 + (r : ℝ) • v.val.2)]
  have hPathExterior (t : I) : 1 ≤ ‖(Ejoint (rad t,v)).down.val‖ := by
    rw [hFormula]
    have hProd : 0 ≤ ((rad t : ℝ) - r) * (2 * b + (rad t : ℝ) + r) :=
      mul_nonneg (sub_nonneg.mpr (hRadBounds t).1) (by linarith [r.property.1,(hRadBounds t).1])
    have h0 := hExpansion r r.property.1
    have h1 := hExpansion (rad t) (rad t).property.1
    nlinarith [norm_nonneg (i v.val.1 + (rad t : ℝ) • v.val.2)]
  let ray : C(I,physicalClosedExterior K) :=
    { toFun := fun t => ⟨(Ejoint (rad t,v)).down,hPathExterior t⟩
      continuous_toFun :=
        (continuous_uliftDown.comp (Ejoint.continuous.comp
          (rad.continuous.prodMk continuous_const))).subtype_mk hPathExterior }
  have hRay0 : ray 0 = x0 := by
    apply Subtype.ext
    change (Ejoint (rad 0,v)).down = x0.val
    rw [hRadZero]
    exact hx0.symm
  have hRay1 : ray 1 = x1 := by
    apply Subtype.ext
    change (Ejoint (rad 1,v)).down = x1.val
    rw [hRadOne]
    exact hx1.symm
  let ell : C(I,ℝ) := Lbar.comp ray
  have hcover : IsCoveringMap (fun z : ℝ => (z : AddCircle (1 : ℝ))) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)
  have hproj : ∀ t t' : I,
      (ell t : AddCircle (1 : ℝ)) = (ell t' : AddCircle (1 : ℝ)) := by
    intro t t'
    change (Lbar (ray t) : AddCircle (1 : ℝ)) =
      (Lbar (ray t') : AddCircle (1 : ℝ))
    rw [hLbar,hLbar]
    change Gpolar (Ejoint (rad t,v)) = Gpolar (Ejoint (rad t',v))
    exact (hPolar (rad t,v) (hRadBounds t).2).trans
      (hPolar (rad t',v) (hRadBounds t').2).symm
  have hConst : ell (0 : I) = ell (1 : I) :=
    hcover.const_of_comp (A := I) (g := fun t : I => ell t)
      ell.continuous hproj (0 : I) (1 : I)
  change Lbar (ray (0 : I)) = Lbar (ray (1 : I)) at hConst
  simpa only [hRay0,hRay1] using hConst


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P10_exists_square_cutoff {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem exists_square_cutoff {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ χ : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧
      (∀ u, u ≤ r ^ 2 → χ u = 1) ∧
      (∀ u, R ^ 2 ≤ u → χ u = 0) := by
  have hd : 0 < R ^ 2 - r ^ 2 := by
    calc
      0 < (R - r) * (R + r) :=
        mul_pos (sub_pos.mpr hrR) (by linarith)
      _ = R ^ 2 - r ^ 2 := by ring
  let χ : ℝ → ℝ :=
    fun u => Real.smoothTransition ((R ^ 2 - u) / (R ^ 2 - r ^ 2))
  refine ⟨χ, ?_, ?_, ?_⟩
  · exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      ((contDiff_const.sub contDiff_id).div_const (R ^ 2 - r ^ 2))
  · intro u hu
    change Real.smoothTransition ((R ^ 2 - u) / (R ^ 2 - r ^ 2)) = 1
    apply Real.smoothTransition.one_of_one_le
    exact (one_le_div hd).2 (by linarith)
  · intro u hu
    change Real.smoothTransition ((R ^ 2 - u) / (R ^ 2 - r ^ 2)) = 0
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hd.le

section Coordinates
variable {E : Type u} [NormedAddCommGroup E]


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P11_coordinateCarrier {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private def coordinateCarrier (U : TopologicalSpace.Opens E) (nu : U → E)
    (r : ℝ) : Set E :=
  (Subtype.val : U → E) '' {y : U | ‖nu y‖ ≤ r}


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P12_coordinateNeighborhood {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private def coordinateNeighborhood (U : TopologicalSpace.Opens E) (nu : U → E)
    (r : ℝ) : Set E :=
  (Subtype.val : U → E) '' {y : U | ‖nu y‖ < r}


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P13_compact_lift_to_open {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem compact_lift_to_open (U : TopologicalSpace.Opens E) (C : Set E)
    (hC : IsCompact C) (hCU : C ⊆ (U : Set E)) :
    IsCompact {y : U | (y : E) ∈ C} := by
  have hRange : C ⊆ Set.range (Subtype.val : U → E) := by
    intro x hx
    exact ⟨⟨x, hCU hx⟩, rfl⟩
  exact Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hC hRange


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P14_coordinateCarrier_mem {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem coordinateCarrier_mem (U : TopologicalSpace.Opens E) (nu : U → E)
    (r : ℝ) (y : U) :
    (y : E) ∈ coordinateCarrier U nu r ↔ ‖nu y‖ ≤ r := by
  constructor
  · rintro ⟨z, hz, hzy⟩
    have h : z = y := Subtype.ext hzy
    change ‖nu z‖ ≤ r at hz
    simpa only [h] using hz
  · intro hy
    exact ⟨y, hy, rfl⟩


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P15_coordinateCarrier_compact {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

/-- Smaller carriers are closed sublevels INSIDE the actual compact lifted carrier. -/
private theorem coordinateCarrier_compact (U : TopologicalSpace.Opens E) (nu : U → E)
    (hnu : Continuous nu) (C : Set E) (hC : IsCompact C) (hCU : C ⊆ (U : Set E))
    (R : ℝ) (hCr : ∀ y : U, (y : E) ∈ C ↔ ‖nu y‖ ≤ R)
    (r : ℝ) (hrR : r ≤ R) :
    IsCompact (coordinateCarrier U nu r) ∧
      IsClosed (coordinateCarrier U nu r) ∧
      coordinateCarrier U nu r ⊆ (U : Set E) := by
  have hK : IsCompact {y : U | (y : E) ∈ C} := compact_lift_to_open U C hC hCU
  have hsub : {y : U | ‖nu y‖ ≤ r} ⊆ {y : U | (y : E) ∈ C} := by
    intro y hy
    exact (hCr y).2 (le_trans hy hrR)
  have hsmall : IsCompact {y : U | ‖nu y‖ ≤ r} :=
    IsCompact.of_isClosed_subset hK (isClosed_le hnu.norm continuous_const) hsub
  have hambient : IsCompact (coordinateCarrier U nu r) :=
    hsmall.image continuous_subtype_val
  refine ⟨hambient, hambient.isClosed, ?_⟩
  rintro x ⟨y, hy, rfl⟩
  exact y.property


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P16_coordinateNeighborhood_open {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem coordinateNeighborhood_open (U : TopologicalSpace.Opens E)
    (nu : U → E) (hnu : Continuous nu) (r : ℝ) :
    IsOpen (coordinateNeighborhood U nu r) :=
  U.isOpen.isOpenMap_subtype_val _ (isOpen_lt hnu.norm continuous_const)


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P17_relative_carrier_neighborhood {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

/-- Only relative closedness is asserted after puncturing; no compactness of S is claimed. -/
private theorem relative_carrier_neighborhood (U O : TopologicalSpace.Opens E)
    (nu : U → E) (hnu : Continuous nu) (r R : ℝ) (hrR : r < R)
    (hclosed : IsClosed (coordinateCarrier U nu r)) :
    let S : Set O := {x | (x : E) ∈ coordinateCarrier U nu r}
    let N : Set O := {x | (x : E) ∈ coordinateNeighborhood U nu R}
    IsClosed S ∧ IsOpen N ∧ S ⊆ N ∧ N ∈ 𝓝ˢ S := by
  dsimp only
  have hN : IsOpen {x : O | (x : E) ∈ coordinateNeighborhood U nu R} :=
    (coordinateNeighborhood_open U nu hnu R).preimage continuous_subtype_val
  have hSN : {x : O | (x : E) ∈ coordinateCarrier U nu r} ⊆
      {x : O | (x : E) ∈ coordinateNeighborhood U nu R} := by
    intro x hx
    rcases hx with ⟨y, hy, hyx⟩
    exact ⟨y, lt_of_le_of_lt hy hrR, hyx⟩
  exact ⟨hclosed.preimage continuous_subtype_val, hN, hSN, hN.mem_nhdsSet.mpr hSN⟩

end Coordinates

section Gauge
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
variable {H : Type*} [TopologicalSpace H]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
variable {model : ModelWithCorners ℝ EM H}


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P18_exists_actual_tube_gauge {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

/-- Actual-coordinate input, scalar cutoff construction, compact support, and smooth zero extension. -/
private theorem exists_actual_tube_gauge
    (U : TopologicalSpace.Opens E) (pi : U → X) (nu : U → E)
    (hpi : ContMDiff 𝓘(ℝ, E) model ∞ pi)
    (hnu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ nu)
    (a : X → ℝ) (ha : ContMDiff model 𝓘(ℝ) ∞ a)
    (C : Set E) (hC : IsCompact C) (hCU : C ⊆ (U : Set E))
    (r R : ℝ) (hr : 0 < r) (hrR : r < R)
    (hCr : ∀ y : U, (y : E) ∈ C ↔ ‖nu y‖ ≤ R) :
    ∃ gauge : E → ℝ,
      ContDiff ℝ ∞ gauge ∧
      HasCompactSupport gauge ∧ tsupport gauge ⊆ C ∧
      (∀ y : U, ‖nu y‖ ≤ r → gauge (y : E) = a (pi y)) ∧
      (∀ y : U, R ≤ ‖nu y‖ → gauge (y : E) = 0) ∧
      (∀ x : E, x ∉ C → gauge x = 0) := by
  classical
  obtain ⟨chi, hchi, hchiOne, hchiZero⟩ := exists_square_cutoff hr hrR
  let f : U → ℝ := fun y => chi (‖nu y‖ ^ 2) * a (pi y)
  have hsq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y : U => ‖nu y‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp_contMDiff hnu
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f := by
    apply ContMDiff.congr ((hchi.comp_contMDiff hsq).mul (ha.comp hpi))
    intro y
    rfl
  have hR : 0 < R := lt_trans hr hrR
  have hfZero : ∀ y : U, R ≤ ‖nu y‖ → f y = 0 := by
    intro y hy
    have hsqR : R ^ 2 ≤ ‖nu y‖ ^ 2 :=
      (sq_le_sq₀ hR.le (norm_nonneg (nu y))).2 hy
    dsimp only [f]
    rw [hchiZero _ hsqR, zero_mul]
  have hfOutside : ∀ y : U, (y : E) ∉ C → f y = 0 := by
    intro y hy
    have hlt : R < ‖nu y‖ := lt_of_not_ge (fun hn => hy ((hCr y).2 hn))
    exact hfZero y hlt.le
  have hKU : IsCompact {y : U | (y : E) ∈ C} := compact_lift_to_open U C hC hCU
  have hfSupport : HasCompactSupport f :=
    HasCompactSupport.intro hKU (fun y hy => hfOutside y hy)
  let gauge : E → ℝ := (Subtype.val : U → E).extend f 0
  have hOn : ∀ y : U, gauge (y : E) = f y :=
    fun y => Subtype.val_injective.extend_apply f 0 y
  have hGaugeM : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ gauge :=
    ContMDiff.extend_zero hfSupport hf
  have hGauge : ContDiff ℝ ∞ gauge := hGaugeM.contDiff
  have hOutside : ∀ x : E, x ∉ C → gauge x = 0 := by
    intro x hx
    by_cases hxU : x ∈ (U : Set E)
    · have hz : gauge x = f ⟨x, hxU⟩ := hOn ⟨x, hxU⟩
      exact hz.trans (hfOutside ⟨x, hxU⟩ hx)
    · have hn : ¬∃ y : U, (y : E) = x := by
        rintro ⟨y, rfl⟩
        exact hxU y.property
      exact Function.extend_apply' (f := (Subtype.val : U → E))
        f (fun _ : E => (0 : ℝ)) x hn
  have hSupport : HasCompactSupport gauge := HasCompactSupport.intro hC hOutside
  have hts : tsupport gauge ⊆ C := by
    apply closure_minimal _ hC.isClosed
    intro x hx
    by_contra hxC
    exact hx (hOutside x hxC)
  refine ⟨gauge, hGauge, hSupport, hts, ?_, ?_, hOutside⟩
  · intro y hy
    rw [hOn]
    have hsqSmall : ‖nu y‖ ^ 2 ≤ r ^ 2 :=
      (sq_le_sq₀ (norm_nonneg (nu y)) hr.le).2 hy
    dsimp only [f]
    rw [hchiOne _ hsqSmall, one_mul]
  · intro y hy
    exact (hOn y).trans (hfZero y hy)

end Gauge


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P19_boundaryRealClamp {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private def boundaryRealClamp (x : ℝ) : ℝ := max (-(31 / 32 : ℝ)) (min (-(1 / 32 : ℝ)) x)


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P20_boundaryRealClamp_continuous {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem boundaryRealClamp_continuous : Continuous boundaryRealClamp := by
  exact continuous_const.max (continuous_const.min continuous_id)


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P21_boundaryRealClamp_bounds {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem boundaryRealClamp_bounds (x : ℝ) :
    -(31 / 32 : ℝ) ≤ boundaryRealClamp x ∧
      boundaryRealClamp x ≤ -(1 / 32 : ℝ) := by
  unfold boundaryRealClamp
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P22_boundaryRealClamp_eq_of_strip {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem boundaryRealClamp_eq_of_strip (x : ℝ)
    (hlo : -(15 / 16 : ℝ) ≤ x) (hhi : x ≤ -(1 / 16 : ℝ)) :
    boundaryRealClamp x = x := by
  have hleft : -(31 / 32 : ℝ) ≤ x := by linarith
  have hright : x ≤ -(1 / 32 : ℝ) := by linarith
  simp only [boundaryRealClamp, min_eq_right hright, max_eq_right hleft]


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P23_paste_clamped_real_correction {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem paste_clamped_real_correction
    {M : Type u} [TopologicalSpace M] [NormalSpace M]
    (Eclosed Szero : Set M) (hE : IsClosed Eclosed) (hSzero : IsClosed Szero)
    (ell : C(Eclosed, ℝ))
    (hstrip : ∀ x : Eclosed, x.val ∈ Szero →
      -(15 / 16 : ℝ) ≤ ell x ∧ ell x ≤ -(1 / 16 : ℝ)) :
    ∃ d : C(M, ℝ),
      (∀ x : Eclosed, d x.val = boundaryRealClamp (ell x) - ell x) ∧
      ∀ x ∈ Szero, d x = 0 := by
  classical
  obtain ⟨ellbar, hrestrict⟩ := ContinuousMap.exists_restrict_eq hE ell
  have hellbar : ∀ x : Eclosed, ellbar x.val = ell x := by
    intro x
    exact congrArg (fun g : C(Eclosed, ℝ) => g x) hrestrict
  let q0 : M → ℝ := fun x => boundaryRealClamp (ellbar x) - ellbar x
  have hq0 : Continuous q0 :=
    (boundaryRealClamp_continuous.comp ellbar.continuous).sub ellbar.continuous
  let q : M → ℝ := Eclosed.piecewise q0 (fun _ => 0)
  have hqE : ∀ x ∈ Eclosed, q x = q0 x := by
    intro x hx
    exact Set.piecewise_eq_of_mem Eclosed q0 (fun _ : M => (0 : ℝ)) hx
  have hqS : ∀ x ∈ Szero, q x = 0 := by
    intro x hxS
    by_cases hxE : x ∈ Eclosed
    · have hstripx := hstrip (⟨x, hxE⟩ : Eclosed) hxS
      have hfix : boundaryRealClamp (ellbar x) = ellbar x := by
        rw [hellbar (⟨x, hxE⟩ : Eclosed)]
        exact boundaryRealClamp_eq_of_strip _ hstripx.1 hstripx.2
      rw [hqE x hxE]
      exact sub_eq_zero.mpr hfix
    · exact Set.piecewise_eq_of_notMem Eclosed q0 (fun _ : M => (0 : ℝ)) hxE
  have hqContE : ContinuousOn q Eclosed :=
    hq0.continuousOn.congr (fun x hx => hqE x hx)
  have hqContS : ContinuousOn q Szero :=
    (continuousOn_const : ContinuousOn (fun _ : M => (0 : ℝ)) Szero).congr
      (fun x hx => hqS x hx)
  have hqContUnion : ContinuousOn q (Eclosed ∪ Szero) :=
    hqContE.union_of_isClosed hqContS hE hSzero
  let qUnion : C({x : M // x ∈ Eclosed ∪ Szero}, ℝ) :=
    ⟨fun x => q x.val, hqContUnion.domRestrict⟩
  obtain ⟨d, hdrestrict⟩ :=
    ContinuousMap.exists_restrict_eq (hE.union hSzero) qUnion
  refine ⟨d, ?_, ?_⟩
  · intro x
    have hdx : d x.val = q x.val := by
      exact congrArg
        (fun g : C({x : M // x ∈ Eclosed ∪ Szero}, ℝ) => g ⟨x.val, Or.inl x.property⟩)
        hdrestrict
    calc
      d x.val = q x.val := hdx
      _ = q0 x.val := hqE x.val x.property
      _ = boundaryRealClamp (ell x) - ell x := by
        change boundaryRealClamp (ellbar x.val) - ellbar x.val =
          boundaryRealClamp (ell x) - ell x
        rw [hellbar x]
  · intro x hx
    have hdx : d x = q x := by
      exact congrArg
        (fun g : C({x : M // x ∈ Eclosed ∪ Szero}, ℝ) => g ⟨x, Or.inr hx⟩)
        hdrestrict
    exact hdx.trans (hqS x hx)


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P24_real_relative_boundary_correction {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem real_relative_boundary_correction
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {H : Type*} [TopologicalSpace H]
    (model : ModelWithCorners ℝ F H) (M : Type u)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold model ∞ M]
    [NormalSpace M] [T2Space M] [SigmaCompactSpace M]
    (Eclosed Szero Sprotect Nzero : Set M)
    (hE : IsClosed Eclosed) (hSzero : IsClosed Szero)
    (hSprotect : IsClosed Sprotect) (hNzero : IsOpen Nzero)
    (hProtectN : Sprotect ⊆ Nzero) (hNzeroS : Nzero ⊆ Szero)
    (ell : C(Eclosed, ℝ))
    (hstrip : ∀ x : Eclosed, x.val ∈ Szero →
      -(15 / 16 : ℝ) ≤ ell x ∧ ell x ≤ -(1 / 16 : ℝ)) :
    ∃ d : C(M, ℝ),
      (∀ x : Eclosed, d x.val = boundaryRealClamp (ell x) - ell x) ∧
      (∀ x ∈ Szero, d x = 0) ∧
      ∃ dSmooth : M → ℝ,
        ContMDiff model 𝓘(ℝ) ∞ dSmooth ∧
        (∀ x ∈ Sprotect, dSmooth x = 0) ∧
        (∀ x : M, |dSmooth x - d x| < (1 : ℝ) / 64) ∧
        ∀ x : Eclosed,
          -(63 / 64 : ℝ) < ell x + dSmooth x.val ∧
            ell x + dSmooth x.val < -(1 / 64 : ℝ) := by
  obtain ⟨d, hdE, hdS⟩ :=
    paste_clamped_real_correction Eclosed Szero hE hSzero ell hstrip
  have hdZeroN : ∀ x ∈ Nzero, d x = 0 :=
    fun x hx => hdS x (hNzeroS hx)
  have hdSmoothN : ContMDiffOn model 𝓘(ℝ) ∞ (fun x : M => d x) Nzero :=
    (contMDiffOn_const :
      ContMDiffOn model 𝓘(ℝ) ∞ (fun _ : M => (0 : ℝ)) Nzero).congr
        (fun x hx => hdZeroN x hx)
  have hNzero_nhds : Nzero ∈ 𝓝ˢ Sprotect := hNzero.mem_nhdsSet.mpr hProtectN
  obtain ⟨dInfinity, hdist, heqProtect, _hsupp⟩ :=
    d.continuous.exists_contMDiff_approx_and_eqOn model (⊤ : ℕ∞)
      (show Continuous (fun _ : M => (1 : ℝ) / 64) from continuous_const)
      (show ∀ _ : M, 0 < (1 : ℝ) / 64 from fun _ => by norm_num)
      hSprotect hNzero_nhds hdSmoothN
  have herror : ∀ x : M, |dInfinity x - d x| < (1 : ℝ) / 64 := by
    intro x
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hdist x
  refine ⟨d, hdE, hdS, (fun x => dInfinity x), dInfinity.contMDiff, ?_, herror, ?_⟩
  · intro x hx
    have heq : dInfinity x = d x := heqProtect hx
    exact heq.trans (hdZeroN x (hProtectN hx))
  · intro x
    have hclamp := boundaryRealClamp_bounds (ell x)
    have herr : -(1 / 64 : ℝ) < dInfinity x.val - d x.val ∧
        dInfinity x.val - d x.val < (1 : ℝ) / 64 := abs_lt.mp (herror x.val)
    have hcor := hdE x
    constructor <;> linarith [hclamp.1, hclamp.2, herr.1, herr.2, hcor]




run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P25_actual_tube_point_coordinates {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

/-- Actual H inverse coordinates at every literal normal offset in its radius. -/
private theorem actual_tube_point_coordinates
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (epsilonTube : ℝ)
    (U : TopologicalSpace.Opens SphereChart.E4)
    (H : {z : normalTotalSpace X i // ‖z.val.2‖ < epsilonTube} ≃ₜ U)
    (hForward : ∀ z, (H z).val = i z.val.val.1 + z.val.val.2)
    (p : X) (v : SphereChart.E4) (hv : v ∈ normalPlane X i p)
    (hn : ‖v‖ < epsilonTube) :
    ∃ y : U, y.val = i p + v ∧
      (H.symm y).val.val.1 = p ∧ (H.symm y).val.val.2 = v := by
  let z : {z : normalTotalSpace X i // ‖z.val.2‖ < epsilonTube} :=
    ⟨⟨(p,v),hv⟩,hn⟩
  refine ⟨H z,hForward z,?_,?_⟩
  · rw [H.symm_apply_apply]
  · rw [H.symm_apply_apply]


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P26_actual_geometric_coordinate_carrier_eq {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

/-- The geometric carrier is the closed sublevel of the SAME inverse radius. -/
private theorem actual_geometric_coordinate_carrier_eq
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (epsilonTube : ℝ)
    (U : TopologicalSpace.Opens SphereChart.E4)
    (H : {z : normalTotalSpace X i // ‖z.val.2‖ < epsilonTube} ≃ₜ U)
    (hForward : ∀ z, (H z).val = i z.val.val.1 + z.val.val.2)
    (r : ℝ) (hr : r < epsilonTube) :
    (fun z : X × SphereChart.E4 => i z.1 + z.2) ''
        {z : X × SphereChart.E4 | z.2 ∈ normalPlane X i z.1 ∧ ‖z.2‖ ≤ r} =
      coordinateCarrier U (fun y => (H.symm y).val.val.2) r := by
  apply Set.Subset.antisymm
  · rintro x ⟨⟨p,v⟩,⟨hv,hn⟩,rfl⟩
    obtain ⟨y,hy,hpi,hnu⟩ :=
      actual_tube_point_coordinates X i epsilonTube U H hForward p v hv (lt_of_le_of_lt hn hr)
    refine ⟨y,?_,hy⟩
    change ‖(H.symm y).val.val.2‖ ≤ r
    rw [hnu]
    exact hn
  · rintro x ⟨y,hn,hyx⟩
    let p : X := (H.symm y).val.val.1
    let v : SphereChart.E4 := (H.symm y).val.val.2
    have hv : v ∈ normalPlane X i p := (H.symm y).val.property
    refine ⟨(p,v),⟨hv,hn⟩,?_⟩
    calc
      i p + v = (H (H.symm y)).val := (hForward (H.symm y)).symm
      _ = y.val := congrArg Subtype.val (H.apply_symm_apply y)
      _ = x := hyx


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P27_actualCirclePhase {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private def actualCirclePhase (t : ℝ) : Circle :=
  AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
    (t : AddCircle (1 : ℝ))


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P28_actualCirclePhase_zero {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem actualCirclePhase_zero : actualCirclePhase 0 = 1 := by
  simp only [actualCirclePhase,AddCircle.homeomorphCircle_apply,AddCircle.coe_zero,
    AddCircle.toCircle_zero]


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P29_actualCirclePhase_add {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem actualCirclePhase_add (s t : ℝ) :
    actualCirclePhase (s+t) = actualCirclePhase s * actualCirclePhase t := by
  simp only [actualCirclePhase,AddCircle.homeomorphCircle_apply,
    AddCircle.coe_add,AddCircle.toCircle_add]


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P30_actualCirclePhase_contMDiff {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem actualCirclePhase_contMDiff :
    ContMDiff 𝓘(ℝ) (𝓡 1) ∞ actualCirclePhase := by
  have hscale : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => 2 * Real.pi * t) :=
    contMDiff_const.mul contMDiff_id
  apply ContMDiff.congr (_root_.contMDiff_circleExp.comp hscale)
  intro t
  simp only [actualCirclePhase,Function.comp_def,AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk,div_one]


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P31_actualCirclePhase_ne_one_of_negative_sheet {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem actualCirclePhase_ne_one_of_negative_sheet (t : ℝ)
    (ht : -(63 / 64 : ℝ) < t ∧ t < -(1 / 64 : ℝ)) :
    actualCirclePhase t ≠ 1 := by
  intro h
  have hzero : (t : AddCircle (1 : ℝ)) = 0 := by
    apply (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).injective
    change actualCirclePhase t = actualCirclePhase 0
    exact h.trans actualCirclePhase_zero.symm
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero
  have hnReal : (n : ℝ) = t := by
    simpa only [zsmul_eq_mul, mul_one] using hn
  have hnLo : (-1 : ℤ) < n := by
    exact_mod_cast (show (-1 : ℝ) < (n : ℝ) by rw [hnReal]; linarith [ht.1])
  have hnHi : n < (0 : ℤ) := by
    exact_mod_cast (show (n : ℝ) < (0 : ℝ) by rw [hnReal]; linarith [ht.2])
  omega


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P32_actualH {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private def actualH : AddCircle (1 : ℝ) ≃ₜ Circle :=
  AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P33_actualH_real_re {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem actualH_real_re (x : ℝ) :
    (actualH (x : AddCircle (1 : ℝ)) : ℂ).re = Real.cos (2 * Real.pi * x) := by
  change (AddCircle.homeomorphCircle
    (show (1 : ℝ) ≠ 0 from one_ne_zero) (x : AddCircle (1 : ℝ)) : ℂ).re = _
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  simp only [div_one, Complex.exp_ofReal_mul_I_re]


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P34_actualH_real_im {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem actualH_real_im (x : ℝ) :
    (actualH (x : AddCircle (1 : ℝ)) : ℂ).im = Real.sin (2 * Real.pi * x) := by
  change (AddCircle.homeomorphCircle
    (show (1 : ℝ) ≠ 0 from one_ne_zero) (x : AddCircle (1 : ℝ)) : ℂ).im = _
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  simp only [div_one, Complex.exp_ofReal_mul_I_im]


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P35_actual_real_lifts_cos_sub {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem actual_real_lifts_cos_sub
    (A B : ℝ) (z w : Circle)
    (hA : actualH (A : AddCircle (1 : ℝ)) = z)
    (hB : actualH (B : AddCircle (1 : ℝ)) = w) :
    Real.cos (2 * Real.pi * (A - B)) =
      (z : ℂ).re * (w : ℂ).re + (z : ℂ).im * (w : ℂ).im := by
  rw [← hA, ← hB]
  simp only [actualH_real_re, actualH_real_im, mul_sub, Real.cos_sub]


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P36_compact_of_actual_circle_orbit_section {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem compact_of_actual_circle_orbit_section
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    (Ru : C(Circle × Y,Y)) (unitNu : C(X,Y)) (base : Y → X)
    (hbase : ∀ p : X, base (unitNu p) = p)
    (htrans : ∀ v w : Y, base v = base w → ∃ z : Circle, Ru (z,v) = w) :
    CompactSpace Y := by
  let F : X × Circle → Y := fun q => Ru (q.2,unitNu q.1)
  have hF : Continuous F :=
    Ru.continuous.comp
      (continuous_snd.prodMk (unitNu.continuous.comp continuous_fst))
  have hsurj : Surjective F := by
    intro v
    obtain ⟨z,hz⟩ := htrans (unitNu (base v)) v (hbase (base v))
    exact ⟨(base v,z),hz⟩
  exact Function.Surjective.compactSpace hF hsurj


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P37_compact_actual_unitNormalTotalSpace {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem compact_actual_unitNormalTotalSpace
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X] [CompactSpace X]
    (i : X → SphereChart.E4) (s : X → SphereChart.E4)
    (Ru : C(Circle × unitNormalTotalSpace X i,unitNormalTotalSpace X i))
    (unitNu : C(X,unitNormalTotalSpace X i))
    (hNu : ∀ p : X, (unitNu p).val = (p,s p))
    (htrans : ∀ v w : unitNormalTotalSpace X i,
      unitNormalProjection X i v = unitNormalProjection X i w →
        ∃! z : Circle, Ru (z,v) = w) :
    CompactSpace (unitNormalTotalSpace X i) := by
  apply compact_of_actual_circle_orbit_section Ru unitNu (unitNormalProjection X i)
  · intro p
    change (unitNu p).val.1 = p
    exact congrArg Prod.fst (hNu p)
  · intro v w h
    exact (htrans v w h).exists


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P38_real_cos_nonneg_path_upper {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem real_cos_nonneg_path_upper
    (Gamma : C(I,ℝ)) (h0 : Gamma 0 = 0)
    (hcos : ∀ t : I, 0 ≤ Real.cos (2 * Real.pi * Gamma t)) :
    Gamma 1 ≤ (1 / 4 : ℝ) := by
  by_contra hbad
  have hEnd : (1 / 4 : ℝ) < Gamma 1 := lt_of_not_ge hbad
  let c : ℝ := min (Gamma 1) (1 / 2)
  have hcLow : (1 / 4 : ℝ) < c := lt_min hEnd (by norm_num)
  have hc0 : 0 ≤ c := by
    exact le_min (by linarith) (by norm_num)
  have hcEnd : c ≤ Gamma 1 := min_le_left _ _
  have hcHalf : c ≤ (1 / 2 : ℝ) := min_le_right _ _
  have hcMem : c ∈ Icc (Gamma 0) (Gamma 1) := by
    rw [h0]
    exact ⟨hc0,hcEnd⟩
  obtain ⟨t,ht⟩ := intermediate_value_univ (0 : I) (1 : I) Gamma.continuous hcMem
  have hTwoPi : 0 < (2 : ℝ) * Real.pi := by positivity
  have hLo := mul_lt_mul_of_pos_left hcLow hTwoPi
  have hHi := mul_le_mul_of_nonneg_left hcHalf hTwoPi.le
  have hNeg : Real.cos (2 * Real.pi * c) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [hLo])
      (by nlinarith [hHi,Real.pi_pos])
  have hNonneg := hcos t
  rw [ht] at hNonneg
  linarith


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P39_real_cos_nonneg_path_branch {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem real_cos_nonneg_path_branch
    (Gamma : C(I,ℝ)) (h0 : Gamma 0 = 0)
    (hcos : ∀ t : I, 0 ≤ Real.cos (2 * Real.pi * Gamma t)) :
    -(1 / 4 : ℝ) ≤ Gamma 1 ∧ Gamma 1 ≤ (1 / 4 : ℝ) := by
  have hu := real_cos_nonneg_path_upper Gamma h0 hcos
  let Delta : C(I,ℝ) := ⟨fun t => -Gamma t,Gamma.continuous.neg⟩
  have hDelta0 : Delta 0 = 0 := by
    change -Gamma 0 = 0
    simp only [h0,neg_zero]
  have hDeltaCos (t : I) : 0 ≤ Real.cos (2 * Real.pi * Delta t) := by
    change 0 ≤ Real.cos (2 * Real.pi * (-Gamma t))
    rw [mul_neg,Real.cos_neg]
    exact hcos t
  have hl := real_cos_nonneg_path_upper Delta hDelta0 hDeltaCos
  change -Gamma 1 ≤ (1 / 4 : ℝ) at hl
  exact ⟨by linarith,hu⟩


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P40_normalized_unit_hemisphere_path {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem normalized_unit_hemisphere_path
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : Submodule ℝ E) (u v : E)
    (huN : u ∈ N) (hvN : v ∈ N)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : 0 ≤ inner ℝ u v) :
    ∃ n : C(I,E), n 0 = u ∧ n 1 = v ∧
      ∀ t : I, n t ∈ N ∧ ‖n t‖ = 1 ∧ 0 ≤ inner ℝ u (n t) := by
  let c : C(I,E) :=
    ⟨fun t => (1 - (t : ℝ)) • u + (t : ℝ) • v,
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)⟩
  have huu : inner ℝ u u = 1 := by
    simp only [real_inner_self_eq_norm_sq,hu,one_pow]
  have hvv : inner ℝ v v = 1 := by
    simp only [real_inner_self_eq_norm_sq,hv,one_pow]
  have hvu : inner ℝ v u = inner ℝ u v := real_inner_comm _ _
  have hsum (t : I) : inner ℝ (c t) (u + v) = 1 + inner ℝ u v := by
    change inner ℝ ((1 - (t : ℝ)) • u + (t : ℝ) • v) (u + v) = _
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,huu,hvv,hvu]
    ring
  have hcne (t : I) : c t ≠ 0 := by
    intro hz
    have h := hsum t
    rw [hz,inner_zero_left] at h
    linarith
  have hcmem (t : I) : c t ∈ N :=
    N.add_mem (N.smul_mem _ huN) (N.smul_mem _ hvN)
  have huc (t : I) : 0 ≤ inner ℝ u (c t) := by
    change 0 ≤ inner ℝ u ((1 - (t : ℝ)) • u + (t : ℝ) • v)
    simp only [inner_add_right,real_inner_smul_right,huu]
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr t.property.2) zero_le_one)
      (mul_nonneg t.property.1 huv)
  have hInv : Continuous (fun t : I => ‖c t‖⁻¹) :=
    c.continuous.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hcne t))
  let n : C(I,E) := ⟨fun t => (‖c t‖⁻¹ : ℝ) • c t,hInv.smul c.continuous⟩
  have hc0 : c 0 = u := by
    change (1 - (0 : ℝ)) • u + (0 : ℝ) • v = u
    simp
  have hc1 : c 1 = v := by
    change (1 - (1 : ℝ)) • u + (1 : ℝ) • v = v
    simp
  refine ⟨n,?_,?_,?_⟩
  · change (‖c 0‖⁻¹ : ℝ) • c 0 = u
    simp only [hc0,hu,inv_one,one_smul]
  · change (‖c 1‖⁻¹ : ℝ) • c 1 = v
    simp only [hc1,hv,inv_one,one_smul]
  · intro t
    refine ⟨N.smul_mem _ (hcmem t),norm_smul_inv_norm (𝕜 := ℝ) (hcne t),?_⟩
    change 0 ≤ inner ℝ u ((‖c t‖⁻¹ : ℝ) • c t)
    rw [real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (huc t)


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P41_unit_contact_anchor_outside {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem unit_contact_anchor_outside
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u n : E) (hu : ‖u‖ = 1) (hn : ‖n‖ = 1)
    (hun : 0 ≤ inner ℝ u n) (R : ℝ) (hR : 0 < R) :
    1 < ‖u + R • n‖ := by
  have hsq : ‖u + R • n‖ ^ 2 = 1 + 2 * R * inner ℝ u n + R ^ 2 := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos hR,hu,hn]
    ring
  have hprod : 0 ≤ R * inner ℝ u n := mul_nonneg hR.le hun
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hnorm := norm_nonneg (u + R • n)
  nlinarith


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P42_center_bound_of_real_approximation {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

private theorem center_bound_of_real_approximation
    (A L : ℝ) (h : |A - (L + (1 / 2 : ℝ))| < (1 / 8 : ℝ)) :
    -(5 / 8 : ℝ) < L - A ∧ L - A < -(3 / 8 : ℝ) := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  constructor <;> linarith


run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P43_actual_contact_hemisphere_anchorPhase_bound {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

/-- F is the actual central anchorPhase=L(anchor)-a(base).
The phase premise below is the exact actual polar formula; the only absolute
branch datum is the already given center approximation, not a hemisphere bound. -/
private theorem actual_contact_hemisphere_anchorPhase_bound
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (s t : X → SphereChart.E4)
    (psi : C(unitNormalTotalSpace X i,Circle))
    (hpsi : ∀ w : unitNormalTotalSpace X i, (psi w : ℂ) =
      Complex.mk (inner ℝ (s w.val.1) w.val.2) (inner ℝ (t w.val.1) w.val.2))
    (R : ℝ) (hR : 0 < R) (a : X → ℝ)
    (F : C({w : unitNormalTotalSpace X i //
      1 < ‖i w.val.1 + R • w.val.2‖},ℝ))
    (hPhase : ∀ w : {w : unitNormalTotalSpace X i //
      1 < ‖i w.val.1 + R • w.val.2‖},
      actualH ((F w + a w.val.val.1 : ℝ) : AddCircle (1 : ℝ)) = psi w.val)
    (p : X)
    (B : OrthonormalBasis (Fin 2) ℝ (normalPlane X i p))
    (hB0 : (B 0 : SphereChart.E4) = s p)
    (hB1 : (B 1 : SphereChart.E4) = t p)
    (v0 : unitNormalTotalSpace X i) (hv0 : v0.val = (p,i p))
    (hv0out : 1 < ‖i v0.val.1 + R • v0.val.2‖)
    (hcenter : -(5 / 8 : ℝ) < F ⟨v0,hv0out⟩ ∧
      F ⟨v0,hv0out⟩ < -(3 / 8 : ℝ))
    (v : unitNormalTotalSpace X i) (hbase : v.val.1 = p)
    (hhemi : 0 ≤ inner ℝ (i p) v.val.2) :
    ∃ hvout : 1 < ‖i v.val.1 + R • v.val.2‖,
      -(7 / 8 : ℝ) < F ⟨v,hvout⟩ ∧ F ⟨v,hvout⟩ < -(1 / 8 : ℝ) := by
  have huN : i p ∈ normalPlane X i p := by
    simpa only [hv0] using v0.property.1
  have hu : ‖i p‖ = 1 := by
    simpa only [hv0] using v0.property.2
  have hvN : v.val.2 ∈ normalPlane X i p := by
    simpa only [hbase] using v.property.1
  have hv : ‖v.val.2‖ = 1 := v.property.2
  obtain ⟨n,hn0,hn1,hn⟩ := normalized_unit_hemisphere_path
    (normalPlane X i p) (i p) v.val.2 huN hvN hu hv hhemi
  let ny : C(I,unitNormalTotalSpace X i) :=
    ⟨fun q => ⟨(p,n q),(hn q).1,(hn q).2.1⟩,
      (continuous_const.prodMk n.continuous).subtype_mk _⟩
  have hny0 : ny 0 = v0 := by
    apply Subtype.ext
    change (p,n 0) = v0.val
    rw [hv0]
    exact Prod.ext rfl hn0
  have hny1 : ny 1 = v := by
    apply Subtype.ext
    change (p,n 1) = v.val
    exact Prod.ext hbase.symm hn1
  have hout (q : I) : 1 < ‖i (ny q).val.1 + R • (ny q).val.2‖ :=
    unit_contact_anchor_outside (i p) (n q) hu (hn q).2.1 (hn q).2.2 R hR
  let kappa : C(I,{w : unitNormalTotalSpace X i //
      1 < ‖i w.val.1 + R • w.val.2‖}) :=
    ⟨fun q => ⟨ny q,hout q⟩,ny.continuous.subtype_mk _⟩
  have hk0 : kappa 0 = ⟨v0,hv0out⟩ := Subtype.ext hny0
  have hvout : 1 < ‖i v.val.1 + R • v.val.2‖ := by
    simpa only [hny1] using hout 1
  have hk1 : kappa 1 = ⟨v,hvout⟩ := Subtype.ext hny1
  let ell : C(I,ℝ) :=
    ⟨fun q => F (kappa q) + a p,
      (F.continuous.comp kappa.continuous).add continuous_const⟩
  let Gamma : C(I,ℝ) := ⟨fun q => ell q - ell 0,ell.continuous.sub continuous_const⟩
  have hGamma0 : Gamma 0 = 0 := sub_self _
  have hEll (q : I) : actualH (ell q : AddCircle (1 : ℝ)) = psi (ny q) :=
    hPhase (kappa q)
  have hcos (q : I) : 0 ≤ Real.cos (2 * Real.pi * Gamma q) := by
    have hParseval :
        (psi (ny q) : ℂ).re * (psi (ny 0) : ℂ).re +
          (psi (ny q) : ℂ).im * (psi (ny 0) : ℂ).im = inner ℝ (i p) (n q) := by
      rw [hpsi (ny q),hpsi (ny 0)]
      change inner ℝ (s p) (n q) * inner ℝ (s p) (n 0) +
        inner ℝ (t p) (n q) * inner ℝ (t p) (n 0) = inner ℝ (i p) (n q)
      rw [hn0]
      have hb := B.sum_inner_mul_inner (⟨i p,huN⟩ : normalPlane X i p)
        (⟨n q,(hn q).1⟩ : normalPlane X i p)
      have hb' :
          inner ℝ (i p) (B 0 : SphereChart.E4) * inner ℝ (B 0 : SphereChart.E4) (n q) +
          inner ℝ (i p) (B 1 : SphereChart.E4) * inner ℝ (B 1 : SphereChart.E4) (n q) =
            inner ℝ (i p) (n q) := by
        simpa only [Fin.sum_univ_two, Submodule.coe_inner] using hb
      rw [hB0,hB1,real_inner_comm (s p) (i p),real_inner_comm (t p) (i p)] at hb'
      nlinarith [hb']
    change 0 ≤ Real.cos (2 * Real.pi * (ell q - ell 0))
    rw [actual_real_lifts_cos_sub (ell q) (ell 0) (psi (ny q)) (psi (ny 0))
      (hEll q) (hEll 0),hParseval]
    exact (hn q).2.2
  have hbranch := real_cos_nonneg_path_branch Gamma hGamma0 hcos
  have hdiff : Gamma 1 = F ⟨v,hvout⟩ - F ⟨v0,hv0out⟩ := by
    change (F (kappa 1) + a p) - (F (kappa 0) + a p) = _
    rw [hk1,hk0]
    ring
  rw [hdiff] at hbranch
  refine ⟨hvout,?_,?_⟩
  · linarith [hbranch.1,hcenter.1]
  · linarith [hbranch.2,hcenter.2]



run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS P44_actual_rotated_phase_one_iff {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

/-- Complete ONbasis coordinates identify the rotated phase-zero ray literally. -/
private theorem actual_rotated_phase_one_iff
    (N : Submodule ℝ SphereChart.E4)
    (B : OrthonormalBasis (Fin 2) ℝ N)
    (s t v : SphereChart.E4) (hv : v ∈ N)
    (hB0 : (B 0 : SphereChart.E4) = s) (hB1 : (B 1 : SphereChart.E4) = t)
    (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) (hst : ⟪s,t⟫_ℝ = 0)
    (z : Circle) (hz : (z : ℂ) = Complex.mk ⟪s,v⟫_ℝ ⟪t,v⟫_ℝ)
    (a : ℝ) :
    actualCirclePhase (-a) * z = 1 ↔ v = normalPhase s t a := by
  have hcancel : actualCirclePhase (-a) * actualCirclePhase a = 1 := by
    rw [← actualCirclePhase_add,neg_add_cancel,actualCirclePhase_zero]
  have hExpansion : ⟪s,v⟫_ℝ • s + ⟪t,v⟫_ℝ • t = v := by
    have h := congrArg (fun x : N => (x : SphereChart.E4))
      (B.sum_repr' (⟨v,hv⟩ : N))
    simpa [Fin.sum_univ_two,hB0,hB1] using h
  have hqa : (actualCirclePhase a : ℂ) =
      Complex.mk (Real.cos (2 * Real.pi * a)) (Real.sin (2 * Real.pi * a)) := by
    apply Complex.ext
    · simpa only [actualCirclePhase,AddCircle.homeomorphCircle_apply,
        AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp] using
        (Complex.exp_ofReal_mul_I_re (2 * Real.pi * a))
    · simpa only [actualCirclePhase,AddCircle.homeomorphCircle_apply,
        AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp] using
        (Complex.exp_ofReal_mul_I_im (2 * Real.pi * a))
  constructor
  · intro h
    have hq : z = actualCirclePhase a := mul_left_cancel (h.trans hcancel.symm)
    have hcoords : (actualCirclePhase a : ℂ) = Complex.mk ⟪s,v⟫_ℝ ⟪t,v⟫_ℝ :=
      (congrArg (fun z : Circle => (z : ℂ)) hq.symm).trans hz
    obtain ⟨hc,hi⟩ := phase_coordinates s t v a hcoords
    calc
      v = ⟪s,v⟫_ℝ • s + ⟪t,v⟫_ℝ • t := hExpansion.symm
      _ = normalPhase s t a := by rw [hc,hi]; rfl
  · intro h
    have hss : ⟪s,s⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hs]; norm_num
    have htt : ⟪t,t⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,ht]; norm_num
    have hts : ⟪t,s⟫_ℝ = 0 := (real_inner_comm s t).trans hst
    have hq : z = actualCirclePhase a := by
      apply Subtype.ext
      rw [hz,h]
      simpa only [normalPhase,inner_add_right,real_inner_smul_right,
        hss,htt,hst,hts,mul_one,mul_zero,add_zero,zero_add] using hqa.symm
    rw [hq]
    exact hcancel

-- M429_PUBLIC_DECLARATION_BEGIN

run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS PUBLIC_START {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

theorem ball_safe_packet_actual_boundary_safe_circle :
∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
          (c : Plane ≃L[ℝ] ℂ)
          (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
          (w : ClassicalSliceWitness.{u} (targetKnot m))
          (P : BallSafeChosenPacket m hm h2 w),
          ∃ cSigma : ChartedSpace Plane P.Sigma,
            letI : ChartedSpace Plane P.Sigma := cSigma
            ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
              letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
              ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ P.iSigma ∧
              (∀ p : P.Sigma, Injective
                (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) P.iSigma p)) ∧
              ∃ C : Set (OpenPartialHomeomorph P.Sigma Plane),
                (∀ p : P.Sigma, ∃ d ∈ C, p ∈ d.source) ∧
                C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ P.Sigma ∧
                (∀ d1 ∈ C, ∀ d2 ∈ C,
                  ∀ y ∈ (d1.symm.trans d2).source,
                    0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap) ∧
                ∃ A : ∀ p : P.Sigma, LocalNormalChartData e P.iSigma C p,
                  ∃ hZero : ∀ p : P.Sigma, ∀ y ∈ (A p).E.source,
                      y ∈ P.K ↔ ((A p).E y).2 = 0,
                    (∀ p q : P.Sigma,
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A q).E P.K
                        (hZero q) (fun _ hx => hx.2) =
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A p).E P.K
                        (hZero p) (fun _ hx => hx.1)) ∧
                    ∃ mu : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ,
                      ∃ F : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ)),
(
(
(((∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
                                              (gamma : Path x x) (Gamma : C(I, ℝ)),
                                              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                                              Gamma 1 - Gamma 0 = (mu (loopClassZ gamma) : ℝ)) ∧
                                            ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                                              mu (((H1ZFunctor.{u}).map (TopCat.ofHom
                                                  (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D))).hom
                                                (loopClassZ (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D))) = 1 ∧
                                              let gamma := (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D).map
                                                (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D).continuous
                                              ∀ (r : ℝ) (hr : F (gamma 0) = (r : AddCircle (1 : ℝ))),
                                                let Gamma := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath
                                                  (F.comp gamma.toContinuousMap) r hr
                                                Gamma 0 = r ∧
                                                  (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) ∧
                                                  Gamma 1 - r = 1) ∧
                        ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                          let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
                            (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
                              ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
                                (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
                          ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
                            ∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
                              (h y : AddCircle (1 : ℝ)) =
                                F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
(∀ p : P.Sigma, Module.finrank ℝ (normalPlane P.Sigma P.iSigma p) = 2) ∧
(∀ p : P.Sigma, (normalProjector P.Sigma P.iSigma p).range =
  normalPlane P.Sigma P.iSigma p) ∧
Continuous (fun p : P.Sigma => normalProjector P.Sigma P.iSigma p) ∧
∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
  let T : Type := ↥(Metric.ball a D.ρ)
  let R : Type := BoundedRadius D.η
  let r0 : R := ⟨D.η / 2, by constructor <;> linarith [D.normal_positive]⟩
  let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
    (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
      ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
        (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
  ∃ J : ((T × R) × AddCircle (1 : ℝ)) ≃ₜ
      ULift.{u} (PuncturedPatch c (A p).E P.K a D),
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)),
      J (b,z) = ULift.up
        ((puncturedPatchHomeomorph c (A p).E P.K (hZero p) a D).symm
          (b.1,(puncturedDiskPolar D.η).symm
            ((AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)) z,b.2)))) ∧
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)), theta (J (b,z)) = z) ∧
    ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
      (∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
        (h y : AddCircle (1 : ℝ)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
      ∃ k : C(T, ℝ),
        (∀ v : T, k v = h (J ((v,r0),0))) ∧
      (∀ v : T, (k v : AddCircle (1 : ℝ)) =
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
      (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
          (F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) =
            ((h (J ((v,r),z)) - k v : ℝ) : AddCircle (1 : ℝ))) ∧
      ∃ H : C(I × ((T × R) × AddCircle (1 : ℝ)), AddCircle (1 : ℝ)),
        (∀ (t : I) (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (t,((v,r),z)) =
            F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
              (((t : ℝ) * (h (J ((v,r),z)) - k v) : ℝ) : AddCircle (1 : ℝ))) ∧
        (∀ (b : T × R) (z : AddCircle (1 : ℝ)), H (0,(b,z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J (b,z)))) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)), H (1,((v,r),z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r),z)) - z = (k v : AddCircle (1 : ℝ))) ∧
        (∀ (t : I) (v : T), H (t,((v,r0),0)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
        (∀ (v : T) (r : R) (z w : AddCircle (1 : ℝ)),
          H (1,((v,r),z+w)) = H (1,((v,r),z)) + w) ∧
        (∀ (v : T) (r1 r2 : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r1),z)) = H (1,((v,r2),z)))
) ∧
let columns : SphereChart.E4 → SphereChart.E4 → Plane →L[ℝ] SphereChart.E4 :=
  fun a b =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight a +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight b
let detTN : OpenPartialHomeomorph P.Sigma Plane → P.Sigma →
    SphereChart.E4 → SphereChart.E4 → ℝ := fun d p a b =>
  LinearMap.det
    (e.symm.toContinuousLinearMap.comp
      ((fderiv ℝ (fun z : Plane => P.iSigma (d.symm z)) (d p)).comp
        (ContinuousLinearMap.fst ℝ Plane Plane) +
        (columns a b).comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap
∃ (oN : (p : P.Sigma) → Orientation ℝ (normalPlane P.Sigma P.iSigma p) (Fin 2))
    (quarterTurn : P.Sigma → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (R : C(Circle × normalTotalSpace P.Sigma P.iSigma, normalTotalSpace P.Sigma P.iSigma))
    (Ru : C(Circle × unitNormalTotalSpace P.Sigma P.iSigma, unitNormalTotalSpace P.Sigma P.iSigma)),
(Continuous quarterTurn ∧
  (∀ (p : P.Sigma) (d : OpenPartialHomeomorph P.Sigma Plane), d ∈ C → p ∈ d.source →
    ∀ b : Basis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
      b.orientation = oN p ↔ 0 < detTN d p (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ (p : P.Sigma) (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
    b.toBasis.orientation = oN p →
      quarterTurn p = InnerProductSpace.rankOne ℝ (b 1 : SphereChart.E4) (b 0 : SphereChart.E4) -
        InnerProductSpace.rankOne ℝ (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ p : P.Sigma, (quarterTurn p).comp (quarterTurn p) = -(normalProjector P.Sigma P.iSigma p) ∧
    (quarterTurn p).range = normalPlane P.Sigma P.iSigma p ∧
    (∀ v ∈ tangentPlane P.Sigma P.iSigma p, quarterTurn p v = 0) ∧
    (∀ v w : SphereChart.E4, ⟪quarterTurn p v,w⟫_ℝ = -⟪v,quarterTurn p w⟫_ℝ) ∧
    (∀ v ∈ normalPlane P.Sigma P.iSigma p, ‖quarterTurn p v‖ = ‖v‖)) ∧
  (∀ (z : Circle) (v : normalTotalSpace P.Sigma P.iSigma),
    normalProjection P.Sigma P.iSigma (R (z,v)) = normalProjection P.Sigma P.iSigma v ∧
    (R (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    ‖(R (z,v)).val.2‖ = ‖v.val.2‖) ∧
  (∀ v : normalTotalSpace P.Sigma P.iSigma, R (1,v) = v) ∧
  (∀ (z w : Circle) (v : normalTotalSpace P.Sigma P.iSigma), R (z*w,v) = R (z,R (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : normalTotalSpace P.Sigma P.iSigma => R (z,v))) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma (Ru (z,v)) = unitNormalProjection P.Sigma P.iSigma v ∧
    (Ru (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    R (z,⟨v.val,v.property.1⟩) = ⟨(Ru (z,v)).val,(Ru (z,v)).property.1⟩) ∧
  (∀ v : unitNormalTotalSpace P.Sigma P.iSigma, Ru (1,v) = v) ∧
  (∀ (z w : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z*w,v) = Ru (z,Ru (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : unitNormalTotalSpace P.Sigma P.iSigma => Ru (z,v))) ∧
  (∀ (v w : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma v = unitNormalProjection P.Sigma P.iSigma w →
      ∃! z : Circle, Ru (z,v) = w) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z,v) = v ↔ z = 1)) ∧
let cMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    Complex.basisOneI c.toLinearEquiv.toLinearMap
let δc : ℝ := cMatrix.det
let «σ» : ℤ := if 0 < δc then 1 else -1
δc ≠ 0 ∧ («σ» = 1 ∨ «σ» = -1) ∧
∃ (muG : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ)
  (G : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ))),
  (∀ y, G y = «σ» • F y) ∧
  (∀ z, muG z = «σ» * mu z) ∧
  LinearMap.ker muG = LinearMap.ker mu ∧
  (∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
      (gamma : Path x x) (Gamma : C(I, ℝ)),
    (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
      Gamma 1 - Gamma 0 = (muG (loopClassZ gamma) : ℝ)) ∧
  (
  ∀ (p : P.Sigma) (D : ProductBallData c (A p).E (0 : Plane)),
    ∃ ε0 : ℝ, 0 < ε0 ∧
      ∀ (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
        b.toBasis.orientation = oN p →
        ∀ ε : ℝ, 0 < ε → ε < ε0 →
          ∃ nu : C(Circle, PuncturedPatch c (A p).E P.K (0 : Plane) D),
            (∀ z : Circle, (nu z).val = P.iSigma p + ε •
              ((z : ℂ).re • (b 0 : SphereChart.E4) +
                (z : ℂ).im • (b 1 : SphereChart.E4))) ∧
            quarterTurn p (b 0 : SphereChart.E4) = (b 1 : SphereChart.E4) ∧
            ∃ v0 : unitNormalTotalSpace P.Sigma P.iSigma,
              v0.val.1 = p ∧ v0.val.2 = (b 0 : SphereChart.E4) ∧
              (∀ z : Circle,
                (nu z).val = P.iSigma p + ε • (Ru (z,v0)).val.2 ∧
                (nu z).val = P.iSigma p + ε •
                  (R (z,⟨v0.val,v0.property.1⟩)).val.2) ∧
            let localGamma := (positiveLoop.map nu.continuous).map
              (continuous_uliftUp (X := PuncturedPatch c (A p).E P.K (0 : Plane) D))
            let gamma := localGamma.map
              (globalPuncturedPatchInclusion.{u} c (A p).E P.K (0 : Plane) D).continuous
            loopClassZ localGamma = «σ» • loopClassZ
              (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) (0 : Plane) D) ∧
            mu (loopClassZ gamma) = «σ» ∧ muG (loopClassZ gamma) = 1 ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                Gamma 1 - Gamma 0 = («σ» : ℝ)) ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
                Gamma 1 - Gamma 0 = 1)
  ) ∧
let N := normalTotalSpace P.Sigma P.iSigma
let T : N → SphereChart.E4 := fun z => P.iSigma z.val.1 + z.val.2
∃ (epsilonTube : ℝ) (hEpsilonTube : 0 < epsilonTube),
  let D : Set N := {z | ‖z.val.2‖ < epsilonTube}
  ∃ hU : IsOpen (T '' D),
    let U : TopologicalSpace.Opens SphereChart.E4 := ⟨T '' D,hU⟩
    ∃ H : D ≃ₜ U,
      (∀ z : D, (H z).val = T z.val) ∧
      let piTube : U → P.Sigma := fun y => (H.symm y).val.val.1
      let nuTube : U → SphereChart.E4 := fun y => (H.symm y).val.val.2
      ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 2) ∞ piTube ∧
      ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞ nuTube ∧
      (∀ y : U, nuTube y ∈ normalPlane P.Sigma P.iSigma (piTube y) ∧
        ‖nuTube y‖ < epsilonTube ∧ P.iSigma (piTube y) + nuTube y = y.val) ∧
      (∀ p : P.Sigma, ∃ hp : ‖(0 : SphereChart.E4)‖ < epsilonTube,
        let zp : D := ⟨⟨(p,0),(normalPlane P.Sigma P.iSigma p).zero_mem⟩,hp⟩
        (H zp).val = P.iSigma p ∧ piTube (H zp) = p ∧ nuTube (H zp) = 0) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ Set.range P.iSigma) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ P.K) ∧
      let Y := unitNormalTotalSpace P.Sigma P.iSigma
      let circleTime : ℝ → Circle := fun t =>
        AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
          (t : AddCircle (1 : ℝ))
      let rho : ℝ → Y → Y := fun t v => Ru (circleTime t,v)
      Continuous (fun tv : ℝ × Y => rho tv.1 tv.2) ∧
      (∀ v : Y, rho 0 v = v) ∧
      (∀ s t : ℝ, ∀ v : Y, rho (s+t) v = rho s (rho t v)) ∧
      (∀ v : Y, rho 1 v = v) ∧
      (
      ∀ (r : ℝ), 0 < r → r < epsilonTube →
        ∃ E : C(Y, ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
          (∀ v : Y, (E v).down.val = P.iSigma v.val.1 + r • v.val.2) ∧
          (∀ v : Y, ∀ ell : C(I, ℝ),
            (∀ s : I, (ell s : AddCircle (1 : ℝ)) =
              G (E (rho (s : ℝ) v))) →
            ell 1 - ell 0 = 1) ∧
          let f : C(Y, AddCircle (1 : ℝ)) := G.comp E
          ∃ Q : C(Y, ℝ), ∃ g : C(Y, AddCircle (1 : ℝ)),
            (∀ v : Y, g v = f v + (Q v : AddCircle (1 : ℝ))) ∧
            (∀ t : ℝ, ∀ v : Y, g (rho t v) = (t : AddCircle (1 : ℝ)) + g v) ∧
             ∃ s0 : C(P.Sigma,SphereChart.E4),
               (∀ p : P.Sigma, s0 p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖s0 p‖ = 1) ∧
               (∀ v : Y, g v = 0 ↔ v.val.2 = s0 v.val.1) ∧
               ∃ sInfinity : P.Sigma → SphereChart.E4,
                 ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity ∧
                 (∀ p : P.Sigma, sInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                   ‖sInfinity p‖ = 1) ∧
                 (∀ p : P.Sigma, ‖sInfinity p - s0 p‖ < (1 / 2 : ℝ)) ∧
                  let tInfinity : P.Sigma → SphereChart.E4 :=
                    fun p => quarterTurn p (sInfinity p)
                  ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity ∧
                  (∀ p : P.Sigma, tInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                    ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0) ∧
                  ∀ p : P.Sigma,
                    ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
                      (B 0 : SphereChart.E4) = sInfinity p ∧
                      (B 1 : SphereChart.E4) = tInfinity p ∧
                        B.toBasis.orientation = oN p
      ) ∧
      let rAnchor : Set.Ioo (0 : ℝ) epsilonTube :=
        ⟨epsilonTube / 2, by constructor <;> linarith⟩
        ∃ E : C(Y, ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
          (∀ v : Y, (E v).down.val = P.iSigma v.val.1 + (rAnchor : ℝ) • v.val.2) ∧
          (∀ v : Y, ∀ ell : C(I, ℝ),
            (∀ s : I, (ell s : AddCircle (1 : ℝ)) =
              G (E (rho (s : ℝ) v))) →
            ell 1 - ell 0 = 1) ∧
          let f : C(Y, AddCircle (1 : ℝ)) := G.comp E
          ∃ Q : C(Y, ℝ), ∃ g : C(Y, AddCircle (1 : ℝ)),
            (∀ v : Y, g v = f v + (Q v : AddCircle (1 : ℝ))) ∧
            (∀ t : ℝ, ∀ v : Y, g (rho t v) = (t : AddCircle (1 : ℝ)) + g v) ∧
             ∃ s0 : C(P.Sigma,SphereChart.E4),
               (∀ p : P.Sigma, s0 p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖s0 p‖ = 1) ∧
               (∀ v : Y, g v = 0 ↔ v.val.2 = s0 v.val.1) ∧
               ∃ sInfinity : P.Sigma → SphereChart.E4,
                 ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity ∧
                 (∀ p : P.Sigma, sInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                   ‖sInfinity p‖ = 1) ∧
                 (∀ p : P.Sigma, ‖sInfinity p - s0 p‖ < (1 / 2 : ℝ)) ∧
                  let tInfinity : P.Sigma → SphereChart.E4 :=
                    fun p => quarterTurn p (sInfinity p)
                  ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity ∧
                  (∀ p : P.Sigma, tInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                    ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0) ∧
                  (
                  ∀ p : P.Sigma,
                    ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
                      (B 0 : SphereChart.E4) = sInfinity p ∧
                      (B 1 : SphereChart.E4) = tInfinity p ∧
                        B.toBasis.orientation = oN p
                  ) ∧
          ∃ unitNu : C(P.Sigma,Y),
            (∀ p : P.Sigma, (unitNu p).val = (p,sInfinity p)) ∧
          ∃ b : C(P.Sigma,ℝ),
            (∀ p : P.Sigma, (b p : AddCircle (1 : ℝ)) = g (unitNu p)) ∧
          ∃ psi : C(Y,Circle),
            (∀ v : Y, (psi v : ℂ) =
              Complex.mk ⟪sInfinity v.val.1,v.val.2⟫_ℝ
                ⟪tInfinity v.val.1,v.val.2⟫_ℝ) ∧
          ∃ phi : C(Y,AddCircle (1 : ℝ)),
            (∀ v : Y, phi v =
              (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm (psi v)) ∧
            (∀ p : P.Sigma, phi (unitNu p) = 0) ∧
            (∀ (t : ℝ) (v : Y), phi (rho t v) = (t : AddCircle (1 : ℝ)) + phi v) ∧
            (∀ v : Y, phi v = g v - (b v.val.1 : AddCircle (1 : ℝ))) ∧
          ∃ Ejoint : C((Set.Ioo (0 : ℝ) epsilonTube) × Y,
              ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (Ejoint rv).down.val = P.iSigma rv.2.val.1 + rv.1.val • rv.2.val.2) ∧
            (∀ v : Y, Ejoint (rAnchor,v) = E v) ∧
          ∃ Djoint : C((Set.Ioo (0 : ℝ) epsilonTube) × Y,ℝ),
            (
            ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              phi rv.2 = G (Ejoint rv) + (Djoint rv : AddCircle (1 : ℝ))
            ) ∧
          let Z := ULift.{u} {x : SphereChart.E4 // x ∉ P.K}
          let Cinner : Set SphereChart.E4 :=
            (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
              {z : P.Sigma × SphereChart.E4 |
                z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ epsilonTube / 2}
          IsCompact Cinner ∧ IsClosed Cinner ∧ Cinner ⊆ (T '' D) ∧
          ∃ B : C(Z,ℝ),
            (∀ x : Z, x.down.val ∉ Cinner → B x = 0) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              B (Ejoint rv) =
                max 0 (min 1 ((epsilonTube / 2 - (rv.1 : ℝ)) / (epsilonTube / 4))) *
                  Djoint rv) ∧
          ∃ Gpolar : C(Z,AddCircle (1 : ℝ)),
            (∀ x : Z, Gpolar x = G x + (B x : AddCircle (1 : ℝ))) ∧
            (∀ x : Z, x.down.val ∉ Cinner → Gpolar x = G x) ∧
          ∃ hom : ContinuousMap.Homotopy G Gpolar,
            (∀ sx : I × Z, hom sx = G sx.2 +
              (((sx.1 : ℝ) * B sx.2 : ℝ) : AddCircle (1 : ℝ))) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 4 → Gpolar (Ejoint rv) = phi rv.2) ∧
          ∃ PsiPolar : C(Z,Circle),
            (∀ x : Z, PsiPolar x =
              AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (Gpolar x)) ∧
            (
            ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 4 → PsiPolar (Ejoint rv) = psi rv.2
            ) ∧
          ∃ hClosedK : IsClosed P.K,
          let O : TopologicalSpace.Opens SphereChart.E4 := ⟨P.Kᶜ,hClosedK.isOpen_compl⟩
          let Csmall : Set SphereChart.E4 :=
            (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
              {z : P.Sigma × SphereChart.E4 |
                z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ epsilonTube / 8}
          let S : Set O := {x | x.val ∈ Csmall}
          let N : Set O := {x | ∃ hx : x.val ∈ (T '' D),
            ‖nuTube ⟨x.val,hx⟩‖ < epsilonTube / 4}
          IsCompact Csmall ∧ IsClosed Csmall ∧ Csmall ⊆ (T '' D) ∧
          IsClosed S ∧ IsOpen N ∧ S ⊆ N ∧ N ∈ 𝓝ˢ S ∧
          ContMDiffOn 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℂ) ∞
            (fun x : O => (PsiPolar (ULift.up x) : ℂ)) N ∧
          ∃ a : C(O,ℂ),
            ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℂ) ∞ a ∧
            (∀ x : O, dist (a x) (PsiPolar (ULift.up x) : ℂ) < (1/4 : ℝ)) ∧
            EqOn a (fun x : O => (PsiPolar (ULift.up x) : ℂ)) S ∧
            (∀ x : O, a x ≠ 0) ∧
          ∃ PsiSmooth : C(Z,Circle),
            ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
              (fun x : O => PsiSmooth (ULift.up x)) ∧
            (∀ x : O, (PsiSmooth (ULift.up x) : ℂ) = (‖a x‖⁻¹ : ℝ) • a x) ∧
            (∀ x : O, x ∈ S → PsiSmooth (ULift.up x) = PsiPolar (ULift.up x)) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 8 → PsiSmooth (Ejoint rv) = psi rv.2) ∧
          ∃ homSmooth : ContinuousMap.Homotopy PsiPolar PsiSmooth,
            (∀ sx : I × Z, (homSmooth sx : ℂ) =
              (‖(PsiPolar sx.2 : ℂ) + (sx.1 : ℝ) •
                  (a sx.2.down - (PsiPolar sx.2 : ℂ))‖⁻¹ : ℝ) •
                ((PsiPolar sx.2 : ℂ) + (sx.1 : ℝ) •
                  (a sx.2.down - (PsiPolar sx.2 : ℂ)))) ∧
            (∀ (t : I) (x : Z), x.down ∈ S → homSmooth (t,x) = PsiPolar x) ∧
           let Contact : Set P.Sigma := {p | ‖P.iSigma p‖ = 1}
           let Outside : Type u := ULift.{u} {x : SphereChart.E4 // 1 < ‖x‖}
           ∃ outIncl : C(Outside,Z),
             (∀ x : Outside, (outIncl x).down.val = x.down.val) ∧
           ∃ L : C(Outside,ℝ),
             (∀ x : Outside, (L x : AddCircle (1 : ℝ)) = Gpolar (outIncl x)) ∧
           ∃ push : C(Contact,Outside),
             (∀ p : Contact,
               (push p).down.val = (1 + epsilonTube / 8) • P.iSigma p.val) ∧
           ∃ angleInfinity : P.Sigma → ℝ,
             ContMDiff (𝓡 2) 𝓘(ℝ) ∞ angleInfinity ∧
             (∀ p : Contact,
               |angleInfinity p.val - (L (push p) + (1 / 2 : ℝ))| < (1 / 8 : ℝ)) ∧
             let nuInward : P.Sigma → SphereChart.E4 := fun p =>
               Real.cos (2 * Real.pi * angleInfinity p) • sInfinity p +
                 Real.sin (2 * Real.pi * angleInfinity p) • tInfinity p
             ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ nuInward ∧
             (∀ p : P.Sigma,
               nuInward p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖nuInward p‖ = 1) ∧
             (∀ p : P.Sigma, ‖P.iSigma p‖ = 1 → ⟪P.iSigma p,nuInward p⟫_ℝ < 0) ∧
             ∃ delta : ℝ, 0 < delta ∧ delta < epsilonTube / 4 ∧
               (∀ p : P.Sigma, ∀ t : ℝ, 0 < t → t < delta →
                 ‖P.iSigma p + t • nuInward p‖ < 1) ∧
             let ExteriorClosed : Type := {x : O // 1 ≤ ‖x.val‖}
             ∃ Lbar : C(ExteriorClosed,ℝ),
               (∀ x : ExteriorClosed, (Lbar x : AddCircle (1 : ℝ)) =
                 Gpolar (ULift.up x.val)) ∧
               (∀ x : ExteriorClosed, ∀ y : Outside,
                 (outIncl y).down = x.val → Lbar x = L y) ∧
             ∃ Mbar : C(ExteriorClosed,ℝ),
               (∀ x : ExteriorClosed,
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   (Mbar x : AddCircle (1 : ℝ)) = PsiSmooth (ULift.up x.val)) ∧
               (∀ x : ExteriorClosed, x.val ∈ S → Mbar x = Lbar x) ∧
             ∃ rho : ℝ, 0 < rho ∧ rho < delta / 2 ∧ rho < epsilonTube / 32 ∧
             let Cprotect : Set SphereChart.E4 :=
               (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
                 {z : P.Sigma × SphereChart.E4 |
                   z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ rho}
             ∃ gauge : SphereChart.E4 → ℝ,
               ContDiff ℝ ∞ gauge ∧
               (∀ p : P.Sigma, ∀ v : SphereChart.E4,
                 v ∈ normalPlane P.Sigma P.iSigma p → ‖v‖ ≤ epsilonTube / 16 →
                   gauge (P.iSigma p + v) = angleInfinity p) ∧
               (∀ x : SphereChart.E4, x ∉ Csmall → gauge x = 0) ∧
             ∃ dSmooth : O → ℝ,
               ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ) ∞ dSmooth ∧
               (∀ x : O, x.val ∈ Cprotect → dSmooth x = 0) ∧
             ∃ PsiRot : C(Z,Circle),
               (∀ x : Z, PsiRot x =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   ((-gauge x.down.val : ℝ) : AddCircle (1 : ℝ)) * PsiSmooth x) ∧
             ∃ PsiSafe : C(Z,Circle),
               ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
                 (fun x : O => PsiSafe (ULift.up x)) ∧
               (∀ x : Z, PsiSafe x =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   ((dSmooth x.down - gauge x.down.val : ℝ) : AddCircle (1 : ℝ)) *
                     PsiSmooth x) ∧
               (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                 (rv.1 : ℝ) < rho → PsiSafe (Ejoint rv) =
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     ((-angleInfinity rv.2.val.1 : ℝ) : AddCircle (1 : ℝ)) * psi rv.2) ∧
               (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                 (rv.1 : ℝ) < rho →
                   (PsiSafe (Ejoint rv) = 1 ↔ rv.2.val.2 = nuInward rv.2.val.1)) ∧
               (∀ x : O, 1 ≤ ‖x.val‖ → PsiSafe (ULift.up x) ≠ 1) ∧
             ∃ Lsafe : C(ExteriorClosed,ℝ),
               (∀ x : ExteriorClosed,
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   (Lsafe x : AddCircle (1 : ℝ)) = PsiSafe (ULift.up x.val)) ∧
               (∀ x : ExteriorClosed,
                 -(63 / 64 : ℝ) < Lsafe x ∧ Lsafe x < -(1 / 64 : ℝ)) ∧
             ∃ homRotate : ContinuousMap.Homotopy PsiSmooth PsiRot,
               (∀ tx : I × Z, homRotate tx =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   ((-(tx.1 : ℝ) * gauge tx.2.down.val : ℝ) : AddCircle (1 : ℝ)) *
                     PsiSmooth tx.2) ∧
             ∃ homSafe : ContinuousMap.Homotopy PsiRot PsiSafe,
               (∀ tx : I × Z, homSafe tx =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   (((tx.1 : ℝ) * dSmooth tx.2.down : ℝ) : AddCircle (1 : ℝ)) *
                     PsiRot tx.2) ∧
               ∀ (t : I) (x : Z), x.down.val ∈ Cprotect → homSafe (t,x) = PsiRot x
) := by
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M469_PROGRESS PUBLIC_PROOF_ENTRY {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)
  classical
  intro e c m hm h2 w P
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M469_PROGRESS PUBLIC_ARGUMENTS_INTRODUCED {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)
  have hM414 :=
    Task0304ActualPacketSmoothPolarCircle.ball_safe_packet_actual_smooth_polar_circle e c m hm h2 w P
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M469_PROGRESS PUBLIC_PARENT_CALL_ELABORATED {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)
  rcases hM414 with ⟨cSigma,hM414Chart⟩
  letI : ChartedSpace Plane P.Sigma := cSigma
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M469_PROGRESS PUBLIC_CHART_SELECTED {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)
  rcases hM414Chart with ⟨hM,hM414Manifold⟩
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M469_PROGRESS PUBLIC_MANIFOLD_SELECTED {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)
  rcases hM414Manifold with ⟨hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,
      hM414Payload⟩
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M469_PROGRESS PUBLIC_F_SELECTED {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)
  rcases hM414Payload with ⟨hEarlier,oN,quarterTurn,R,Ru,hActions,hDelta,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,epsilonTube,hM414Part01⟩
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M469_PROGRESS PUBLIC_PAYLOAD_016 {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)
  rcases hM414Part01 with ⟨hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,E,hM414Part02⟩
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M469_PROGRESS PUBLIC_PAYLOAD_032 {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)
  rcases hM414Part02 with ⟨hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,hM414Part03⟩
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M469_PROGRESS PUBLIC_PAYLOAD_048 {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)
  rcases hM414Part03 with ⟨unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,hPhiZero,hPhiEquiv,hPhaseCompare,Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,hM414Part04⟩
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M469_PROGRESS PUBLIC_PAYLOAD_064 {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)
  rcases hM414Part04 with ⟨hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,Gpolar,hGpolar,hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi,hClosedK,hM414Part05⟩
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M469_PROGRESS PUBLIC_PAYLOAD_080 {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)
  rcases hM414Part05 with ⟨hCcompact,hCclosed,hCsubset,hSclosed,hNopen,hSN,hNS,hNearSmooth,aComplex,haSmooth,haClose,haEq,haNZ,PsiSmooth,hPsiSmooth,hPsiNorm,hM414Part06⟩
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M469_PROGRESS PUBLIC_PAYLOAD_096 {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)
  rcases hM414Part06 with ⟨hPsiEq,hNearSmoothPsi,homSmooth,hHomLiteral,hHomFixed⟩
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M469_PROGRESS PUBLIC_PAYLOAD_101 {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M469_PROGRESS PUBLIC_PARENT_SELECTED {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)
  as_aux_lemma =>
    obtain ⟨hCompact,hEmbedding,hBound⟩ := actual_packet_compact_embedding_bound m hm h2 w P
    letI : CompactSpace P.Sigma := hCompact
    letI : T2Space P.Sigma := hEmbedding.t2Space
    let Y := unitNormalTotalSpace P.Sigma P.iSigma
    let Z := ULift.{u} {x : SphereChart.E4 // x ∉ P.K}
    let Nt := normalTotalSpace P.Sigma P.iSigma
    let T : Nt → SphereChart.E4 := fun z => P.iSigma z.val.1 + z.val.2
    let D : Set Nt := {z | ‖z.val.2‖ < epsilonTube}
    let U : TopologicalSpace.Opens SphereChart.E4 := ⟨T '' D,hU⟩
    let piTube : U → P.Sigma := fun y => (H.symm y).val.val.1
    let nuTube : U → SphereChart.E4 := fun y => (H.symm y).val.val.2
    let O : TopologicalSpace.Opens SphereChart.E4 := ⟨P.Kᶜ,hClosedK.isOpen_compl⟩
    letI : IsManifold 𝓘(ℝ,SphereChart.E4) ∞ O := inferInstance
    letI : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
    letI : SigmaCompactSpace O := inferInstance
    letI : NormalSpace O := inferInstance
    let Csmall : Set SphereChart.E4 :=
      (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
        {z : P.Sigma × SphereChart.E4 |
          z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ epsilonTube / 8}
    let S : Set O := {x | x.val ∈ Csmall}
    have hKBound : ∀ x ∈ P.K, ‖x‖ ≤ 1 := by
      intro x hx
      exact hBound (ULift.up (⟨x,hx⟩ : ↥P.K))
    obtain ⟨outIncl,hOutIncl,L,hL,push,hPush,angleInfinity,hAngleSmooth,hAngleContact,
        hNuSmooth,hNuNormal,hNuInward,delta,hDeltaPos,hDeltaQuarter,hPage⟩ :=
      actual_exterior_lift_inward_page P.Sigma P.iSigma hiSmooth hiImm hBound P.K hKBound
        epsilonTube hEpsilonTube sInfinity (fun p => quarterTurn p (sInfinity p))
        hsInfinity hTauSmooth hNormalInfinity hTauNormal psi hPsi phi hPhi
        Ejoint hJointFormula Gpolar hNear
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_INWARD_SUPPLIED {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    let Contact : Set P.Sigma := {p | ‖P.iSigma p‖ = 1}
    let Outside : Type u := ULift.{u} {x : SphereChart.E4 // 1 < ‖x‖}
    let nuInward : P.Sigma → SphereChart.E4 := fun p =>
      Real.cos (2 * Real.pi * angleInfinity p) • sInfinity p +
        Real.sin (2 * Real.pi * angleInfinity p) • quarterTurn p (sInfinity p)
    let ExteriorClosed := physicalClosedExterior P.K
    obtain ⟨Lbar,hLbar,hLbarAgree⟩ :=
      actual_closed_exterior_lift P.K hKBound Gpolar outIncl hOutIncl L hL
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_CLOSED_LIFT_SUPPLIED {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    let atClosed : C(ExteriorClosed,Z) :=
      ⟨fun x => ULift.up x.val,continuous_uliftUp.comp continuous_subtype_val⟩
    let closedPolar : C(ExteriorClosed,Circle) := PsiPolar.comp atClosed
    let closedSmooth : C(ExteriorClosed,Circle) := PsiSmooth.comp atClosed
    let closedHom : ContinuousMap.Homotopy closedPolar closedSmooth :=
      { toContinuousMap :=
          { toFun := fun tx => homSmooth (tx.1,atClosed tx.2)
            continuous_toFun := homSmooth.continuous.comp
              (continuous_fst.prodMk (atClosed.continuous.comp continuous_snd)) }
        map_zero_left := fun x => homSmooth.apply_zero (atClosed x)
        map_one_left := fun x => homSmooth.apply_one (atClosed x) }
    have hClosedInitial (x : ExteriorClosed) :
        AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
          (Lbar x : AddCircle (1 : ℝ)) = closedPolar x := by
      rw [hLbar]
      exact (hPsiPolar (atClosed x)).symm
    let closedS : Set ExteriorClosed := {x | x.val ∈ S}
    have hClosedFixed (t : I) (x : ExteriorClosed) (hx : x ∈ closedS) :
        closedHom (t,x) = closedPolar x := hHomFixed t (atClosed x) hx
    obtain ⟨Mlift,hMlift,hMstart,Mbar,hMbarLiteral,hMbar,hMrelative⟩ :=
      actual_circle_homotopy_real_lift_fixed_on ExteriorClosed closedPolar closedSmooth
        closedHom Lbar hClosedInitial closedS hClosedFixed
    have hMbarFixed (x : ExteriorClosed) (hx : x.val ∈ S) : Mbar x = Lbar x :=
      (hMbarLiteral x).trans (hMrelative 1 x hx)
    have hCsmallEq : Csmall = coordinateCarrier U nuTube (epsilonTube/8) :=
      actual_geometric_coordinate_carrier_eq P.Sigma P.iSigma epsilonTube U H hForward
        (epsilonTube/8) (by linarith)
    have hCr (y : U) : y.val ∈ Csmall ↔ ‖nuTube y‖ ≤ epsilonTube/8 := by
      rw [hCsmallEq]
      exact coordinateCarrier_mem U nuTube (epsilonTube/8) y
    obtain ⟨gauge,hGaugeSmooth,hGaugeSupport,hGaugeTSupport,hGaugePlateau,hGaugeOuter,hGaugeOutside⟩ :=
      exists_actual_tube_gauge U piTube nuTube hPi hNu angleInfinity hAngleSmooth
        Csmall hCcompact hCsubset (epsilonTube/16) (epsilonTube/8) (by linarith) (by linarith) hCr
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_GAUGE_SUPPLIED {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    have hGaugePoint (p : P.Sigma) (v : SphereChart.E4)
        (hv : v ∈ normalPlane P.Sigma P.iSigma p) (hn : ‖v‖ ≤ epsilonTube/16) :
        gauge (P.iSigma p + v) = angleInfinity p := by
      obtain ⟨y,hy,hpi,hnu⟩ := actual_tube_point_coordinates P.Sigma P.iSigma epsilonTube U H
        hForward p v hv (lt_of_le_of_lt hn (by linarith))
      rw [← hy]
      have hsmall : ‖nuTube y‖ ≤ epsilonTube/16 := by
        calc
          ‖nuTube y‖ = ‖v‖ := congrArg (fun w : SphereChart.E4 => ‖w‖) hnu
          _ ≤ epsilonTube/16 := hn
      rw [hGaugePlateau y hsmall]
      exact congrArg angleInfinity hpi

    have hRuTrans := hActions.2.2.2.2.2.2.2.2.2.2.2.2.1
    letI : CompactSpace Y := compact_actual_unitNormalTotalSpace P.Sigma P.iSigma
      sInfinity Ru unitNu hUnitNu hRuTrans
    let R0 : Set.Ioo (0 : ℝ) epsilonTube :=
      ⟨epsilonTube/8,by constructor <;> linarith⟩
    let angleMap : C(P.Sigma,ℝ) := ⟨angleInfinity,hAngleSmooth.continuous⟩
    let anchor := actualUnitNormalAnchor P.Sigma P.iSigma hiSmooth.continuous (R0 : ℝ)
    let anchorOutside : Set Y := {v | 1 < ‖anchor v‖}
    let Fanchor : C(anchorOutside,ℝ) :=
      { toFun := fun v => L (ULift.up ⟨anchor v.val,v.property⟩) - angleInfinity v.val.val.1
        continuous_toFun :=
          (L.continuous.comp (continuous_uliftUp.comp
            ((anchor.continuous.comp continuous_subtype_val).subtype_mk (fun v => v.property)))).sub
              (hAngleSmooth.continuous.comp
                (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))) }
    have hFphase (v : anchorOutside) :
        actualH ((Fanchor v + angleInfinity v.val.val.1 : ℝ) : AddCircle (1 : ℝ)) = psi v.val := by
      change actualH (((L (ULift.up ⟨anchor v.val,v.property⟩) - angleInfinity v.val.val.1) +
        angleInfinity v.val.val.1 : ℝ) : AddCircle (1 : ℝ)) = psi v.val
      rw [sub_add_cancel]
      have hAnchorE : outIncl (ULift.up ⟨anchor v.val,v.property⟩) = Ejoint (R0,v.val) := by
        apply ULift.ext
        apply Subtype.ext
        rw [hOutIncl,hJointFormula]
        rfl
      rw [hL,hAnchorE,hNear (R0,v.val) (by dsimp [R0]; linarith),hPhi]
      exact (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).apply_symm_apply _
    have hHemisphere (v : Y) (hc : ‖P.iSigma v.val.1‖ = 1)
        (hb : 0 ≤ ⟪P.iSigma v.val.1,v.val.2⟫_ℝ) :
        ∃ hv : 1 < ‖anchor v‖,
          -(7/8 : ℝ) < L (ULift.up ⟨anchor v,hv⟩) - angleInfinity v.val.1 ∧
            L (ULift.up ⟨anchor v,hv⟩) - angleInfinity v.val.1 < -(1/8 : ℝ) := by
      let p : P.Sigma := v.val.1
      have hRadial : P.iSigma p ∈ normalPlane P.Sigma P.iSigma p :=
        actual_radial_mem_normal_at_unit_contact P.Sigma P.iSigma hiSmooth hiImm hBound p hc
      let v0 : Y := ⟨(p,P.iSigma p),hRadial,hc⟩
      have hSelf : 0 ≤ ⟪P.iSigma p,P.iSigma p⟫_ℝ := by
        rw [real_inner_self_eq_norm_sq]
        positivity
      have hv0out : 1 < ‖P.iSigma v0.val.1 + (R0 : ℝ) • v0.val.2‖ :=
        unit_contact_anchor_outside (P.iSigma p) (P.iSigma p) hc hc hSelf R0 R0.property.1
      let pc : Contact := ⟨p,hc⟩
      have hPushExact : (ULift.up ⟨anchor v0,hv0out⟩ : Outside) = push pc := by
        apply ULift.ext
        apply Subtype.ext
        change P.iSigma p + (epsilonTube/8) • P.iSigma p = (push pc).down.val
        rw [hPush]
        rw [add_smul,one_smul]
      have hcenter : -(5/8 : ℝ) < Fanchor ⟨v0,hv0out⟩ ∧
          Fanchor ⟨v0,hv0out⟩ < -(3/8 : ℝ) := by
        change -(5/8 : ℝ) < L (ULift.up ⟨anchor v0,hv0out⟩) - angleInfinity p ∧
          L (ULift.up ⟨anchor v0,hv0out⟩) - angleInfinity p < -(3/8 : ℝ)
        rw [hPushExact]
        exact center_bound_of_real_approximation (angleInfinity p) (L (push pc)) (hAngleContact pc)
      obtain ⟨basis,hB0,hB1,hBOri⟩ := hPointBasis p
      obtain ⟨hv,hlo,hhi⟩ := actual_contact_hemisphere_anchorPhase_bound P.Sigma P.iSigma
        sInfinity (fun p => quarterTurn p (sInfinity p)) psi hPsi R0 R0.property.1
        angleInfinity Fanchor hFphase p basis hB0 hB1 v0 rfl hv0out hcenter v rfl hb
      exact ⟨hv,hlo,hhi⟩
    obtain ⟨rhoCap,hRhoCap,hAnchorStrip⟩ := actual_small_exterior_anchor_strip
      P.Sigma P.iSigma hiSmooth.continuous hBound R0 L angleMap hHemisphere
    let rhoZero : ℝ := min (epsilonTube/32) (min (delta/2) (rhoCap/2))
    have hRhoZero : 0 < rhoZero := lt_min (by linarith)
      (lt_min (by linarith) (by linarith))
    have hZeroEps : rhoZero < epsilonTube/16 :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hZeroCap : rhoZero < rhoCap :=
      lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)
    have hZeroDelta : rhoZero ≤ delta/2 := le_trans (min_le_right _ _) (min_le_left _ _)
    let rho : ℝ := rhoZero/2
    have hRho : 0 < rho := by dsimp [rho]; linarith
    have hRhoDelta : rho < delta/2 := by dsimp [rho]; linarith
    have hRhoEps : rho < epsilonTube/32 := by
      dsimp [rho]
      have hz : rhoZero ≤ epsilonTube/32 := min_le_left _ _
      linarith
    let Czero := coordinateCarrier U nuTube rhoZero
    let Cprotect : Set SphereChart.E4 :=
      (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
        {z : P.Sigma × SphereChart.E4 |
          z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ rho}
    have hProtectEq : Cprotect = coordinateCarrier U nuTube rho :=
      actual_geometric_coordinate_carrier_eq P.Sigma P.iSigma epsilonTube U H hForward rho (by linarith)
    obtain ⟨hCzeroCompact,hCzeroClosed,hCzeroU⟩ :=
      coordinateCarrier_compact U nuTube hNu.continuous Csmall hCcompact hCsubset
        (epsilonTube/8) hCr rhoZero (by linarith)
    obtain ⟨hCprotectCompact,hCprotectClosed,hCprotectU⟩ :=
      coordinateCarrier_compact U nuTube hNu.continuous Csmall hCcompact hCsubset
        (epsilonTube/8) hCr rho (by linarith)
    let Szero : Set O := {x | x.val ∈ Czero}
    let Sprotect : Set O := {x | x.val ∈ Cprotect}
    let Nzero : Set O := {x | x.val ∈ coordinateNeighborhood U nuTube rhoZero}
    have hSzeroClosed : IsClosed Szero := hCzeroClosed.preimage continuous_subtype_val
    have hSprotectClosed : IsClosed Sprotect := by
      change IsClosed {x : O | x.val ∈ Cprotect}
      rw [hProtectEq]
      exact hCprotectClosed.preimage continuous_subtype_val
    have hRelative := relative_carrier_neighborhood U O nuTube hNu.continuous rho rhoZero
      (by dsimp [rho]; linarith) hCprotectClosed
    have hNzeroOpen : IsOpen Nzero := hRelative.2.1
    have hProtectN : Sprotect ⊆ Nzero := by
      change {x : O | x.val ∈ Cprotect} ⊆ Nzero
      rw [hProtectEq]
      exact hRelative.2.2.1
    have hNzeroS : Nzero ⊆ Szero := by
      rintro x ⟨y,hy,hyx⟩
      change ‖nuTube y‖ < rhoZero at hy
      refine ⟨y,?_,hyx⟩
      change ‖nuTube y‖ ≤ rhoZero
      exact hy.le

    let Eclosed : Set O := {x | 1 ≤ ‖x.val‖}
    have hEclosed : IsClosed Eclosed := isClosed_le continuous_const continuous_subtype_val.norm
    let ell : C(Eclosed,ℝ) :=
      { toFun := fun x => Mbar x - gauge x.val.val
        continuous_toFun := Mbar.continuous.sub
          (hGaugeSmooth.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)) }
    have hStrip (x : Eclosed) (hx : x.val ∈ Szero) :
        -(15/16 : ℝ) ≤ ell x ∧ ell x ≤ -(1/16 : ℝ) := by
      rcases hx with ⟨y,hRadiusBound,hyx⟩
      change ‖nuTube y‖ ≤ rhoZero at hRadiusBound
      let p : P.Sigma := piTube y
      have hNonzero : nuTube y ≠ 0 := by
        intro hz
        have hAxis : x.val.val = P.iSigma p := by
          calc
            x.val.val = y.val := hyx.symm
            _ = P.iSigma (piTube y) + nuTube y := (hCoordinates y).2.2.symm
            _ = P.iSigma p := by rw [hz,add_zero]
        apply x.val.property
        rw [hAxis]
        exact p.down.property
      let r : ℝ := ‖nuTube y‖
      have hr : 0 < r := norm_pos_iff.mpr hNonzero
      let v : Y :=
        ⟨(p,(‖nuTube y‖⁻¹ : ℝ) • nuTube y),
          (normalPlane P.Sigma P.iSigma p).smul_mem _ (hCoordinates y).1,
          norm_smul_inv_norm (𝕜 := ℝ) hNonzero⟩
      have hScaled : r • v.val.2 = nuTube y := by
        change ‖nuTube y‖ • ((‖nuTube y‖⁻¹ : ℝ) • nuTube y) = nuTube y
        rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hNonzero),one_smul]
      let rr : Set.Ioo (0 : ℝ) epsilonTube := ⟨r,hr,(hCoordinates y).2.1⟩
      have hrrCap : r < rhoCap := lt_of_le_of_lt hRadiusBound hZeroCap
      have hrrR : (rr : ℝ) ≤ R0 := by change ‖nuTube y‖ ≤ epsilonTube/8; linarith
      have hExterior : 1 ≤ ‖P.iSigma v.val.1 + r • v.val.2‖ := by
        change 1 ≤ ‖P.iSigma p + r • v.val.2‖
        rw [hScaled]
        change 1 ≤ ‖P.iSigma (piTube y) + nuTube y‖
        rw [(hCoordinates y).2.2,hyx]
        exact x.property
      obtain ⟨hvout,hlo,hhi⟩ := hAnchorStrip v r hr hrrCap hExterior
      let x1 : ExteriorClosed :=
        ⟨(Ejoint (R0,v)).down,by
          rw [hJointFormula]
          change 1 ≤ ‖anchor v‖
          exact hvout.le⟩
      have hx0 : x.val = (Ejoint (rr,v)).down := by
        apply Subtype.ext
        rw [hJointFormula]
        change x.val.val = P.iSigma p + r • v.val.2
        rw [hScaled]
        exact ((hCoordinates y).2.2.trans hyx).symm
      have hPolarR : ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
          (rv.1 : ℝ) ≤ R0 → Gpolar (Ejoint rv) = phi rv.2 := by
        intro rv hrv
        exact hNear rv (by change (rv.1 : ℝ) < epsilonTube/4; dsimp [R0] at hrv; linarith)
      have hRealRay : Lbar x = Lbar x1 :=
        actual_closed_exterior_normal_ray_constant P.Sigma P.iSigma hBound P.K epsilonTube
          Ejoint hJointFormula Gpolar phi R0 hPolarR Lbar hLbar rr hrrR v x x1 hx0 rfl
      let ya : Outside := ULift.up ⟨anchor v,hvout⟩
      have hya : (outIncl ya).down = x1.val := by
        apply Subtype.ext
        rw [hOutIncl,hJointFormula]
        rfl
      have hRealAnchor : Lbar x1 = L ya := hLbarAgree x1 ya hya
      have hxSmall : x.val ∈ S := by
        change x.val.val ∈ Csmall
        rw [← hyx]
        exact (hCr y).2 (by linarith)
      have hGaugeHere : gauge x.val.val = angleInfinity v.val.1 := by
        rw [← hyx,hGaugePlateau y (hRadiusBound.trans hZeroEps.le)]
      change -(15/16 : ℝ) ≤ Mbar x - gauge x.val.val ∧
        Mbar x - gauge x.val.val ≤ -(1/16 : ℝ)
      rw [hMbarFixed x hxSmall,hGaugeHere,hRealRay,hRealAnchor]
      exact ⟨hlo.le,hhi.le⟩
    obtain ⟨d,hDclosed,hDzero,dSmooth,hDSmooth,hDprotect,hDerror,hSafeSheet⟩ :=
      real_relative_boundary_correction 𝓘(ℝ,SphereChart.E4) O Eclosed Szero Sprotect Nzero
        hEclosed hSzeroClosed hSprotectClosed hNzeroOpen hProtectN hNzeroS ell hStrip

    let PsiRot : C(Z,Circle) :=
      { toFun := fun x => actualCirclePhase (-gauge x.down.val) * PsiSmooth x
        continuous_toFun :=
          (actualCirclePhase_contMDiff.continuous.comp
            ((hGaugeSmooth.continuous.comp
              (continuous_subtype_val.comp continuous_uliftDown)).neg)).mul PsiSmooth.continuous }
    let PsiSafe : C(Z,Circle) :=
      { toFun := fun x => actualCirclePhase (dSmooth x.down - gauge x.down.val) * PsiSmooth x
        continuous_toFun :=
          (actualCirclePhase_contMDiff.continuous.comp
            ((hDSmooth.continuous.comp continuous_uliftDown).sub
              (hGaugeSmooth.continuous.comp
                (continuous_subtype_val.comp continuous_uliftDown)))).mul PsiSmooth.continuous }
    have hGaugeO : ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ) ∞ (fun x : O => gauge x.val) :=
      hGaugeSmooth.contMDiff.comp contMDiff_subtype_val
    have hSafeSmooth : ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
        (fun x : O => PsiSafe (ULift.up x)) := by
      change ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
        (fun x : O => actualCirclePhase (dSmooth x - gauge x.val) * PsiSmooth (ULift.up x))
      exact (actualCirclePhase_contMDiff.comp (hDSmooth.sub hGaugeO)).mul hPsiSmooth
    let Lsafe : C(ExteriorClosed,ℝ) :=
      ⟨fun x => ell x + dSmooth x.val,
        ell.continuous.add (hDSmooth.continuous.comp continuous_subtype_val)⟩
    have hLsafePhase (x : ExteriorClosed) :
        actualCirclePhase (Lsafe x) = PsiSafe (ULift.up x.val) := by
      change actualCirclePhase (Mbar x - gauge x.val.val + dSmooth x.val) =
        actualCirclePhase (dSmooth x.val - gauge x.val.val) * PsiSmooth (ULift.up x.val)
      have hsum : Mbar x - gauge x.val.val + dSmooth x.val =
          (dSmooth x.val - gauge x.val.val) + Mbar x := by ring
      rw [hsum,actualCirclePhase_add]
      exact congrArg (fun z : Circle => actualCirclePhase (dSmooth x.val - gauge x.val.val) * z)
        (hMbar x)
    have hAvoid (x : O) (hx : 1 ≤ ‖x.val‖) : PsiSafe (ULift.up x) ≠ 1 := by
      intro h
      let xe : ExteriorClosed := ⟨x,hx⟩
      exact actualCirclePhase_ne_one_of_negative_sheet (Lsafe xe) (hSafeSheet xe)
        ((hLsafePhase xe).trans h)
    have hProtectE (rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y)
        (hrv : (rv.1 : ℝ) < rho) : (Ejoint rv).down.val ∈ Cprotect := by
      refine ⟨(rv.2.val.1,(rv.1 : ℝ) • rv.2.val.2),⟨?_,?_⟩,?_⟩
      · exact (normalPlane P.Sigma P.iSigma rv.2.val.1).smul_mem _ rv.2.property.1
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos rv.1.property.1,rv.2.property.2,mul_one]
        exact hrv.le
      · exact (hJointFormula rv).symm
    have hGaugeE (rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y)
        (hrv : (rv.1 : ℝ) < rho) : gauge (Ejoint rv).down.val = angleInfinity rv.2.val.1 := by
      rw [hJointFormula]
      apply hGaugePoint
      · exact (normalPlane P.Sigma P.iSigma rv.2.val.1).smul_mem _ rv.2.property.1
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos rv.1.property.1,rv.2.property.2,mul_one]
        linarith
    have hSafeGerm (rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y)
        (hrv : (rv.1 : ℝ) < rho) :
        PsiSafe (Ejoint rv) = actualCirclePhase (-angleInfinity rv.2.val.1) * psi rv.2 := by
      change actualCirclePhase (dSmooth (Ejoint rv).down - gauge (Ejoint rv).down.val) *
        PsiSmooth (Ejoint rv) = _
      rw [hDprotect (Ejoint rv).down (hProtectE rv hrv),hGaugeE rv hrv,zero_sub,
        hNearSmoothPsi rv (by linarith)]
    have hSafeRay (rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y)
        (hrv : (rv.1 : ℝ) < rho) :
        PsiSafe (Ejoint rv) = 1 ↔ rv.2.val.2 = nuInward rv.2.val.1 := by
      rw [hSafeGerm rv hrv]
      obtain ⟨basis,hB0,hB1,hBOri⟩ := hPointBasis rv.2.val.1
      exact actual_rotated_phase_one_iff (normalPlane P.Sigma P.iSigma rv.2.val.1)
        basis (sInfinity rv.2.val.1) (quarterTurn rv.2.val.1 (sInfinity rv.2.val.1))
        rv.2.val.2 rv.2.property.1 hB0 hB1 (hNormalInfinity rv.2.val.1).2
        (hTauNormal rv.2.val.1).2.1 (hTauNormal rv.2.val.1).2.2
        (psi rv.2) (hPsi rv.2) (angleInfinity rv.2.val.1)
    let homRotate : ContinuousMap.Homotopy PsiSmooth PsiRot :=
      { toContinuousMap :=
          { toFun := fun tx => actualCirclePhase (-(tx.1 : ℝ) * gauge tx.2.down.val) * PsiSmooth tx.2
            continuous_toFun :=
              (actualCirclePhase_contMDiff.continuous.comp
                (((continuous_subtype_val.comp continuous_fst).neg).mul
                  (hGaugeSmooth.continuous.comp
                    (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd))))).mul
                      (PsiSmooth.continuous.comp continuous_snd) }
        map_zero_left := by
          intro x
          change actualCirclePhase (-(0 : ℝ) * gauge x.down.val) * PsiSmooth x = PsiSmooth x
          rw [neg_zero,zero_mul,actualCirclePhase_zero,one_mul]
        map_one_left := by
          intro x
          change actualCirclePhase (-(1 : ℝ) * gauge x.down.val) * PsiSmooth x =
            actualCirclePhase (-gauge x.down.val) * PsiSmooth x
          rw [neg_one_mul] }
    let homSafe : ContinuousMap.Homotopy PsiRot PsiSafe :=
      { toContinuousMap :=
          { toFun := fun tx => actualCirclePhase ((tx.1 : ℝ) * dSmooth tx.2.down) * PsiRot tx.2
            continuous_toFun :=
              (actualCirclePhase_contMDiff.continuous.comp
                ((continuous_subtype_val.comp continuous_fst).mul
                  (hDSmooth.continuous.comp (continuous_uliftDown.comp continuous_snd)))).mul
                    (PsiRot.continuous.comp continuous_snd) }
        map_zero_left := by
          intro x
          change actualCirclePhase ((0 : ℝ) * dSmooth x.down) * PsiRot x = PsiRot x
          rw [zero_mul,actualCirclePhase_zero,one_mul]
        map_one_left := by
          intro x
          change actualCirclePhase ((1 : ℝ) * dSmooth x.down) *
            (actualCirclePhase (-gauge x.down.val) * PsiSmooth x) =
              actualCirclePhase (dSmooth x.down - gauge x.down.val) * PsiSmooth x
          rw [one_mul,← mul_assoc,← actualCirclePhase_add,sub_eq_add_neg] }
    have hHomSafeFixed (t : I) (x : Z) (hx : x.down.val ∈ Cprotect) :
        homSafe (t,x) = PsiRot x := by
      change actualCirclePhase ((t : ℝ) * dSmooth x.down) * PsiRot x = PsiRot x
      rw [hDprotect x.down hx,mul_zero,actualCirclePhase_zero,one_mul]
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_START {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_001 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨cSigma,?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_002 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨hM,?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_003 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_011 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨hAgree,mu,F,hEarlier,oN,quarterTurn,R,Ru,?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_019 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨hActions,hDelta,hSign,muG,G,hG,hMuG,hKer,?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_027 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨hGAll,hLocal,epsilonTube,hEpsilonTube,hU,H,hForward,hPi,?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_035 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨hNu,hCoordinates,hZeroSection,hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_043 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨hTimeOne,hRadius,E,hE,hDegree,Q,g,hCorrection,?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_051 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨hEquiv,s0,hs0,hGZero,sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_059 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨hTauSmooth,hTauNormal,hPointBasis,unitNu,hUnitNu,b,hbUnit,psi,?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_067 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨hPsi,phi,hPhi,hPhiZero,hPhiEquiv,hPhaseCompare,Ejoint,hJointFormula,?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_075 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨hAnchor,Djoint,hJointCompare,hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_083 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨hBradial,Gpolar,hGpolar,hGpolarOutside,hom,hHom,hNear,PsiPolar,?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_091 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨hPsiPolar,hNearPsi,hClosedK,hCcompact,hCclosed,hCsubset,hSclosed,hNopen,?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_099 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨hSN,hNS,hNearSmooth,aComplex,haSmooth,haClose,haEq,haNZ,?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_107 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨PsiSmooth,hPsiSmooth,hPsiNorm,hPsiEq,hNearSmoothPsi,homSmooth,hHomLiteral,hHomFixed,?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_115 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨outIncl,hOutIncl,L,hL,push,hPush,angleInfinity,hAngleSmooth,?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_123 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨hAngleContact,hNuSmooth,hNuNormal,hNuInward,delta,hDeltaPos,hDeltaQuarter,hPage,?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_131 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨Lbar,hLbar,hLbarAgree,Mbar,hMbar,hMbarFixed,rho,hRho,?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_139 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨hRhoDelta,hRhoEps,gauge,hGaugeSmooth,hGaugePoint,hGaugeOutside,dSmooth,hDSmooth,?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_147 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨hDprotect,PsiRot,(fun _ => rfl),PsiSafe,hSafeSmooth,(fun _ => rfl),hSafeGerm,hSafeRay,?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_155 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    refine ⟨hAvoid,Lsafe,hLsafePhase,hSafeSheet,homRotate,(fun _ => rfl),homSafe,(fun _ => rfl),?_⟩
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_ASSEMBLY_BEFORE_163 {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    change ∀ (t : I) (x : Z), x.down.val ∈ Cprotect → homSafe (t,x) = PsiRot x
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_FINAL_GOAL_CHANGED {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
    exact hHomSafeFixed
    run_tac do
      liftM <| (show IO Unit from do
        let stamp ← IO.monoMsNow
        let msg := s!"M469_PROGRESS PUBLIC_TACTICS_DONE {stamp}"
        let output ← IO.getStdout
        output.putStrLn msg
        output.flush
        if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
          IO.FS.withFile logPath .append fun log => do
            log.putStrLn msg
            log.flush)
  run_tac do
    liftM <| (show IO Unit from do
      let stamp ← IO.monoMsNow
      let msg := s!"M469_PROGRESS PUBLIC_AUX_RETURNED {stamp}"
      let output ← IO.getStdout
      output.putStrLn msg
      output.flush
      if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
        IO.FS.withFile logPath .append fun log => do
          log.putStrLn msg
          log.flush)

end KnotHolonomy.ProofExecution20261021.Task0304ActualPacketBoundarySafeCircle

run_elab do
  liftM <| (show IO Unit from do
    let stamp ← IO.monoMsNow
    let msg := s!"M469_PROGRESS SOURCE_DONE {stamp}"
    let output ← IO.getStdout
    output.putStrLn msg
    output.flush
    if let some logPath ← IO.getEnv "M469_PROGRESS_FILE" then
      IO.FS.withFile logPath .append fun log => do
        log.putStrLn msg
        log.flush)

