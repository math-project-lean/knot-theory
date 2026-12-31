import KnotHolonomy.ProofExecution20261113.OriginalOneGlobalMajorantGivesTheFourthPowerSliceEstimate
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryAndAxisPairsGiveOneFiniteLiftCover

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 780000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Function Manifold Bundle FiberBundle Filter NormedSpace
open scoped Topology Manifold ContDiff Quaternion Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open SingularAnalysis SingularAnalysis.FixedCone SphereIntegration FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
open MeasureTheory
open scoped ENNReal
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism (UnitS3)
open private Smooth Read BoundedExact from
  KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects
open private E Frame.π Frame.smooth from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindow
open private rel from
  KnotHolonomy.ProofExecution20261113.OriginalTheLiftedTagsControlActualFlatRows
open private Large Large.F Large.W Large.region finiteOffset from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual
open private Ambient AxisAt from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual
open private OriginalFlatSliceEstimate from
  KnotHolonomy.ProofExecution20261113.OriginalZeroCarriersAndFourthPowerComparisonSupplyUnforcedSlices
open private Partition Partition.mk Partition.U Partition.cost sum_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalOnePartitionControlsBothCovariantDefects
open private row from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePulledGaugeControlsAllPhysicalCosts
open private Supply supply Large.O Large.orbit Large.C Large.nonneg Large.lower Large.op from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual
open private Comparison from_enlarged_charts fourth from
  KnotHolonomy.ProofExecution20261113.OriginalOneGlobalMajorantGivesTheFourthPowerSliceEstimate
open private active narrow Sheet.w Sheet.d Sheet.v from
  KnotHolonomy.ProofExecution20261113.OriginalScaledCoordinatesGiveActualLiftedSheets
open private inverse_near Provides axis ordinary finite_sheets from
  KnotHolonomy.ProofExecution20261113.OriginalOrdinaryAndAxisPairsGiveOneFiniteLiftCover

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualChartAtEveryPointGivesTheEndEstimate

section

private def β : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩

private def radial (z : E) := β (8 * ‖z‖^2)

private theorem sm_radial : ContDiff ℝ ∞ radial :=
  β.contDiff.comp ((contDiff_const (c := (8 : ℝ))).mul (contDiff_norm_sq (E := E) ℝ))

private theorem radial_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E, ‖z‖ ≤ 1 →
    ∀ v : E, ‖fderiv ℝ radial z v‖ ≤ C * ‖v‖ := by
  have h := sm_radial.continuous_fderiv (by simp)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn h.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro z hz v
  have hm : z ∈ Metric.closedBall (0 : E) 1 := by simpa using hz
  exact ((fderiv ℝ radial z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hC _ hm).trans (le_max_left _ _)) (norm_nonneg _))

private theorem plateau {x : E} (hx : ‖x‖ < 1/4) : radial x = 1 := by
  unfold radial
  apply β.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_of_nonneg (show 0 ≤ 8 * ‖x‖ ^ 2 by positivity)]
  change 8 * ‖x‖ ^ 2 ≤ 1
  nlinarith [norm_nonneg x]

private theorem outside {x : E} (hx : 1/2 ≤ ‖x‖) : radial x = 0 := by
  unfold radial
  apply β.zero_of_le_dist
  rw [dist_zero_right,Real.norm_of_nonneg (show 0 ≤ 8 * ‖x‖ ^ 2 by positivity)]
  change 2 ≤ 8 * ‖x‖ ^ 2
  nlinarith

variable {K : Representative} {ν : ℕ} {ψ : Matrix2 →L[ℝ] ℍ}
    {J : SmoothConnection K} {Γ : Type} [Group Γ]
    (H : Large ν ψ J Γ)

private def near (r : ℝ) := (Frame.π (Large.F H)) '' ((Large.W H) ∩ Metric.ball (0 : E) r)

private def inner := near H (1/4)
private def small := near H (3/4)

private theorem near_open (r : ℝ) : IsOpen (near H r) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨x,hx,rfl⟩
  obtain ⟨s,_,h⟩ := inverse_near (Large.F H) ((Large.W H) ∩ Metric.ball 0 r)
    ((Large.op H).inter Metric.isOpen_ball) (fun _ hz => hz.1.1) x hx
  filter_upwards [h] with p hp
  exact ⟨s p,hp.2.1,hp.1⟩

private theorem same_norm (x y : E) (hx : x ∈ (Large.W H)) (hy : y ∈ (Large.W H))
    (he : (Frame.π (Large.F H)) x = (Frame.π (Large.F H)) y) : ‖x‖ = ‖y‖ := by
  obtain ⟨i,rfl⟩ := (Large.orbit H) x hx y hy he
  exact (((Large.O H) i).norm_map x).symm

private theorem mem_near {x : E} (hx : x ∈ (Large.W H)) (r : ℝ) :
    (Frame.π (Large.F H)) x ∈ near H r ↔ ‖x‖ < r := by
  constructor
  · rintro ⟨y,hy,he⟩
    rw [same_norm H x y hx hy.1 he.symm]
    simpa using hy.2
  · intro h
    exact ⟨x,⟨hx,by simpa using h⟩,rfl⟩

private theorem near_sub (r : ℝ) : near H r ⊆ (Large.region H) :=
  image_mono inter_subset_left

private def Protected := ∀ p : Complement K, p.val ∈ closure (Ambient (small H)) → p ∈ (Large.region H)

open scoped Classical in
private def raw (p : Complement K) :=
  if h : p ∈ (Large.region H) then radial (Classical.choose h) else 0

private theorem raw_range (p : Complement K) : 0 ≤ raw H p ∧ raw H p ≤ 1 := by
  unfold raw
  split_ifs
  · exact ⟨β.nonneg,β.le_one⟩
  · exact ⟨le_rfl,zero_le_one⟩

private theorem read_raw (x : E) (hx : x ∈ (Large.W H)) : raw H ((Frame.π (Large.F H)) x) = radial x := by
  have hp : (Frame.π (Large.F H)) x ∈ (Large.region H) := ⟨x,hx,rfl⟩
  obtain ⟨hy,he⟩ := Classical.choose_spec hp
  rw [raw,dite_eq_left hp]
  unfold radial
  rw [same_norm H _ _ hy hx he]

private theorem raw_one {p : Complement K} (hp : p ∈ inner H) : raw H p = 1 := by
  obtain ⟨x,hx,rfl⟩ := hp
  rw [read_raw H _ hx.1]
  exact plateau (by simpa using hx.2)

private theorem raw_off (hp' : Protected H) (p : Complement K) (hp : p ∉ small H) :
    raw H =ᶠ[𝓝 p] fun _ => 0 := by
  by_cases h : p ∈ (Large.region H)
  · obtain ⟨x,hx,rfl⟩ := h
    have hn : 1/2 < ‖x‖ := by
      have he := mt (mem_near H hx (3/4)).mpr hp
      linarith
    obtain ⟨s,hs,he⟩ := inverse_near (Large.F H) (Large.W H) (Large.op H) inter_subset_left x hx
    have hc : ContinuousAt (fun q => ‖s q‖) ((Frame.π (Large.F H)) x) := he.self_of_nhds.2.2.continuousAt.norm
    have hn' : 1/2 < ‖s ((Frame.π (Large.F H)) x)‖ := by rwa [hs]
    filter_upwards [he,hc.eventually (Ioi_mem_nhds hn')] with q hq hq'
    exact (congrArg (raw H) hq.1.symm).trans ((read_raw H _ hq.2.1).trans (outside (le_of_lt hq')))
  · have ht : p.val ∉ closure (Ambient (small H)) := mt (hp' p) h
    filter_upwards [(continuous_subtype_val : Continuous (Subtype.val : Complement K → UnitS3)).continuousAt.eventually
      (isClosed_closure.isOpen_compl.mem_nhds ht :
        ∀ᶠ u in 𝓝 p.val, u ∉ closure (Ambient (small H)))] with q hq
    by_cases h' : q ∈ (Large.region H)
    · obtain ⟨x,hx,rfl⟩ := h'
      rw [read_raw H _ hx]
      have hm : (Frame.π (Large.F H)) x ∉ small H := fun h =>
        hq (subset_closure (mem_image_of_mem _ h))
      exact outside (by have := mt (mem_near H hx (3/4)).mpr hm; linarith)
    · rw [raw,dite_eq_right h']

private theorem raw_smooth (hp' : Protected H) (p : Complement K) : Smooth (raw H) p := by
  by_cases h : p ∈ small H
  · obtain ⟨x,hx,rfl⟩ := near_sub H (3/4) h
    obtain ⟨s,_,he⟩ := inverse_near (Large.F H) (Large.W H) (Large.op H) inter_subset_left x hx
    apply (sm_radial.contMDiff.contMDiffAt.comp ((Frame.π (Large.F H)) x) he.self_of_nhds.2.2).congr_of_eventuallyEq
    filter_upwards [he] with q hq
    exact (congrArg (raw H) hq.1.symm).trans (read_raw H _ hq.2.1)
  · exact contMDiffAt_const.congr_of_eventuallyEq (raw_off H hp' p h)

private theorem raw_cost (hp' : Protected H) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ p k, ‖mvfderiv (𝓡 3) (raw H) p (row ν p k)‖ ≤ c := by
  obtain ⟨C,hC,hb⟩ := radial_bound
  refine ⟨C * (Large.C H),mul_nonneg hC (Large.nonneg H),?_⟩
  intro p k
  by_cases h : p ∈ small H
  · obtain ⟨x,hx,rfl⟩ := near_sub H (3/4) h
    obtain ⟨v,hv,hn⟩ := (Large.lower H) x hx k
    have he : raw H ∘ (Frame.π (Large.F H)) =ᶠ[𝓝 x] radial :=
      eventually_of_mem ((Large.op H).mem_nhds hx) (read_raw H)
    have ht := mvfderiv_comp_apply x ((raw_smooth H hp' ((Frame.π (Large.F H)) x)).mdifferentiableAt (by simp))
      (((Frame.smooth (Large.F H)) _ hx.1).mdifferentiableAt (by simp)) v
    rw [mvfderiv_eq_fderiv,he.fderiv_eq] at ht
    rw [← hv]
    exact (congrArg norm ht.symm).trans_le
      ((hb x (by simpa using (Metric.ball_subset_closedBall hx.2 : x ∈ Metric.closedBall (0 : E) 1)) v).trans
        (mul_le_mul_of_nonneg_left hn hC))
  · rw [mvfderiv_eq_of_eventuallyEq (𝓡 3) (raw_off H hp' p h),mvfderiv_const]
    simpa using mul_nonneg hC (Large.nonneg H)

end

section

private def S.{u} {K : Representative} {I : Type u} [Fintype I]
    {ν : ℕ} {ψ : Matrix2 →L[ℝ] ℍ} {J : I → SmoothConnection K}
    {Γ : I → Type} [∀ i, Group (Γ i)]
    (H : ∀ i, Large ν ψ (J i) (Γ i)) (p : Complement K) := ∑ i, raw (H i) p
private def weight.{u} {K : Representative} {I : Type u} [Fintype I]
    {ν : ℕ} {ψ : Matrix2 →L[ℝ] ℍ} {J : I → SmoothConnection K}
    {Γ : I → Type} [∀ i, Group (Γ i)]
    (H : ∀ i, Large ν ψ (J i) (Γ i)) (i : I) (p : Complement K) := raw (H i) p / S H p

private theorem one_le.{u} {K : Representative} {I : Type u} [Fintype I]
    {ν : ℕ} {ψ : Matrix2 →L[ℝ] ℍ} {J : I → SmoothConnection K}
    {Γ : I → Type} [∀ i, Group (Γ i)]
    (H : ∀ i, Large ν ψ (J i) (Γ i))
    (hc : ∀ p, ∃ i, p ∈ inner (H i)) (p : Complement K) : 1 ≤ S H p := by
  obtain ⟨i,hi⟩ := hc p
  rw [← raw_one (H i) hi]
  exact Finset.single_le_sum (f := fun i => raw (H i) p)
    (fun j _ => (raw_range (H j) p).1) (Finset.mem_univ i)

private theorem pos.{u} {K : Representative} {I : Type u} [Fintype I]
    {ν : ℕ} {ψ : Matrix2 →L[ℝ] ℍ} {J : I → SmoothConnection K}
    {Γ : I → Type} [∀ i, Group (Γ i)]
    (H : ∀ i, Large ν ψ (J i) (Γ i))
    (hc : ∀ p, ∃ i, p ∈ inner (H i)) (p : Complement K) : 0 < S H p := zero_lt_one.trans_le (one_le H hc p)

private theorem sm_sum.{u} {K : Representative} {I : Type u} [Fintype I]
    {ν : ℕ} {ψ : Matrix2 →L[ℝ] ℍ} {J : I → SmoothConnection K}
    {Γ : I → Type} [∀ i, Group (Γ i)]
    (H : ∀ i, Large ν ψ (J i) (Γ i))
    (hp : ∀ i, Protected (H i)) (p : Complement K) : Smooth (S H) p ∧ ∀ v,
    mvfderiv (𝓡 3) (S H) p v = ∑ i, mvfderiv (𝓡 3) (raw (H i)) p v :=
  sum_smooth (fun i => raw (H i)) Finset.univ (fun i => raw_smooth (H i) (hp i) p)

private theorem sm_weight.{u} {K : Representative} {I : Type u} [Fintype I]
    {ν : ℕ} {ψ : Matrix2 →L[ℝ] ℍ} {J : I → SmoothConnection K}
    {Γ : I → Type} [∀ i, Group (Γ i)]
    (H : ∀ i, Large ν ψ (J i) (Γ i))
    (hp : ∀ i, Protected (H i))
    (hc : ∀ p, ∃ i, p ∈ inner (H i)) (i : I) (p : Complement K) : Smooth (weight H i) p :=
  (raw_smooth (H i) (hp i) p).div₀ (sm_sum H hp p).1 (pos H hc p).ne'

private theorem weight_range.{u} {K : Representative} {I : Type u} [Fintype I]
    {ν : ℕ} {ψ : Matrix2 →L[ℝ] ℍ} {J : I → SmoothConnection K}
    {Γ : I → Type} [∀ i, Group (Γ i)]
    (H : ∀ i, Large ν ψ (J i) (Γ i))
    (hc : ∀ p, ∃ i, p ∈ inner (H i)) (i : I) (p : Complement K) : 0 ≤ weight H i p ∧ weight H i p ≤ 1 :=
  ⟨div_nonneg (raw_range _ _).1 (pos H hc _).le,
    (div_le_one (pos H hc _)).mpr ((raw_range _ _).2.trans (one_le H hc _))⟩

private theorem weight_deriv.{u} {K : Representative} {I : Type u} [Fintype I]
    {ν : ℕ} {ψ : Matrix2 →L[ℝ] ℍ} {J : I → SmoothConnection K}
    {Γ : I → Type} [∀ i, Group (Γ i)]
    (H : ∀ i, Large ν ψ (J i) (Γ i))
    (hp : ∀ i, Protected (H i))
    (hc : ∀ p, ∃ i, p ∈ inner (H i)) (i : I) (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    ‖mvfderiv (𝓡 3) (weight H i) p v‖ ≤
      ‖mvfderiv (𝓡 3) (raw (H i)) p v‖ + ‖mvfderiv (𝓡 3) (S H) p v‖ := by
  have hs : (fun q => S H q * weight H i q) = raw (H i) := by
    funext q
    rw [weight,mul_div_cancel₀ _ (pos H hc q).ne']
  have h := congrArg (fun f : Complement K → ℝ => mvfderiv (𝓡 3) f p v) hs
  change mvfderiv (𝓡 3) (fun q => S H q * weight H i q) p v =
    mvfderiv (𝓡 3) (raw (H i)) p v at h
  rw [mvfderiv_fun_mul ((sm_sum H hp p).1.mdifferentiableAt (by simp))
    ((sm_weight H hp hc i p).mdifferentiableAt (by simp)),_root_.add_apply,
    _root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul] at h
  have hw := weight_range H hc i p
  calc
    _ ≤ S H p * ‖mvfderiv (𝓡 3) (weight H i) p v‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (one_le H hc p)
    _ = ‖S H p * mvfderiv (𝓡 3) (weight H i) p v‖ := by
      rw [norm_mul,Real.norm_of_nonneg (pos H hc _).le]
    _ ≤ _ := by
      rw [eq_sub_of_add_eq h]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul,Real.norm_of_nonneg hw.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hw.2

private def partition.{u} {K : Representative} {I : Type u} [Fintype I]
    {ν : ℕ} {ψ : Matrix2 →L[ℝ] ℍ} {J : I → SmoothConnection K}
    {Γ : I → Type} [∀ i, Group (Γ i)]
    (H : ∀ i, Large ν ψ (J i) (Γ i))
    (hp : ∀ i, Protected (H i)) (hc : ∀ p, ∃ i, p ∈ inner (H i)) : Partition K I := by
  refine Partition.mk (fun i => small (H i)) (fun i => near_open (H i) (3/4))
    ?_ (weight H) (sm_weight H hp hc) (fun i p => (weight_range H hc i p).1) ?_ ?_
  · intro p
    obtain ⟨i,x,hx,he⟩ := hc p
    exact ⟨i,x,⟨hx.1,Metric.ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 3/4) hx.2⟩,he⟩
  · intro p
    unfold weight
    rw [← Finset.sum_div]
    exact div_self (pos H hc p).ne'
  · intro i p ht
    filter_upwards [raw_off (H i) (hp i) p ht] with q hq
    rw [weight,hq,zero_div]

private theorem partition_cost.{u} {K : Representative} {I : Type u} [Fintype I]
    {ν : ℕ} {ψ : Matrix2 →L[ℝ] ℍ} {J : I → SmoothConnection K}
    {Γ : I → Type} [∀ i, Group (Γ i)]
    (H : ∀ i, Large ν ψ (J i) (Γ i))
    (hp : ∀ i, Protected (H i))
    (hc : ∀ p, ∃ i, p ∈ inner (H i)) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ p k, Partition.cost (partition H hp hc) p (row ν p k) ≤ Q := by
  choose c hc' hd using fun i => raw_cost (H i) (hp i)
  let R := ∑ i, c i
  have hR : 0 ≤ R := Finset.sum_nonneg (fun i _ => hc' i)
  refine ⟨∑ i, (c i + R),Finset.sum_nonneg (fun i _ => add_nonneg (hc' i) hR),?_⟩
  intro p k
  have hb : ‖mvfderiv (𝓡 3) (S H) p (row ν p k)‖ ≤ R := by
    rw [(sm_sum H hp _).2]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => hd j p k))
  exact Finset.sum_le_sum (fun j _ => (weight_deriv H hp hc j p (row ν p k)).trans
    (add_le_add (hd j p k) hb))

end

section

variable {K : Representative} {ν : ℕ} {ρ : ℍ →L[ℝ] Matrix2}
    {ψ : Matrix2 →L[ℝ] ℍ} {Base : SmoothConnection K}
    {T : UnitS3 → UnitS3} {Γ : Type} [Group Γ]

private structure Chart (ν : ℕ) (ψ : Matrix2 →L[ℝ] ℍ) (Base : SmoothConnection K)
    (T : UnitS3 → UnitS3) (Γ : Type) [Group Γ] where
  J : FlatConnection K
  H : Large ν ψ J.val Γ
  offset : finiteOffset ν Base J.val (Large.region H)
  protect : Protected H
  connected : IsPreconnected ((Large.W H) ∩ Metric.ball (0 : E) (3/4))
  singular : ∀ q ∈ closure (Ambient (small H)), q ∈ range K → Nonempty (AxisAt H T q)
  core : Set UnitS3
  open_core : IsOpen core
  one : ∀ p : Complement K, p.val ∈ core → p ∈ inner H

private def Available (ν : ℕ) (ψ : Matrix2 →L[ℝ] ℍ) (Base : SmoothConnection K)
    (T : UnitS3 → UnitS3) (Γ : Type) [Group Γ] :=
  ∀ q : UnitS3, ∃ C : Chart ν ψ Base T Γ, q ∈ C.core

private theorem from_points [Fintype Γ] (hν : 0 < (ν : ℝ)) (h : Read ρ ψ)
    {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) (hs : Supply ψ ε L)
    (hex : ∀ C : FlatConnection K, rel ν C.val Base → BoundedExact ν C)
    (ha : Available ν ψ Base T Γ) : Comparison ν Base := by
  classical
  have hcov : univ ⊆ ⋃ C : Chart ν ψ Base T Γ, C.core :=
    fun q _ => mem_iUnion.mpr (ha q)
  obtain ⟨Z,hZ⟩ := isCompact_univ.elim_finite_subcover
    (fun C : Chart ν ψ Base T Γ => C.core) (fun C => C.open_core) hcov
  let I := ↥Z
  let J (i : I) := i.val.J
  let H (i : I) : Large ν ψ (J i).val Γ := i.val.H
  have hp (i : I) : Protected (H i) := i.val.protect
  have hc (p : Complement K) : ∃ i, p ∈ inner (H i) := by
    obtain ⟨c,hc⟩ := mem_iUnion.mp (hZ (mem_univ p.val))
    obtain ⟨hz,hz'⟩ := mem_iUnion.mp hc
    exact ⟨⟨c,hz⟩,c.one p hz'⟩
  let P : Partition K I := partition H hp hc
  obtain ⟨Q,hQ,hq⟩ := partition_cost H hp hc
  have hn (i : I) : IsPreconnected (active P H i) := by
    have he : active P H i = (Large.W (H i)) ∩ Metric.ball (0 : E) (3/4) := by
      ext x
      change x ∈ (Large.W (H i)) ∧ (Frame.π (Large.F (H i))) x ∈ small (H i) ↔
        x ∈ (Large.W (H i)) ∧ x ∈ Metric.ball (0 : E) (3/4)
      refine and_congr_right fun hx => ?_
      rw [Metric.mem_ball,dist_zero_right]
      exact mem_near (H i) hx (3/4)
    rw [he]
    exact i.val.connected
  have hg (i j : I) (q : UnitS3) (hi : q ∈ closure (Ambient (Partition.U P i)))
      (hj : q ∈ closure (Ambient (Partition.U P j))) : Provides H i j q := by
    by_cases hk : q ∈ range K
    · obtain ⟨L⟩ := i.val.singular q hi hk
      obtain ⟨R⟩ := j.val.singular q hj hk
      exact axis (H := H) i j q T L R
    · exact ordinary (H := H) i j (⟨q,hk⟩ : Complement K) (hp i _ hi) (hp j _ hj)
  obtain ⟨V,hV⟩ := finite_sheets hn hg
  exact from_enlarged_charts (P := P) (Γ := fun _ => Γ) (F := narrow hn)
    hν h hε hL hs Base hex J (fun _ => rfl) H (fun i => i.val.offset)
    (fun i => near_sub (H i) (3/4)) Q hQ hq (fun s : V => Sheet.w s.val) hV
    (fun s => Sheet.d s.val) (fun s => Sheet.v s.val)

private theorem to_original_input [Fintype Γ] (hν : 0 < (ν : ℝ))
    (hex : ∀ C : FlatConnection K, rel ν C.val Base → BoundedExact ν C)
    (ha : ∀ (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), Read ρ ψ →
      Available ν ψ Base T Γ) :
    OriginalFlatSliceEstimate K ν Base 4 := by
  obtain ⟨ρ,ψ,h,ε,L,hε,hL,hs⟩ := supply
  exact fourth hν Base (from_points hν h hε hL hs hex (ha ρ ψ h))

end

theorem estimate_from_points :
    ∀ {K : Representative} {ν : ℕ} (Base : SmoothConnection K)
      (T : UnitS3 → UnitS3) (Γ : Type) [Group Γ] [Fintype Γ],
    0 < (ν : ℝ) →
    (∀ C : FlatConnection K, rel ν C.val Base → BoundedExact ν C) →
    (∀ (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), Read ρ ψ →
      ∀ q : UnitS3, ∃ (J : FlatConnection K) (H : Large ν ψ J.val Γ),
        finiteOffset ν Base J.val (Large.region H) ∧
        (∀ p : Complement K, p.val ∈ closure (Ambient
          ((Frame.π (Large.F H)) '' ((Large.W H) ∩ Metric.ball (0 : E) (3/4)))) → p ∈ (Large.region H)) ∧
        IsPreconnected ((Large.W H) ∩ Metric.ball (0 : E) (3/4)) ∧
        (∀ x ∈ closure (Ambient ((Frame.π (Large.F H)) '' ((Large.W H) ∩ Metric.ball (0 : E) (3/4)))),
          x ∈ range K → Nonempty (AxisAt H T x)) ∧
        ∃ core : Set UnitS3, IsOpen core ∧
          (∀ p : Complement K, p.val ∈ core →
            p ∈ (Frame.π (Large.F H)) '' ((Large.W H) ∩ Metric.ball (0 : E) (1/4))) ∧ q ∈ core) →
    OriginalFlatSliceEstimate K ν Base 4 := by
  intro K ν Base T Γ instG instF hν hex ha
  apply to_original_input (T := T) (Γ := Γ) hν hex
  intro ρ ψ h q
  obtain ⟨J,H,ho,hp,hc,hs,U,hu,hi,hq⟩ := ha ρ ψ h q
  exact ⟨⟨J,H,ho,hp,hc,hs,U,hu,hi⟩,hq⟩

private theorem checkedExpected :
  ∀ {K : Representative} {ν : ℕ} (Base : SmoothConnection K)
      (T : UnitS3 → UnitS3) (Γ : Type) [Group Γ] [Fintype Γ],
    0 < (ν : ℝ) →
    (∀ C : FlatConnection K, rel ν C.val Base → BoundedExact ν C) →
    (∀ (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), Read ρ ψ →
      ∀ q : UnitS3, ∃ (J : FlatConnection K) (H : Large ν ψ J.val Γ),
        finiteOffset ν Base J.val (Large.region H) ∧
        (∀ p : Complement K, p.val ∈ closure (Ambient
          ((Frame.π (Large.F H)) '' ((Large.W H) ∩ Metric.ball (0 : E) (3/4)))) → p ∈ (Large.region H)) ∧
        IsPreconnected ((Large.W H) ∩ Metric.ball (0 : E) (3/4)) ∧
        (∀ x ∈ closure (Ambient ((Frame.π (Large.F H)) '' ((Large.W H) ∩ Metric.ball (0 : E) (3/4)))),
          x ∈ range K → Nonempty (AxisAt H T x)) ∧
        ∃ core : Set UnitS3, IsOpen core ∧
          (∀ p : Complement K, p.val ∈ core →
            p ∈ (Frame.π (Large.F H)) '' ((Large.W H) ∩ Metric.ball (0 : E) (1/4))) ∧ q ∈ core) →
    OriginalFlatSliceEstimate K ν Base 4 := estimate_from_points

end KnotHolonomy.ProofExecution20261113.OriginalOneActualChartAtEveryPointGivesTheEndEstimate
