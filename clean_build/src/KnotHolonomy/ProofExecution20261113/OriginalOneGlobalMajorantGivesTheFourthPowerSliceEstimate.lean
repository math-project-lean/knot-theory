import KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual
import KnotHolonomy.ProofExecution20261113.OriginalHalfBallMorreyControlsLiftedTransitions
import KnotHolonomy.ProofExecution20261113.OriginalZeroCarriersAndFourthPowerComparisonSupplyUnforcedSlices
import KnotHolonomy.ProofExecution20261113.OriginalComplementCurvatureIsContinuousAlongAllSmoothNativeVectorFields
import KnotHolonomy.ProofExecution20261113.OriginalVanishingConeRowsAreLiteralFlatnessAndZeroOneForms
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeMeasureSupport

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
open private Raw Smooth Read readFlat BoundedExact from
  KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects
open private Partition Partition.U Partition.cost δ from
  KnotHolonomy.ProofExecution20261113.OriginalOnePartitionControlsBothCovariantDefects
open private Fam from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePolarPatchIsFlatAndSplitsTheParallelJump
open private osc from
  KnotHolonomy.ProofExecution20261113.OriginalAllLiftedTagsGiveOneParallelModel
open private Frame Window Window.i Window.j Window.π Covers from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindow
open private lifted from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindowIndependent
open private Full Room Room.op Room.D₀ Room.projection Rows Rows.mk morrey from
  KnotHolonomy.ProofExecution20261113.OriginalHalfBallMorreyControlsLiftedTransitions
open private readA μ rel rows Sample Sample.mk one_actual_flat_comparison from
  KnotHolonomy.ProofExecution20261113.OriginalTheLiftedTagsControlActualFlatRows
open private row vel Forward from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePulledGaugeControlsAllPhysicalCosts
open private Supply Large Large.region Large.region_open Large.C Large.c Large.nonneg
  Large.factor Large.factor_pos Large.compare finiteOffset finiteOffset.trans
  cost cost_nn pullNorm mulNorm extendNorm major major_nn major_rows major_vel from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual
open MeasureTheory
open scoped ENNReal
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.ProofExecution20261113.OriginalLocalAxisBoundsGiveGlobalBoundsOnTheVerySamePhysicalRows
open KnotHolonomy.ProofExecution20261113.OriginalComplementCurvatureIsContinuousAlongAllSmoothNativeVectorFields
open KnotHolonomy.ProofExecution20261113.OriginalVanishingConeRowsAreLiteralFlatnessAndZeroOneForms
open private OriginalFlatSliceEstimate the_same_sixth_power_estimate_gives_the_fourth_power_estimate from
  KnotHolonomy.ProofExecution20261113.OriginalZeroCarriersAndFourthPowerComparisonSupplyUnforcedSlices

open private WindowData WindowData.left WindowData.right WindowData.C WindowData.nn
  WindowData.speed WindowData.c WindowData.density from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual

namespace KnotHolonomy.ProofExecution20261113.OriginalOneGlobalMajorantGivesTheFourthPowerSliceEstimate

universe u v

open private WindowData.mk from KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual

section

variable {K : Representative} {I : Type u} [Fintype I]
    {ν : ℕ} {ρ : ℍ →L[ℝ] Matrix2} {ψ : Matrix2 →L[ℝ] ℍ}
    {J : I → SmoothConnection K} {A Base : SmoothConnection K}
    {R : I → Set (Complement K)} {g : Fam K I} {M : Complement K → ℝ}

private structure Shared (ν : ℕ) (ψ : Matrix2 →L[ℝ] ℍ) (J : I → SmoothConnection K)
    (R : I → Set (Complement K)) (A : SmoothConnection K)
    (g : Fam K I) (M : Complement K → ℝ) : Prop where
  smooth : ∀ i p, p ∈ R i → Smooth (g i) p ∧ ‖g i p‖ = 1
  mem : MemLp M 6 (μ K ν)
  nn : ∀ p, 0 ≤ M p
  dominates : ∀ i p, major ν (R i) ψ (J i) A (g i) p ≤ M p

private theorem local_comparisons {Γ : I → Type} [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)]
    (hν : 0 < (ν : ℝ)) (h : Read ρ ψ)
    {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) (hs : Supply ψ ε L)
    (H : ∀ i, Large ν ψ (J i) (Γ i))
    (hJ : ∀ i, finiteOffset ν Base (J i) (Large.region (H i))) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
    ∀ (A : SmoothConnection K) (f : Lp Triples 2 (μ K ν)),
      finiteOffset ν A Base univ → (∀ᵐ p ∂μ K ν, f p = spatialRows ν A p) →
      0 < ‖f‖ → ‖f‖ < η →
      ∃ (g : Fam K I) (M : Complement K → ℝ), Shared ν ψ J (fun i => (Large.region (H i))) A g M ∧
        lpNorm M 6 (μ K ν) ≤ D * ‖f‖ := by
  let a (i) := Large.factor (H i) ρ
  let b (i) := cost 6 (Large.c (H i)) * (3 * (Large.C (H i)) * L) * a i
  have ha (i) : 0 ≤ a i := (Large.factor_pos (ρ := ρ) (H i)).le
  have hb (i) : 0 ≤ b i :=
    mul_nonneg (mul_nonneg (cost_nn _ _) (mul_nonneg
      (mul_nonneg (by norm_num) (Large.nonneg (H i))) hL.le)) (ha i)
  let N := (∑ i, a i) + 1
  have hN : 0 < N := add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun i _ => ha i)) one_pos
  refine ⟨ε/N,(∑ i, b i)+1,by positivity,add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg (fun i _ => hb i)) one_pos,?_⟩
  intro A f hA hf h0 ht
  have hc (i : I) : a i * ‖f‖ ≤ ε := by
    have hle : a i ≤ N := (Finset.single_le_sum (fun j _ => ha j)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hle h0.le).trans ((lt_div_iff₀ hN).mp ht).le
  choose g hg hm hn using fun i : I => Large.compare (H i) hν h hs A (finiteOffset.trans hA (hJ i)) f hf h0 (hc i)
  let m (i) := major ν (Large.region (H i)) ψ (J i) A (g i)
  let M := fun p => ∑ i, m i p
  have hm' : MemLp M 6 (μ K ν) := memLp_finsetSum (f := m) Finset.univ (fun i _ => hm i)
  refine ⟨g,M,⟨hg,hm',fun p => Finset.sum_nonneg (f := fun i => m i p) (fun i _ => major_nn p),
    fun i p => Finset.single_le_sum (f := fun j => m j p)
      (fun j _ => major_nn _) (Finset.mem_univ i)⟩,?_⟩
  have he : M = ∑ i, m i := by funext p; rw [Finset.sum_apply]
  rw [he]
  have hsum := lpNorm_sum_le (s := Finset.univ) (f := m) (fun i _ => hm i) (by norm_num)
  refine hsum.trans ((Finset.sum_le_sum (fun i _ => hn i)).trans ?_)
  change ∑ i, b i * ‖f‖ ≤ _
  rw [← Finset.sum_mul,add_mul,one_mul]
  exact le_add_of_nonneg_right h0.le

variable {P : Partition K I} {B : I → Raw K}
    {F : ∀ i, Frame (Partition.U P i) (B i)}

private theorem on_patches (hB : ∀ i, B i = readA ψ (J i))
    (hs : Shared ν ψ J R A g M) (hu : ∀ i, Partition.U P i ⊆ R i) (hA : rel ν A Base) :
    Sample P B ψ ν Base A g (hs.mem.toLp M) ∧ ‖hs.mem.toLp M‖ = lpNorm M 6 (μ K ν) := by
  refine ⟨Sample.mk (fun i p hp => hs.smooth i p (hu i hp)) hA ?_,Lp.norm_toLp _ hs.mem⟩
  filter_upwards [hs.mem.coeFn_toLp] with p hp
  intro k i hi
  rw [hp,hB i]
  exact (major_rows (ν := ν) (ψ := ψ) (J := J i) (A := A) (g := g i) p (hu i hi) k).trans (hs.dominates i p)

namespace SheetCost
variable {w : Window F} {d : Room w} (V : WindowData ν R w d)

private def bound := 2 * (WindowData.C V) * cost 6 (WindowData.c V)

private theorem bound_nn : 0 ≤ (bound V) :=
  mul_nonneg (mul_nonneg (by norm_num) (WindowData.nn V)) (cost_nn _ _)

private theorem on_window (hB : ∀ i, B i = readA ψ (J i)) (ho : ∀ i, IsOpen (R i))
    (hs : Shared ν ψ J R A g M) :
    ∃ Z : Lp ℝ 6 Full, Rows w d (readA ψ A) g Z ∧
      ‖Z‖ ≤ (bound V) * lpNorm M 6 (μ K ν) := by
  have hπ : ContinuousOn (Window.π w) (Room.D₀ d) :=
    fun x hx => (Room.projection d x hx).continuousAt.continuousWithinAt
  obtain ⟨hm,hb⟩ := pullNorm (p := 6) (by norm_num) (by norm_num)
    (hπ.aemeasurable (Room.op d).measurableSet) (WindowData.density V) hs.mem
  have hC : 0 ≤ 2 * (WindowData.C V) := mul_nonneg (by norm_num) (WindowData.nn V)
  obtain ⟨ht,hn⟩ := mulNorm hC hm
  obtain ⟨hu,he⟩ := extendNorm (Room.op d).measurableSet ht
  refine ⟨hu.toLp _,Rows.mk ?_ ?_,?_⟩
  · intro x hx
    refine ⟨hs.smooth (Window.i w) _ ((WindowData.left V) hx),(hs.smooth (Window.j w) _ ((WindowData.right V) hx)).1,?_⟩
    filter_upwards [(ho (Window.j w)).mem_nhds ((WindowData.right V) hx)] with p hp
    exact (hs.smooth (Window.j w) _ hp).2
  · filter_upwards [hu.coeFn_toLp] with x hx
    intro h
    rw [hx,indicator_of_mem h]
    exact ⟨mul_nonneg hC (hs.nn _),fun v => by
      have h1 (i : I) (hi : (Window.π w) x ∈ R i) :
          ‖δ (B i) (readA ψ A) (g i) ((Window.π w) x) (vel (Window.π w) x v)‖ ≤
            (WindowData.C V) * ‖v‖ * M ((Window.π w) x) := by
        rw [hB i]
        exact (major_vel (ν := ν) (ψ := ψ) (J := J i) (A := A) (g := g i) _ hi _ _ ((WindowData.speed V) _ h v)).trans
          (mul_le_mul_of_nonneg_left (hs.dominates i _) (mul_nonneg (WindowData.nn V) (norm_nonneg _)))
      refine (add_le_add (h1 (Window.i w) ((WindowData.left V) h)) (h1 (Window.j w) ((WindowData.right V) h))).trans_eq ?_
      simp only [comp_apply]
      ring⟩
  · rw [Lp.norm_toLp,toReal_eLpNorm,he,hn,bound,mul_assoc (2 * (WindowData.C V)) (cost 6 (WindowData.c V))]
    exact mul_le_mul_of_nonneg_left hb hC

end SheetCost

end

section

variable {K : Representative} {I : Type u} {S : Type v} [Fintype I] [Fintype S]
    {P : Partition K I} {B : I → Raw K}
    {F : ∀ i, Frame (Partition.U P i) (B i)}
    {ν : ℕ} {ρ : ℍ →L[ℝ] Matrix2} {ψ : Matrix2 →L[ℝ] ℍ}

private theorem every_window (J : I → SmoothConnection K)
    (hB : ∀ i, B i = readA ψ (J i))
    (R : I → Set (Complement K)) (ho : ∀ i, IsOpen (R i))
    (w : S → Window F) (hc : Covers w) (d : ∀ s, Room (w s))
    (V : ∀ s, WindowData ν R (w s) (d s)) :
    ∃ D : ℝ, 0 < D ∧
    ∀ (A : SmoothConnection K) (g : Fam K I) (M : Complement K → ℝ),
      Shared ν ψ J R A g M → ∀ t, osc (lifted w hc) g t ≤ D * lpNorm M 6 (μ K ν) := by
  obtain ⟨L,hL,hctl⟩ := morrey w hc d
  let a := (∑ s, (SheetCost.bound (V s))) + 1
  have ha : 0 < a :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun s _ => (SheetCost.bound_nn (V s)))) one_pos
  refine ⟨L*a,mul_pos hL ha,?_⟩
  intro A g M hs t
  rw [mul_assoc]
  refine hctl (readA ψ A) g _ ?_ t
  intro s
  obtain ⟨Z,hZ,hb⟩ := (SheetCost.on_window (V s)) hB ho hs
  have hl : (SheetCost.bound (V s)) ≤ a := (Finset.single_le_sum
    (f := fun j => (SheetCost.bound (V j))) (fun j _ => (SheetCost.bound_nn (V j)))
    (Finset.mem_univ s)).trans (le_add_of_nonneg_right zero_le_one)
  exact ⟨Z,hZ,hb.trans (mul_le_mul_of_nonneg_right hl lpNorm_nonneg)⟩

private def Comparison (ν : ℕ) (Base : SmoothConnection K) :=
  ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧
    ∀ (A : SmoothConnection K) (f : Lp Triples 2 (μ K ν)),
      rel ν A Base → finiteOffset ν A Base univ → (∀ᵐ p ∂μ K ν, f p = spatialRows ν A p) →
      0 < ‖f‖ → ‖f‖ < ε →
      ∃ C : FlatConnection K, rel ν C.val Base ∧ rows ν A C.val (D * ‖f‖)

private theorem from_enlarged_charts {Γ : I → Type} [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)]
    (hν : 0 < (ν : ℝ)) (h : Read ρ ψ)
    {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) (hs : Supply ψ ε L)
    (Base : SmoothConnection K)
    (hex : ∀ C : FlatConnection K, rel ν C.val Base → BoundedExact ν C)
    (J : I → FlatConnection K)
    (hB : ∀ i, B i = readFlat ψ (J i))
    (H : ∀ i, Large ν ψ (J i).val (Γ i))
    (hJ : ∀ i, finiteOffset ν Base (J i).val (Large.region (H i)))
    (hu : ∀ i, Partition.U P i ⊆ (Large.region (H i)))
    (Q : ℝ) (hQ : 0 ≤ Q) (hq : ∀ p k, Partition.cost P p (row ν p k) ≤ Q)
    (w : S → Window F) (hc : Covers w) (d : ∀ s, Room (w s))
    (V : ∀ s, WindowData ν (fun i => (Large.region (H i))) (w s) (d s)) :
    Comparison ν Base := by
  let J' : I → SmoothConnection K := fun i => (J i).val
  have hB' : ∀ i, B i = readA ψ (J' i) := hB
  obtain ⟨η,a,hη,ha,hfields⟩ := local_comparisons (J := J') (Base := Base) hν h hε hL hs H hJ
  obtain ⟨b,hb,hwin⟩ := every_window J' hB' (fun i => (Large.region (H i)))
    (fun i => (Large.region_open (H i))) w hc d V
  let X := (b + 1) * a
  have hX : 0 < X := by unfold X; positivity
  obtain ⟨η',D,hη',hD,hcmp⟩ := one_actual_flat_comparison
    ρ ψ h ν hν Base J hB hex (lifted w hc) Q hQ hq X hX
  refine ⟨min η η',D,lt_min hη hη',hD,?_⟩
  intro A f hrel hA hf h0 ht
  obtain ⟨g,M,hg,hn⟩ := hfields A f hA hf h0 (lt_min_iff.mp ht).1
  obtain ⟨hsm,he⟩ := on_patches (P := P) hB' hg hu hrel
  refine hcmp A ‖f‖ h0 (lt_min_iff.mp ht).2 ⟨g,hg.mem.toLp M,hsm,?_,?_⟩
  · rw [he]
    have hax : a ≤ X := by
      unfold X
      rw [add_mul,one_mul]
      exact le_add_of_nonneg_left (mul_nonneg hb.le ha.le)
    exact hn.trans (mul_le_mul_of_nonneg_right hax h0.le)
  · intro t
    refine (hwin A g M hg t).trans ((mul_le_mul_of_nonneg_left hn hb.le).trans ?_)
    unfold X
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ha.le) h0.le

end

section

variable {K : Representative} {ν : ℕ}

private theorem zero_spatial (hν : 0 < (ν : ℝ)) (A : SmoothConnection K)
    (h : ∀ᵐ p ∂μ K ν, spatialRows ν A p = 0) : ∀ p, spatialRows ν A p = 0 := by
  let _ : (μ K ν).IsOpenPosMeasure := patchedConeMeasure_fullSupport K hν.ne'
  have hc (i : Fin 3) : Continuous (fun p => complementCurvature K A.val p
      (row ν p (coneHodgeFirst i)) (row ν p (coneHodgeSecond i))) :=
    the_same_full_complement_curvature_is_continuous_on_every_pair_of_native_smooth_tangent_sections
      K A _ _ (patchedConeFrame_contMDiff K hν.ne' 1 (coneHodgeFirst i))
        (patchedConeFrame_contMDiff K hν.ne' 1 (coneHodgeSecond i))
  have ht : Continuous (spatialRows ν A) := by
    unfold spatialRows traceRows
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 × Fin 2 × Fin 2 => ℂ)).comp ?_
    apply continuous_pi
    intro j
    exact ((hc j.1).matrix_elem j.2.1 j.2.2).const_smul ((Real.sqrt 2)⁻¹)
  have ha : spatialRows ν A =ᵐ[μ K ν] fun _ => (0 : Triples) := h
  exact fun p => congrFun (Measure.eq_of_ae_eq ha ht continuous_const) p

private theorem sixth (hν : 0 < (ν : ℝ)) (b : SmoothConnection K) (hc : Comparison ν b) :
    @OriginalFlatSliceEstimate K ν b 6 ⟨by norm_num⟩ := by
  obtain ⟨ε,D,hε,hD,hsmall⟩ := hc
  refine ⟨ε,D,hε,hD,?_⟩
  rintro A ⟨M,_,hA⟩ f hf hlt
  by_cases hz : ‖f‖ = 0
  · have he : f = 0 := norm_eq_zero.mp hz
    subst f
    have hz' : ∀ᵐ p ∂μ K ν, spatialRows ν A p = 0 :=
      hf.symm.trans (Lp.coeFn_zero (E := Triples) (p := 2) (μ := μ K ν))
    refine ⟨A,0,zero_spatial hν A hz',?_,by simp⟩
    filter_upwards [Lp.coeFn_zero (E := Triples) (p := 6) (μ := μ K ν)] with p hp
    simpa only [Pi.zero_apply,sub_self] using hp
  have hp : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  have ht := the_same_continuous_smooth_physical_difference_is_bounded_and_square_integrable_from_local_axis_control
    K ν hν A b
  let _ : IsFiniteMeasure (μ K ν) := patchedConeMeasure_isFinite K hν
  have hrel : rel ν A b := MemLp.of_bound ht.1.aestronglyMeasurable M (Eventually.of_forall hA)
  obtain ⟨C,_,a,ha,hn⟩ := hsmall A f hrel ⟨M,fun p _ => hA p⟩ hf hp hlt
  have hflat := the_original_cone_frame_detects_every_matrix_entry_and_both_full_native_curvature_slots
    K ν (Nat.cast_pos.mp hν)
  exact ⟨C.val,a,fun p => (hflat.2.2.2.1 C.val p).2 (C.property p),ha,hn⟩

private theorem fourth (hν : 0 < (ν : ℝ)) (b : SmoothConnection K) (hc : Comparison ν b) :
    OriginalFlatSliceEstimate K ν b 4 :=
  the_same_sixth_power_estimate_gives_the_fourth_power_estimate K ν hν b (sixth hν b hc)

end

theorem fourth_from_enlarged :
    ∀ {K : Representative} {ν : ℕ}, 0 < (ν : ℝ) →
    ∀ Base : SmoothConnection K,
    (∀ C : FlatConnection K, rel ν C.val Base → BoundedExact ν C) →
    ∀ (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), Read ρ ψ →
    ∀ ε L : ℝ, 0 < ε → 0 < L → Supply ψ ε L →
    ∀ {I : Type u} {S : Type v} [Fintype I] [Fintype S]
      {P : Partition K I} {B : I → Raw K} {F : ∀ i, Frame (Partition.U P i) (B i)}
      {Γ : I → Type} [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)]
      (J : I → FlatConnection K), (∀ i, B i = readFlat ψ (J i)) →
    ∀ H : ∀ i, Large ν ψ (J i).val (Γ i),
    (∀ i, finiteOffset ν Base (J i).val (Large.region (H i))) →
    (∀ i, Partition.U P i ⊆ Large.region (H i)) →
    ∀ Q : ℝ, 0 ≤ Q → (∀ p k, Partition.cost P p (row ν p k) ≤ Q) →
    ∀ (w : S → Window F), Covers w →
    ∀ (d : ∀ s, Room (w s)) (C c : S → ℝ),
    (∀ s, MapsTo (Window.π (w s)) (Room.D₀ (d s)) (Large.region (H (Window.i (w s))))) →
    (∀ s, MapsTo (Window.π (w s)) (Room.D₀ (d s)) (Large.region (H (Window.j (w s))))) →
    (∀ s, 0 ≤ C s) →
    (∀ s, Forward ν (Window.π (w s)) (Room.D₀ (d s)) (C s)) →
    (∀ s, Measure.map (Window.π (w s)) (Full.restrict (Room.D₀ (d s))) ≤
      ENNReal.ofReal (c s) • μ K ν) →
    (∃ η D : ℝ, 0 < η ∧ 0 < D ∧
      ∀ (A : SmoothConnection K) (f : Lp Triples 2 (μ K ν)),
        rel ν A Base → finiteOffset ν A Base univ → (∀ᵐ p ∂μ K ν, f p = spatialRows ν A p) →
        0 < ‖f‖ → ‖f‖ < η →
        ∃ C : FlatConnection K, rel ν C.val Base ∧ rows ν A C.val (D * ‖f‖)) ∧
    OriginalFlatSliceEstimate K ν Base 4 := by
  intro K ν hν Base hex ρ ψ h ε L hε hL hs
    I S fi fs P B F Γ grp fin J hB H hJ hu Q hQ hq w hc d C c left right nn speed density
  let V : ∀ s, WindowData ν (fun i => Large.region (H i)) (w s) (d s) :=
    fun s => WindowData.mk (left s) (right s) (C s) (nn s) (speed s) (c s) (density s)
  have cmp := from_enlarged_charts (P := P) (F := F) hν h hε hL hs Base hex J hB
    H hJ hu Q hQ hq w hc d V
  exact ⟨cmp,fourth hν Base cmp⟩

private theorem checkedExpected :
  ∀ {K : Representative} {ν : ℕ}, 0 < (ν : ℝ) →
    ∀ Base : SmoothConnection K,
    (∀ C : FlatConnection K, rel ν C.val Base → BoundedExact ν C) →
    ∀ (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), Read ρ ψ →
    ∀ ε L : ℝ, 0 < ε → 0 < L → Supply ψ ε L →
    ∀ {I : Type u} {S : Type v} [Fintype I] [Fintype S]
      {P : Partition K I} {B : I → Raw K} {F : ∀ i, Frame (Partition.U P i) (B i)}
      {Γ : I → Type} [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)]
      (J : I → FlatConnection K), (∀ i, B i = readFlat ψ (J i)) →
    ∀ H : ∀ i, Large ν ψ (J i).val (Γ i),
    (∀ i, finiteOffset ν Base (J i).val (Large.region (H i))) →
    (∀ i, Partition.U P i ⊆ Large.region (H i)) →
    ∀ Q : ℝ, 0 ≤ Q → (∀ p k, Partition.cost P p (row ν p k) ≤ Q) →
    ∀ (w : S → Window F), Covers w →
    ∀ (d : ∀ s, Room (w s)) (C c : S → ℝ),
    (∀ s, MapsTo (Window.π (w s)) (Room.D₀ (d s)) (Large.region (H (Window.i (w s))))) →
    (∀ s, MapsTo (Window.π (w s)) (Room.D₀ (d s)) (Large.region (H (Window.j (w s))))) →
    (∀ s, 0 ≤ C s) →
    (∀ s, Forward ν (Window.π (w s)) (Room.D₀ (d s)) (C s)) →
    (∀ s, Measure.map (Window.π (w s)) (Full.restrict (Room.D₀ (d s))) ≤
      ENNReal.ofReal (c s) • μ K ν) →
    (∃ η D : ℝ, 0 < η ∧ 0 < D ∧
      ∀ (A : SmoothConnection K) (f : Lp Triples 2 (μ K ν)),
        rel ν A Base → finiteOffset ν A Base univ → (∀ᵐ p ∂μ K ν, f p = spatialRows ν A p) →
        0 < ‖f‖ → ‖f‖ < η →
        ∃ C : FlatConnection K, rel ν C.val Base ∧ rows ν A C.val (D * ‖f‖)) ∧
    OriginalFlatSliceEstimate K ν Base 4 := fourth_from_enlarged.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalOneGlobalMajorantGivesTheFourthPowerSliceEstimate
