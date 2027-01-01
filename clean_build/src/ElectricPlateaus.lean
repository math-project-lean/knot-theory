import KnotHolonomy.ContractRevision20261030.ActualBoundaryGraphGap
import KnotHolonomy.ContractRevision20261030.ActualElectricCutoffTime
import KnotHolonomy.ContractRevision20261030.WeakClosedGraphTimeEnergy

/-! A common physical time grid for both components of the original electric field.
The localized gap holds before selecting a solution. The forcing estimate is on
the very same carrier, so the two estimates can be used with grouped intervals.
Only the required parts of the archived sources are adapted in this namespace. -/
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
/- Adapted from payload/sources/source_lineage_cp079/payload/root_work/KnotHolonomy/ContractRevision20261030/ActualElectricLocalizedTimeEnergy.lean (source SHA-256 bd746f3ced7f4034b054b7ae461db14ef38b9718acecdcec5f1c562686d6918b). -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter
open scoped Topology InnerProductSpace LinearPMap ENNReal ContDiff

namespace Knot036.Bands.NativeGap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029
open ActualElectricOrthogonalEvolution ActualElectricHilbertTimeL2
open KnotHolonomy.ContractRevision20261030
open ActualBoundaryGraphGap ActualElectricCutoffTime WeakClosedGraphTimeEnergy

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

theorem exists_actualElectricLocalizedTimeEnergy (circle0 : Circle) (side : Bool) :
    ∃ gamma : ℝ, 0 < gamma ∧
      ∀ (hAbelian : EndpointIndexContracts.AbelianBoundary S)
        (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
        (chi : ℝ → ℝ), ContDiff ℝ ∞ chi → HasCompactSupport chi →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        gamma * (eLpNorm (actualElectricCutoffValue S hS u circle0 side chi) 2 volume).toReal ≤
          (eLpNorm (actualElectricCutoffForcing S hS u circle0 side chi) 2 volume).toReal := by
  obtain ⟨gamma,hgamma,hgap⟩ := actualNativeClosedConeHessian_gap S hS circle0 side
  refine ⟨gamma,hgamma,?_⟩
  intro hAbelian u chi hchi hc htail
  let E := H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)
  let T : E →ₗ.[ℝ] E := nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1) circle0 (S.boundary side).val
    (S.boundary side).property.1 (S.boundary side).property.2
  let kernel : Submodule ℝ E := T.graph.comap (LinearMap.inl ℝ E E)
  let G : Submodule ℝ (E × E) := T.graph ⊓ kernelᗮ.comap (LinearMap.fst ℝ E E)
  have hT : IsClosed (T.graph : Set (E × E)) := nativeClosedConeHessian_isClosed _ _ _ _ _ _
  have hG : IsClosed (G : Set (E × E)) :=
    hT.inter (kernel.isClosed_orthogonal.preimage continuous_fst)
  have hTsym : T.IsFormalAdjoint T := nativeClosedConeHessian_symmetric _ _ _ _ _ _
  have hsym : ∀ a b c d : E, (a,b) ∈ G → (c,d) ∈ G →
      inner ℝ b c = inner ℝ a d := by
    intro a b c d hab hcd
    obtain ⟨x,hx,hTx⟩ := T.mem_graph_iff.mp hab.1
    obtain ⟨y,hy,hTy⟩ := T.mem_graph_iff.mp hcd.1
    simpa only [hx,hy,hTx,hTy] using hTsym x y
  have hgapG (a b : E) (hab : (a,b) ∈ G) : gamma * ‖a‖ ≤ ‖b‖ := by
    apply hgap a b hab.1
    intro z hz
    have hh : inner ℝ z a = 0 := hab.2 z hz
    rwa [real_inner_comm] at hh
  have hpair : ∀ᵐ t ∂(volume : Measure ℝ),
      (actualElectricCutoffValue S hS u circle0 side chi t,
        actualElectricCutoffOutput S hS hAbelian u circle0 side chi t) ∈ G := by
    filter_upwards [actualElectricCutoff_pair_minimal_ae S hS hAbelian u circle0 side chi htail]
      with t ht
    refine ⟨ht,?_⟩
    intro z hz
    rw [real_inner_comm]
    exact actualElectricCutoff_kernel_pairing_zero S hS u circle0 side chi htail t z hz
  obtain ⟨hU2,hZ2,hF2,hcU,hcZ,hcF⟩ :=
    actualElectricCutoff_fields_memLp_compact S hS hAbelian u circle0 side chi hchi hc htail
  exact weak_closedGraph_gap_energy G hG hsym gamma (if side then 1 else -1)
    hgamma.le (by cases side <;> norm_num) hgapG _ _ _ hpair hU2 hZ2 hF2 hcU hcZ hcF
    (actualElectricCutoff_weak_forced S hS hAbelian u circle0 side chi hchi hc htail)

/-- The form needed by coarse bands, on the ORIGINAL positive-time
carrier and measure. The cutoff commutator is kept explicitly. -/
theorem exists_actualElectricLocalizedBandEstimate (circle0 : Circle) (side : Bool) :
    ∃ gamma : ℝ, 0 < gamma ∧
      ∀ (hAbelian : EndpointIndexContracts.AbelianBoundary S)
        (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
        (chi : ℝ → ℝ), ContDiff ℝ ∞ chi → HasCompactSupport chi →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        gamma * (eLpNorm (fun t => chi t.val •
          actualNativeElectricOrthogonalComponent S hS u circle0 side t) 2 nativeEndTailTimeMeasure).toReal ≤
        (eLpNorm (fun t => chi t.val • actualNativeElectricOrthogonalForcing S hS u circle0 side t)
          2 nativeEndTailTimeMeasure).toReal +
        (eLpNorm (fun t => deriv chi t.val • actualNativeElectricOrthogonalComponent S hS u circle0 side t)
          2 nativeEndTailTimeMeasure).toReal := by
  obtain ⟨gamma,hgamma,he⟩ := exists_actualElectricLocalizedTimeEnergy S hS circle0 side
  refine ⟨gamma,hgamma,?_⟩
  intro hAbelian u chi hchi hc htail
  let W := actualNativeElectricOrthogonalComponent S hS u circle0 side
  let Q := actualNativeElectricOrthogonalForcing S hS u circle0 side
  have hWQ := actualNativeElectricOrthogonal_fields_memLp_two S hS hAbelian u circle0 side
  have hWU := originalTimeCutoff_memLp_norm chi hchi.continuous hc htail W hWQ.1
  have hQU := originalTimeCutoff_memLp_norm chi hchi.continuous hc htail Q hWQ.2
  have hdWU := originalTimeCutoff_memLp_norm (deriv chi) (hchi.continuous_deriv (by simp)) hc.deriv
    (tsupport_deriv_subset.trans htail) W hWQ.1
  have hbound := he hAbelian u chi hchi hc htail
  change gamma * (eLpNorm (originalTimeCutoff chi W) 2 volume).toReal ≤
    (eLpNorm (originalTimeCutoff chi Q + originalTimeCutoff (deriv chi) W) 2 volume).toReal at hbound
  have htri := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hQU.1.eLpNorm_ne_top,hdWU.1.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (f := originalTimeCutoff chi Q)
      (g := originalTimeCutoff (deriv chi) W) (p := 2) (μ := volume) (by norm_num))
  rw [ENNReal.toReal_add hQU.1.eLpNorm_ne_top hdWU.1.eLpNorm_ne_top] at htri
  have hfinal := hbound.trans htri
  rw [hWU.2,hQU.2,hdWU.2] at hfinal
  exact hfinal

#print axioms exists_actualElectricLocalizedTimeEnergy
#print axioms exists_actualElectricLocalizedBandEstimate
end Knot036.Bands.NativeGap
end

/- Adapted from payload/sources/source_lineage_cp079/payload/agent_work/ordinary/KnotHolonomy/ContractRevision20261030/ActualElectricForcingTimeBands.lean (source SHA-256 22ccbd1d46da264bbf000bad8cde953b5063c1cf9698edd0f2500fa5d1753c7c). -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal

namespace Knot036.Bands.Grid
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029
open ActualRegularBandCutoff ActualRegularBandCore ActualWeakEndBandTime

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hRegular : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
    S (fun _ => True))

def actualElectricForcingTimeBand (side : Bool) (n : ℕ) (t : ℝ) : ℝ :=
  bandBump (max (S.delta false) (S.delta true))
    (-(S.delta side) * t + (actualBandStart S hS hRegular + n))

def actualElectricForcingBandPlateau (side : Bool) (n : ℕ) : Set Completion.PositiveTime :=
  (Subtype.val : Completion.PositiveTime → ℝ) ⁻¹'
    Icc ((actualBandStart S hS hRegular + n + max (S.delta false) (S.delta true) + 3/2) /
      S.delta side)
      ((actualBandStart S hS hRegular + n + max (S.delta false) (S.delta true) + 5/2) /
        S.delta side)

theorem actualElectricForcingTimeBand_contDiff (side : Bool) (n : ℕ) :
    ContDiff ℝ ∞ (actualElectricForcingTimeBand S hS hRegular side n) :=
  (bandBump_contDiff _).comp ((contDiff_const.mul contDiff_id).add contDiff_const)

theorem actualElectricForcingTimeBand_range (side : Bool) (n : ℕ) (t : ℝ) :
    0 ≤ actualElectricForcingTimeBand S hS hRegular side n t ∧
      actualElectricForcingTimeBand S hS hRegular side n t ≤ 1 :=
  ⟨ContDiffBump.nonneg _, ContDiffBump.le_one _⟩

theorem actualElectricForcingTimeBand_product_end
    (side : Bool) (n : ℕ) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualRegularBand S (phi := S.weight) (max (S.delta false) (S.delta true))
      (actualBandStart S hS hRegular + n) (nativeProductEndPoint S.completion side p) =
        actualElectricForcingTimeBand S hS hRegular side n p.2.val :=
  actualRegularBand_product_end S hRegular side p ht _

theorem actualElectricForcingBandPlateau_measurable (side : Bool) (n : ℕ) :
    MeasurableSet (actualElectricForcingBandPlateau S hS hRegular side n) :=
  measurable_subtype_coe measurableSet_Icc

theorem actualElectricForcingBandPlateau_one
    (side : Bool) (n : ℕ) (t : Completion.PositiveTime)
    (ht : t ∈ actualElectricForcingBandPlateau S hS hRegular side n) :
    actualElectricForcingTimeBand S hS hRegular side n t.val = 1 := by
  have hd : 0 < S.delta side := hRegular.1.2.2.1 side trivial
  have hl := (div_le_iff₀ hd).mp ht.1
  have hu := (le_div_iff₀ hd).mp ht.2
  apply (bandBump _).one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq]
  change |-(S.delta side) * t.val + (actualBandStart S hS hRegular + n) -
    (-max (S.delta false) (S.delta true)-2)| ≤ 1/2
  apply abs_le.mpr
  constructor <;> nlinarith


def origin (side : Bool) : ℝ :=
  (actualBandStart S hS hRegular + max (S.delta false) (S.delta true) + 3/2)/S.delta side

theorem origin_gt (side : Bool) : 1 < origin S hS hRegular side := by
  have hd : 0 < S.delta side := hRegular.1.2.2.1 side trivial
  have hM : S.delta side ≤ max (S.delta false) (S.delta true) := by
    cases side
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact (lt_div_iff₀ hd).mpr (by linarith only [hM, actualBandStart_nonneg S hS hRegular])

theorem plateau_interval (side : Bool) (n : ℕ) :
    actualElectricForcingBandPlateau S hS hRegular side n =
      (Subtype.val : Completion.PositiveTime → ℝ) ⁻¹'
        Icc (origin S hS hRegular side + n * (1 / S.delta side))
          (origin S hS hRegular side + ((n : ℝ)+1) * (1 / S.delta side)) := by
  unfold actualElectricForcingBandPlateau origin
  apply congrArg (fun A : Set ℝ => (Subtype.val : Completion.PositiveTime → ℝ) ⁻¹' A)
  congr 1 <;> ring

#print axioms origin_gt
#print axioms plateau_interval
end Knot036.Bands.Grid
end

/- Adapted from payload/sources/source_lineage_cp079/payload/agent_work/ordinary/KnotHolonomy/ContractRevision20261030/ActualElectricForcingBandL2.lean (source SHA-256 2d50e4af85422e474f1ce0ad80b04a037ccc8c0e441737708af4e604b7fb36a5). -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter Manifold Bundle
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace

namespace Knot036.Bands.NativeForcing
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ContractRevision20261029
open ProductL2SliceNorm ProductL2SliceHilbert ProductL2SliceConvergence

private theorem realForm_norm_le_sum (v : RealForm) : ‖v‖ ≤ ∑ j : Fin 4, ‖v j‖ := by
  have he : v = ∑ j : Fin 4, PiLp.single 2 j (v j) := by
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_sum,PiLp.ofLp_single,Finset.univ_sum_single]
  calc
    ‖v‖ = ‖∑ j : Fin 4, PiLp.single 2 j (v j)‖ := congrArg norm he
    _ ≤ ∑ j : Fin 4, ‖PiLp.single (β := fun _ : Fin 4 => HilbertSU2) 2 j (v j)‖ :=
      norm_sum_le Finset.univ (fun j => PiLp.single (β := fun _ : Fin 4 => HilbertSU2) 2 j (v j))
    _ = _ := by simp only [PiLp.norm_single]

private theorem productL2Slice_memLp_norm
    {X T V : Type*} [MeasurableSpace X] [MeasurableSpace T]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (mu : Measure X) (eta : Measure T) [SFinite mu] [SFinite eta]
    [TopologicalSpace.SeparableSpace (Lp V 2 mu)]
    {f : X × T → V} (hf : MemLp f 2 (mu.prod eta)) :
    MemLp (productL2Slice mu f) 2 eta ∧
      eLpNorm (productL2Slice mu f) 2 eta = eLpNorm f 2 (mu.prod eta) := by
  have hN := productSliceL2Norm_memLp_two mu eta hf
  have hnorm : ∀ᵐ t ∂eta, ‖productL2Slice mu f t‖ = productSliceL2Norm mu f t := by
    filter_upwards [productL2Slice_norm_ae mu eta hf,
      productSliceL2Norm_eq_lpNorm_ae mu eta hf] with t ht he
    exact ht.trans he.symm
  have hm : MemLp (productL2Slice mu f) 2 eta :=
    hN.mono' (productL2Slice_aestronglyMeasurable mu eta hf) (hnorm.mono (fun _ h => h.le))
  refine ⟨hm,?_⟩
  calc
    _ = eLpNorm (productSliceL2Norm mu f) 2 eta := by
      apply eLpNorm_congr_norm_ae hm.aestronglyMeasurable hN.aestronglyMeasurable
      filter_upwards [hnorm] with t ht
      rw [ht,Real.norm_of_nonneg (productSliceL2Norm_nonneg mu f t)]
    _ = _ := productSliceL2Norm_eLpNorm_two mu eta hf

private theorem productL2Slice_time_smul_ae
    {X T V : Type*} [MeasurableSpace X] [MeasurableSpace T]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (mu : Measure X) (eta : Measure T) [SFinite mu] [SFinite eta]
    {f : X × T → V} (hf : MemLp f 2 (mu.prod eta)) (b : T → ℝ) :
    productL2Slice mu (fun p => b p.2 • f p) =ᵐ[eta]
      (fun t => b t • productL2Slice mu f t) := by
  filter_upwards [product_memLp_two_slices mu eta hf] with t ht
  rw [productL2Slice_eq mu (ht.const_smul (b t)),productL2Slice_eq mu ht]
  exact MemLp.toLp_const_smul (b t) ht

private theorem eLpNorm_restrict_le_cutoff
    {T V : Type*} [MeasurableSpace T] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (eta : Measure T) (q : T → V) (b : T → ℝ) (P : Set T)
    (hP : MeasurableSet P) (hb : ∀ t ∈ P, b t = 1) :
    eLpNorm q 2 (eta.restrict P) ≤ eLpNorm (fun t => b t • q t) 2 eta := by
  have he : q =ᵐ[eta.restrict P] (fun t => b t • q t) := by
    filter_upwards [ae_restrict_mem hP] with t ht
    rw [hb t ht,one_smul]
  rw [eLpNorm_congr_ae he]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualRegularBandCore ActualWeakEndBandForcing ActualWeakEndBandTime
open ActualWeakEndProductEnergy ActualWeakEndFirstJetL2 ActualWeakEndTimeForcing
open ActualElectricNativeForcedEvolution ActualElectricOrthogonalEvolution ActualElectricHilbertTimeL2
open NativeClosedHessianKernelProjection NativeConeHilbertSeparable
open Knot036.Bands.Grid

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hRegular : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
    S (fun _ => True))

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- All four original rows, including C123, are retained. -/
theorem actualNativeElectricBianchiForcing_norm_le_envelope
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    ‖actualNativeElectricBianchiForcing S hS u z0 side p‖ ≤
      1536 * actualWeakBianchiEnvelope S hS u (nativeProductEndPoint S.completion side p) := by
  have hj (j : Fin 4) : ‖actualNativeElectricBianchiForcing S hS u z0 side p j‖ ≤
      384 * actualWeakBianchiEnvelope S hS u (nativeProductEndPoint S.completion side p) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact actualEndBianchiCommutator_norm_le S hS u z0 side 1 2 3 p ht
    · have h := actualEndBianchiCommutator_norm_le S hS u z0 side 0
        (coneHodgeFirst i).succ (coneHodgeSecond i).succ p ht
      cases side <;> simpa only [actualNativeElectricBianchiForcing,WithLp.ofLp_toLp,
        Fin.cases_succ,Bool.false_eq_true,ite_false,ite_true,one_smul,neg_one_smul,norm_neg] using h
  calc
    _ ≤ ∑ j : Fin 4, ‖actualNativeElectricBianchiForcing S hS u z0 side p j‖ :=
      realForm_norm_le_sum _
    _ ≤ ∑ _j : Fin 4,
        384 * actualWeakBianchiEnvelope S hS u (nativeProductEndPoint S.completion side p) :=
      Finset.sum_le_sum (fun j _ => hj j)
    _ = _ := by norm_num [Finset.sum_const,nsmul_eq_mul] <;> ring

/-- Exact original Hilbert time-band L2, bounded by the already proved
same physical aF-envelope band.  The band and its start precede u. -/
theorem originalRegular_actualForcingBand_memLp_bound
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (n : ℕ) :
    MemLp (fun t => actualElectricForcingTimeBand S hS hRegular side n t.val •
      actualNativeElectricForcingSliceHilbert S hS u z0 side t) 2 nativeEndTailTimeMeasure ∧
      (eLpNorm (fun t => actualElectricForcingTimeBand S hS hRegular side n t.val •
        actualNativeElectricForcingSliceHilbert S hS u z0 side t) 2 nativeEndTailTimeMeasure).toReal ≤
        1536 * (eLpNorm (actualBandBianchiEnvelope S hS (delta := S.delta) (phi := S.weight) u
          (actualBandStart S hS hRegular+n)) 2 S.measure).toReal := by
  letI := nativeConeHilbert_separable (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1)
  let mu := patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)
  let eta := nativeEndTailTimeMeasure
  let b := actualElectricForcingTimeBand S hS hRegular side n
  let Q := actualNativeElectricBianchiForcing S hS u z0 side
  let G := actualBandBianchiEnvelope S hS (delta := S.delta) (phi := S.weight) u
    (actualBandStart S hS hRegular+n)
  let g := G ∘ nativeProductEndPoint S.completion side
  let f := fun p : NativeEndProduct K side => b p.2.val • Q p
  have hQ : MemLp Q 2 (mu.prod eta) := actualNativeElectricBianchiForcing_memLp_two S hS hAbelian u z0 side
  have hG : MemLp G 2 S.measure := actualBandBianchiEnvelope_memLp_two S hS hRegular hAbelian u _
    (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hg : MemLp g 2 (mu.prod eta) := actualWeakEnd_memLp S hS z0 side _ _ hG
  have hb : Measurable (fun p : NativeEndProduct K side => b p.2.val) :=
    (actualElectricForcingTimeBand_contDiff S hS hRegular side n).continuous.measurable.comp
      (measurable_subtype_coe.comp measurable_snd)
  have hfm : AEStronglyMeasurable f (mu.prod eta) := hb.aestronglyMeasurable.smul hQ.aestronglyMeasurable
  have htime : ∀ᵐ p ∂mu.prod eta, 1 < p.2.val :=
    Measure.quasiMeasurePreserving_snd.ae nativeEndTailTime_gt_one
  have hdom : ∀ᵐ p ∂mu.prod eta, ‖f p‖ ≤ 1536 * ‖g p‖ := by
    filter_upwards [htime] with p hp
    have hb0 := (actualElectricForcingTimeBand_range S hS hRegular side n p.2.val).1
    have hg0 : 0 ≤ g p := actualBandBianchiEnvelope_nonneg S hS u _ _
    have he : g p = b p.2.val *
        actualWeakBianchiEnvelope S hS u (nativeProductEndPoint S.completion side p) := by
      dsimp only [g,G,Function.comp_apply]
      rw [actualBandBianchiEnvelope,actualElectricForcingTimeBand_product_end S hS hRegular side n p hp]
    change ‖b p.2.val • Q p‖ ≤ 1536 * ‖g p‖
    rw [norm_smul,Real.norm_of_nonneg hb0,Real.norm_of_nonneg hg0,he]
    have h := mul_le_mul_of_nonneg_left
      (actualNativeElectricBianchiForcing_norm_le_envelope S hS u z0 side p hp) hb0
    dsimp only [Q]
    nlinarith
  have hf : MemLp f 2 (mu.prod eta) := by
    apply (hg.const_mul (1536 : ℝ)).mono hfm
    filter_upwards [hdom] with p hp
    simpa only [norm_mul,show ‖(1536 : ℝ)‖ = 1536 by norm_num] using hp
  have hfg := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hfm hdom 2
  have hgn : eLpNorm g 2 (mu.prod eta) ≤ eLpNorm G 2 S.measure := by
    have hmp := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData
      hS.metric S.measure hS.volume z0 side
    change eLpNorm (_ ∘ nativeProductEndPoint S.completion side) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) ≤ _
    rw [eLpNorm_comp_measurePreserving hG.aestronglyMeasurable.restrict hmp]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hbound := hfg.trans (_root_.mul_le_mul_right hgn (ENNReal.ofReal 1536))
  obtain ⟨hsl,hnorm⟩ := productL2Slice_memLp_norm mu eta hf
  have he := productL2Slice_time_smul_ae mu eta hQ (fun t => b t.val)
  have hband : MemLp (fun t => b t.val • productL2Slice mu Q t) 2 eta :=
    (memLp_congr_ae he).mp hsl
  have hn : eLpNorm (fun t => b t.val • productL2Slice mu Q t) 2 eta = eLpNorm f 2 (mu.prod eta) :=
    (eLpNorm_congr_ae he).symm.trans hnorm
  refine ⟨hband,?_⟩
  change (eLpNorm (fun t => b t.val • productL2Slice mu Q t) 2 eta).toReal ≤ _
  rw [hn]
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.ne) hbound
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1536)] using hr

theorem originalRegular_actualForcingBand_L2_summable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    Summable (fun n : ℕ => (eLpNorm (fun t =>
      actualElectricForcingTimeBand S hS hRegular side n t.val •
        actualNativeElectricForcingSliceHilbert S hS u z0 side t) 2 nativeEndTailTimeMeasure).toReal) := by
  exact Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
    (fun n => (originalRegular_actualForcingBand_memLp_bound S hS hRegular hAbelian u z0 side n).2)
    ((actualBandBianchiEnvelope_L2_norm_summable S hS hRegular hAbelian u).mul_left 1536)

theorem actualNativeElectricOrthogonalForcing_norm_le
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime) :
    ‖actualNativeElectricOrthogonalForcing S hS u z0 side t‖ ≤
      2 * ‖actualNativeElectricForcingSliceHilbert S hS u z0 side t‖ := by
  have hp := nativeClosedHessianKernelProjection_norm_le (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
    (S.boundary side).property.1 (S.boundary side).property.2
    (actualNativeElectricForcingSliceHilbert S hS u z0 side t)
  unfold actualNativeElectricOrthogonalForcing
  exact (norm_sub_le _ _).trans (by linarith)

theorem originalRegular_actualOrthogonalForcingBand_memLp_bound
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (n : ℕ) :
    MemLp (fun t => actualElectricForcingTimeBand S hS hRegular side n t.val •
      actualNativeElectricOrthogonalForcing S hS u z0 side t) 2 nativeEndTailTimeMeasure ∧
      (eLpNorm (fun t => actualElectricForcingTimeBand S hS hRegular side n t.val •
        actualNativeElectricOrthogonalForcing S hS u z0 side t) 2 nativeEndTailTimeMeasure).toReal ≤
        2 * (eLpNorm (fun t => actualElectricForcingTimeBand S hS hRegular side n t.val •
          actualNativeElectricForcingSliceHilbert S hS u z0 side t) 2 nativeEndTailTimeMeasure).toReal := by
  let b := actualElectricForcingTimeBand S hS hRegular side n
  let Q := actualNativeElectricForcingSliceHilbert S hS u z0 side
  let R := actualNativeElectricOrthogonalForcing S hS u z0 side
  have hQ := (originalRegular_actualForcingBand_memLp_bound S hS hRegular hAbelian u z0 side n).1
  have hRm := (actualNativeElectricOrthogonal_fields_memLp_two S hS hAbelian u z0 side).2.aestronglyMeasurable
  have hb : Measurable (fun t : Completion.PositiveTime => b t.val) :=
    (actualElectricForcingTimeBand_contDiff S hS hRegular side n).continuous.measurable.comp measurable_subtype_coe
  have hm : AEStronglyMeasurable (fun t => b t.val • R t) nativeEndTailTimeMeasure :=
    hb.aestronglyMeasurable.smul hRm
  have hdom : ∀ᵐ t ∂nativeEndTailTimeMeasure,
      ‖b t.val • R t‖ ≤ 2 * ‖b t.val • Q t‖ := by
    filter_upwards with t
    rw [norm_smul,norm_smul]
    have h := mul_le_mul_of_nonneg_left (actualNativeElectricOrthogonalForcing_norm_le S hS u z0 side t)
      (norm_nonneg (b t.val))
    dsimp only [R,Q]
    nlinarith
  have hR : MemLp (fun t => b t.val • R t) 2 nativeEndTailTimeMeasure := by
    apply (hQ.const_smul (2 : ℝ)).mono hm
    filter_upwards [hdom] with t ht
    change ‖b t.val • R t‖ ≤ ‖(2 : ℝ) • (b t.val • Q t)‖
    simpa only [norm_smul,show ‖(2 : ℝ)‖ = 2 by norm_num] using ht
  refine ⟨hR,?_⟩
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hdom 2
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ.ne) h
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] using hr

theorem originalRegular_actualOrthogonalForcingBand_L2_summable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    Summable (fun n : ℕ => (eLpNorm (fun t =>
      actualElectricForcingTimeBand S hS hRegular side n t.val •
        actualNativeElectricOrthogonalForcing S hS u z0 side t) 2 nativeEndTailTimeMeasure).toReal) := by
  exact Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
    (fun n => (originalRegular_actualOrthogonalForcingBand_memLp_bound S hS hRegular hAbelian u z0 side n).2)
    ((originalRegular_actualForcingBand_L2_summable S hS hRegular hAbelian u z0 side).mul_left 2)

/-- Unweighted restrictions of the SAME full Q and Q-perp to consecutive
native plateau intervals.  This is the actual forcing input for finite
coarse-band grouping; it is stronger than bare Bochner L1. -/
theorem originalRegular_actualForcingPlateau_L2_summable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    Summable (fun n : ℕ => (eLpNorm (actualNativeElectricForcingSliceHilbert S hS u z0 side)
      2 (nativeEndTailTimeMeasure.restrict (actualElectricForcingBandPlateau S hS hRegular side n))).toReal) ∧
    Summable (fun n : ℕ => (eLpNorm (actualNativeElectricOrthogonalForcing S hS u z0 side)
      2 (nativeEndTailTimeMeasure.restrict (actualElectricForcingBandPlateau S hS hRegular side n))).toReal) := by
  constructor
  · apply Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) _
      (originalRegular_actualForcingBand_L2_summable S hS hRegular hAbelian u z0 side)
    intro n
    exact ENNReal.toReal_mono
      (originalRegular_actualForcingBand_memLp_bound S hS hRegular hAbelian u z0 side n).1.ne
      (eLpNorm_restrict_le_cutoff nativeEndTailTimeMeasure _
        (fun t => actualElectricForcingTimeBand S hS hRegular side n t.val) _
        (actualElectricForcingBandPlateau_measurable S hS hRegular side n)
        (actualElectricForcingBandPlateau_one S hS hRegular side n))
  · apply Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) _
      (originalRegular_actualOrthogonalForcingBand_L2_summable S hS hRegular hAbelian u z0 side)
    intro n
    exact ENNReal.toReal_mono
      (originalRegular_actualOrthogonalForcingBand_memLp_bound S hS hRegular hAbelian u z0 side n).1.ne
      (eLpNorm_restrict_le_cutoff nativeEndTailTimeMeasure _
        (fun t => actualElectricForcingTimeBand S hS hRegular side n t.val) _
        (actualElectricForcingBandPlateau_measurable S hS hRegular side n)
        (actualElectricForcingBandPlateau_one S hS hRegular side n))

#print axioms actualNativeElectricBianchiForcing_norm_le_envelope
#print axioms originalRegular_actualForcingBand_L2_summable
#print axioms originalRegular_actualOrthogonalForcingBand_L2_summable
#print axioms originalRegular_actualForcingPlateau_L2_summable
end Knot036.Bands.NativeForcing
end
