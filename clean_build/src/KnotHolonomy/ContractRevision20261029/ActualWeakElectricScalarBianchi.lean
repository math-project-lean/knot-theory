import KnotHolonomy.ContractRevision20261029.ActualASDCurvatureJetRows
import KnotHolonomy.ContractRevision20261029.ActualElectricNativeMaximal

set_option maxHeartbeats 8000000

set_option maxRecDepth 8192

/-! Spatial Bianchi supplies the scalar output of the SAME actual
electric Hessian. ASD is passed from the proved original ASD core in
the full H2 norm to the already fixed canonical first weak derivative.
No pointwise differentiability of rough F and no zero-divergence input
are used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff BigOperators ENNReal Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualWeakElectricScalarBianchi
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261020.NativeProductEndTangentBasis
open KnotHolonomy.ContractRevision20261020.NativeProductEndAdjointFrame
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261020.NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualTwoFormCore
open KnotHolonomy.ContractRevision20261021.ActualTwoFormJetAlternation
open KnotHolonomy.ContractRevision20261021.CoreDerivative
open KnotHolonomy.ContractRevision20261021.DerivativeSequenceLimit
open KnotHolonomy.ContractRevision20261021.CompletedDerivative
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualEndTensorReadout ActualASDCurvatureJetRows ActualWeakCurvatureASDCore
open ActualWeakCurvatureFirstJet ActualEndTensorCoreConvergence ActualWeakCurvatureTimeDerivative
open ActualWeakEndFirstJetL2 ActualWeakEndBandTime ActualElectricNativeMaximal
open ActualWeakElectricFullHessianCore

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem actualTwoFormCore_end_firstJet_swap
    (a : TwoFormCore S 2) (z0 : Circle) (side : Bool)
    (direction j k : Fin 4) (p : NativeEndProduct K side) :
    actualEndTensorComponent S (originalCoreCovariantDerivative S hS 2 1 a.core).val.val
      z0 side ![direction,j,k] p =
      -actualEndTensorComponent S (originalCoreCovariantDerivative S hS 2 1 a.core).val.val
        z0 side ![direction,k,j] p := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint S.completion side p
  let e := actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) hp
  let H := nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
  have hF : SmoothTensor AdjointModel (fun x => (a.form x).toContinuousMultilinearMap) := by
    rw [← a.tensor_eq]
    exact a.core.val.property.1
  have he : (⟨(fun x => (a.form x).toContinuousMultilinearMap),hF⟩ :
      {T : CovariantTensor S.bundle 2 // SmoothTensor AdjointModel T}) =
      ⟨a.core.val.val,a.core.val.property.1⟩ := Subtype.ext a.tensor_eq.symm
  have hD := congrArg (fun T : {T : CovariantTensor S.bundle 2 // SmoothTensor AdjointModel T} =>
    nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T.val T.property) he
  have h := actualTwoForm_nativeSmoothTensorJet_swap S.bundle S.adjoint S.metricData.metric
    S.reference S.nativeAdjoint coefficientBasis a.form hF 1 q ![e direction,e k,e j]
  change nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
      (fun x => (a.form x).toContinuousMultilinearMap) hF q
      (fun l => (![e direction,e k,e j] : Fin 3 → TangentSpace (𝓡 4) q)
        (nativeJetReindex (Equiv.swap (0 : Fin 2) 1) 1 l)) =
    -nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
      (fun x => (a.form x).toContinuousMultilinearMap) hF q ![e direction,e k,e j] at h
  rw [hD] at h
  have hargs : (fun l => (![e direction,e k,e j] : Fin 3 → TangentSpace (𝓡 4) q)
        (nativeJetReindex (Equiv.swap (0 : Fin 2) 1) 1 l)) = ![e direction,e j,e k] := by
    funext l
    fin_cases l <;> rfl
  have h' := (congrArg (fun v : Fin 3 → TangentSpace (𝓡 4) q =>
    nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
      a.core.val.val a.core.val.property.1 q v) hargs).symm.trans h
  have hr (l m : Fin 4) :
      actualEndTensorComponent S (originalCoreCovariantDerivative S hS 2 1 a.core).val.val
        z0 side ![direction,l,m] p = H (nativeCovariantTensor AdjointModel
          S.metricData.metric S.nativeAdjoint.val a.core.val.val a.core.val.property.1
          q ![e direction,e l,e m]) := by
    change H (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
      a.core.val.val a.core.val.property.1 q (fun r => e (![direction,l,m] r))) = _
    congr 2
    funext r
    fin_cases r <;> rfl
  rw [hr,hr]
  simpa only [map_neg] using congrArg H h'

set_option maxHeartbeats 600000 in
/-- All ASD rows and the original last-slot alternation hold on one
full-measure set for the SAME canonical weak first derivative. -/
theorem actualWeakCurvatureDerivative_end_algebra_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
      (∀ (direction : Fin 4) (i : Fin 3),
        actualEndTensorComponent S (actualWeakCurvatureDerivative S hS hAbelian u)
          z0 side ![direction,0,i.succ] p + (if side then (1 : ℝ) else -1) •
          actualEndTensorComponent S (actualWeakCurvatureDerivative S hS hAbelian u)
            z0 side ![direction,(coneHodgeFirst i).succ,(coneHodgeSecond i).succ] p = 0) ∧
      (∀ direction j k : Fin 4,
        actualEndTensorComponent S (actualWeakCurvatureDerivative S hS hAbelian u)
          z0 side ![direction,j,k] p =
        -actualEndTensorComponent S (actualWeakCurvatureDerivative S hS hAbelian u)
          z0 side ![direction,k,j] p) := by
  obtain ⟨a,hASD,ha⟩ := actualWeakCurvature_exists_same_ASD_core S hS hAbelian u
  let v := actualCurvatureSobolevTwo S hS hAbelian u
  let b := fun N => (a N).core
  have hb : Tendsto (fun N => jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 2 (b N)) atTop (𝓝 v.val) := ha
  obtain ⟨w,hw,_⟩ := originalCoreCovariantDerivative_sequence_limit_bound S hS 2 1 v b hb
  have hzero := originalDerivative_sequence_zero_class S hS 2 1 v w b hb hw
  have hDphys := originalDerivative_physical_canonicalFirst_of_zero_class S hS 2 1 v w hzero
  let mu := nativeProductEndTailMeasure K (nu : ℝ) side
  let Dc : ℕ → NativeEndProduct K side → PiLp 2 (fun _ : Fin 3 → Fin 4 => HilbertSU2) :=
    fun N p => WithLp.toLp 2 (fun index => actualEndTensorComponent S
      (originalCoreCovariantDerivative S hS 2 1 (b N)).val.val z0 side index p)
  let D : NativeEndProduct K side → PiLp 2 (fun _ : Fin 3 → Fin 4 => HilbertSU2) :=
    fun p => WithLp.toLp 2 (fun index => actualEndTensorComponent S
      (actualWeakCurvatureDerivative S hS hAbelian u) z0 side index p)
  have hDc (N : ℕ) : MemLp (Dc N) 2 mu := by
    apply memLp_piLp_iff.mpr
    intro index
    exact originalCore_endTensorComponent_memLp_two S hS 3 1
      (originalCoreCovariantDerivative S hS 2 1 (b N)) z0 side index
  have hD : MemLp D 2 mu := by
    apply memLp_piLp_iff.mpr
    intro index
    exact actualWeakEndCurvatureDerivativeComponent_memLp_two S hS hAbelian u z0 side index
  have hc : Tendsto (fun N => eLpNorm (Dc N-D) 2 mu) atTop (𝓝 0) := by
    apply piLp_L2_tendsto_of_coordinates mu Dc D hDc hD
    intro index
    exact originalPhysical_end_core_tendsto S hS 3 1 w _ hDphys
      (fun N => originalCoreCovariantDerivative S hS 2 1 (b N)) hw z0 side index
  have hm : TendstoInMeasure mu Dc atTop D :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hc
  obtain ⟨s,_,hs⟩ := hm.exists_seq_tendsto_ae
  have ht : ∀ᵐ p ∂mu, 1 < p.2.val :=
    Measure.quasiMeasurePreserving_snd.ae nativeEndTailTime_gt_one
  filter_upwards [hs,ht] with p hp hpt
  have hcoord (index : Fin 3 → Fin 4) :
      Tendsto (fun N => actualEndTensorComponent S
        (originalCoreCovariantDerivative S hS 2 1 (b (s N))).val.val z0 side index p)
        atTop (𝓝 (actualEndTensorComponent S (actualWeakCurvatureDerivative S hS hAbelian u)
          z0 side index p)) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 → Fin 4 => HilbertSU2) index).continuous.tendsto (D p)).comp hp
  constructor
  · intro direction i
    have hlim := (hcoord ![direction,0,i.succ]).add
      ((hcoord ![direction,(coneHodgeFirst i).succ,(coneHodgeSecond i).succ]).const_smul
        (if side then (1 : ℝ) else -1))
    have he : (fun N => actualEndTensorComponent S
        (originalCoreCovariantDerivative S hS 2 1 (b (s N))).val.val z0 side ![direction,0,i.succ] p +
        (if side then (1 : ℝ) else -1) • actualEndTensorComponent S
          (originalCoreCovariantDerivative S hS 2 1 (b (s N))).val.val z0 side
          ![direction,(coneHodgeFirst i).succ,(coneHodgeSecond i).succ] p) =
        (fun _ : ℕ => (0 : HilbertSU2)) := by
      funext N
      exact actualASDCore_end_firstJet_row S hS (a (s N)) (hASD (s N)) z0 side direction i p hpt
    apply tendsto_nhds_unique hlim
    rw [he]
    exact tendsto_const_nhds
  · intro direction j k
    apply tendsto_nhds_unique (hcoord ![direction,j,k])
    convert (hcoord ![direction,k,j]).neg using 1
    funext N
    exact actualTwoFormCore_end_firstJet_swap S hS (a (s N)) z0 side direction j k p

private theorem cyclicScalarTrace_of_ASD
    (D : (Fin 3 → Fin 4) → HilbertSU2) (sigma : ℝ)
    (h0 : D ![1,0,1] + sigma • D ![1,2,3] = 0)
    (h1 : D ![2,0,2] + sigma • D ![2,3,1] = 0)
    (h2 : D ![3,0,3] + sigma • D ![3,1,2] = 0)
    (ha : D ![2,3,1] = -D ![2,1,3]) :
    D ![1,0,1] + D ![2,0,2] + D ![3,0,3] =
      sigma • -(D ![1,2,3]-D ![2,1,3]+D ![3,1,2]) := by
  rw [ha] at h1
  rw [eq_neg_of_add_eq_zero_left h0,eq_neg_of_add_eq_zero_left h1,eq_neg_of_add_eq_zero_left h2]
  simp only [smul_add,smul_sub,smul_neg,neg_neg]
  abel

private theorem firstJetTrace_three (D : (Fin 3 → Fin 4) → HilbertSU2) :
    (∑ i : Fin 3, D ![i.succ,0,i.succ]) =
      D ![1,0,1] + D ![2,0,2] + D ![3,0,3] :=
  Fin.sum_univ_three (fun i : Fin 3 => D ![i.succ,0,i.succ])

/-- The scalar output is the original signed spatial Bianchi
commutator. It is derived, with no zero-divergence assumption. -/
theorem actualWeakElectricDivergence_eq_spatialBianchi_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    actualWeakElectricDivergence S hS hAbelian u z0 side =ᵐ[nativeProductEndTailMeasure K (nu : ℝ) side]
      fun p => (if side then (1 : ℝ) else -1) •
        actualEndBianchiCommutator S hS u z0 side 1 2 3 p := by
  filter_upwards [actualWeakCurvatureDerivative_end_algebra_ae S hS hAbelian u z0 side,
    actualEndBianchiCommutator_eq_neg_firstJet_ae S hS hAbelian u z0 side 1 2 3]
    with p hp hB
  let D := fun index => actualEndTensorComponent S (actualWeakCurvatureDerivative S hS hAbelian u)
    z0 side index p
  let sigma : ℝ := if side then 1 else -1
  have h0 : D ![1,0,1] + sigma • D ![1,2,3] = 0 := hp.1 1 0
  have h1 : D ![2,0,2] + sigma • D ![2,3,1] = 0 := hp.1 2 1
  have h2 : D ![3,0,3] + sigma • D ![3,1,2] = 0 := hp.1 3 2
  have ha : D ![2,3,1] = -D ![2,1,3] := hp.2 2 3 1
  have htrace := cyclicScalarTrace_of_ASD D sigma h0 h1 h2 ha
  change actualEndBianchiCommutator S hS u z0 side 1 2 3 p =
    -(D ![1,2,3]-D ![2,1,3]+D ![3,1,2]) at hB
  have hvalue : actualWeakElectricDivergence S hS hAbelian u z0 side p =
      D ![1,0,1] + D ![2,0,2] + D ![3,0,3] := by
    change (∑ i : Fin 3, D ![i.succ,0,i.succ]) = _
    exact firstJetTrace_three D
  exact hvalue.trans (htrace.trans (congrArg (fun a : HilbertSU2 => sigma • a) hB.symm))

#print axioms actualTwoFormCore_end_firstJet_swap
#print axioms actualWeakCurvatureDerivative_end_algebra_ae
#print axioms actualWeakElectricDivergence_eq_spatialBianchi_ae
end KnotHolonomy.ContractRevision20261029.ActualWeakElectricScalarBianchi
end
