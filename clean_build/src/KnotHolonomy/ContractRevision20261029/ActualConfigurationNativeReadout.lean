import KnotHolonomy.ContractRevision20261029.ActualConfigurationEndCore

set_option maxRecDepth 8192

/-! ONE original configuration core supplies the literal native spatial
one-form, divergence and curl in the original product-tail L2 measure.
Both Hessian outputs are retained; the scalar output is not discarded. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold Matrix ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualConfigurationNativeReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeEndParameterGeometry
open NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreDerivative
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualEndTensorReadout ActualEndTensorCoreLimit ActualEndTensorCoreConvergence ActualWeakCurvatureFirstJet
open ActualWeakCurvatureTimeDerivative ActualWeakEndFirstJetL2 ActualWeakEndBandTime
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open ActualTensorSpatialOneFormJet ActualTensorSpatialOneFormHessian ActualConfigurationEndCore

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
/-- The SAME original first derivative of every original configuration
core is genuinely L2 on the original end; its order is unchanged. -/
theorem actualConfigurationCoreFirst_endTensor_memLp_two
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (S.order-1))
    (z0 : Circle) (side : Bool) (index : Fin 2 → Fin 4) :
    MemLp (actualEndTensorComponent S (actualConfigurationCoreFirstTensor S b) z0 side index) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  have hgen (m : ℕ) (hm : 0 < m)
      (c : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 m) :
      MemLp (actualEndTensorComponent S (actualConfigurationCoreFirstTensor S c) z0 side index) 2
        (nativeProductEndTailMeasure K (nu : ℝ) side) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    exact originalCore_endTensorComponent_memLp_two S hS 2 k
      (originalCoreCovariantDerivative S hS 1 k c) z0 side index
  exact hgen (S.order-1) (by have hm := hS.order_admissible; omega) b

/-- Literal spatial coefficient of the SAME original unweighted a. -/
def actualWeakSpatialComponent
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z0 : Circle) (side : Bool) (i : Fin 3) : NativeEndProduct K side → SU2HilbertTrace.HilbertSU2 :=
  actualEndTensorComponent S (canonicalBackground S hS u) z0 side ![i.succ]

theorem actualWeakSpatialComponent_memLp_two
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z0 : Circle) (side : Bool) (i : Fin 3) :
    MemLp (actualWeakSpatialComponent S hS u z0 side i) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) :=
  originalPhysical_endTensorComponent_memLp_two S hS 1 (S.order-1) u _
    (canonicalBackground_realizes S hS u) z0 side ![i.succ]

/-- Literal native Hessian one-form output of an original smooth
configuration core's spatial slice. The scalar input is zero; no assertion
is made that the scalar OUTPUT vanishes. -/
def actualCoreSpatialHessianComponent
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (S.order-1))
    (z0 : Circle) (side : Bool) (i : Fin 3) (p : NativeEndProduct K side) :
    SU2HilbertTrace.HilbertSU2 :=
  (nativeConeExtendedHessian (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    (0,nativeProductEndSpatialSmoothOneForm S.completion S.bundle S.adjoint b.val.val b.val.property.1 side p.2)).2 p.1
    (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 p.1 i)

/-- Spatial cyclic first-jet readout of the SAME actual canonical configuration. -/
def actualWeakSpatialCurlComponent
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z0 : Circle) (side : Bool) (i : Fin 3) : NativeEndProduct K side → SU2HilbertTrace.HilbertSU2 :=
  actualEndTensorComponent S (canonicalDerivative S hS u)
      z0 side ![(coneHodgeFirst i).succ,(coneHodgeSecond i).succ] -
    actualEndTensorComponent S (canonicalDerivative S hS u)
      z0 side ![(coneHodgeSecond i).succ,(coneHodgeFirst i).succ]

set_option maxHeartbeats 300000 in
theorem actualCoreSpatialHessianComponent_eq_firstJet
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (S.order-1))
    (z0 : Circle) (side : Bool) (i : Fin 3) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualCoreSpatialHessianComponent S hS b z0 side i p =
      actualEndTensorComponent S (actualConfigurationCoreFirstTensor S b)
        z0 side ![(coneHodgeFirst i).succ,(coneHodgeSecond i).succ] p -
      actualEndTensorComponent S (actualConfigurationCoreFirstTensor S b)
        z0 side ![(coneHodgeSecond i).succ,(coneHodgeFirst i).succ] p := by
  let anchor : physicalEndOpen S.completion side :=
    ⟨nativeProductEndPoint S.completion side p,⟨(p.1.val,p.2),rfl⟩⟩
  exact actualTensorSpatial_nativeHessian_oneForm S hS b.val.val b.val.property.1
    z0 side anchor p ht i

theorem actualCoreSpatialHessianComponent_eq_firstJet_ae
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (S.order-1))
    (z0 : Circle) (side : Bool) (i : Fin 3) :
    actualCoreSpatialHessianComponent S hS b z0 side i =ᵐ[
      nativeProductEndTailMeasure K (nu : ℝ) side]
      actualEndTensorComponent S (actualConfigurationCoreFirstTensor S b)
        z0 side ![(coneHodgeFirst i).succ,(coneHodgeSecond i).succ] -
      actualEndTensorComponent S (actualConfigurationCoreFirstTensor S b)
        z0 side ![(coneHodgeSecond i).succ,(coneHodgeFirst i).succ] := by
  have ht : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side, 1 < p.2.val :=
    Measure.quasiMeasurePreserving_snd.ae nativeEndTailTime_gt_one
  filter_upwards [ht] with p hp
  exact actualCoreSpatialHessianComponent_eq_firstJet S hS b z0 side i p hp

theorem actualCoreSpatialHessianComponent_memLp_two
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (S.order-1))
    (z0 : Circle) (side : Bool) (i : Fin 3) :
    MemLp (actualCoreSpatialHessianComponent S hS b z0 side i) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  have hD := actualConfigurationCoreFirst_endTensor_memLp_two S hS b z0 side
  exact (memLp_congr_ae (actualCoreSpatialHessianComponent_eq_firstJet_ae S hS b z0 side i)).mpr
    ((hD ![(coneHodgeFirst i).succ,(coneHodgeSecond i).succ]).sub
      (hD ![(coneHodgeSecond i).succ,(coneHodgeFirst i).succ]))

theorem actualWeakSpatialCurlComponent_memLp_two
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z0 : Circle) (side : Bool) (i : Fin 3) :
    MemLp (actualWeakSpatialCurlComponent S hS u z0 side i) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  have hD := actualConfigurationFirst_endTensor_memLp_two S hS u z0 side
  exact (hD ![(coneHodgeFirst i).succ,(coneHodgeSecond i).succ]).sub
    (hD ![(coneHodgeSecond i).succ,(coneHodgeFirst i).succ])

/-- The scalar OUTPUT of the original native Hessian is retained literally. -/
def actualCoreSpatialHessianScalar
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (S.order-1))
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) : SU2HilbertTrace.HilbertSU2 :=
  (nativeConeExtendedHessian (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    (0,nativeProductEndSpatialSmoothOneForm S.completion S.bundle S.adjoint b.val.val b.val.property.1 side p.2)).1 p.1

/-- Actual spatial trace of the SAME canonical weak first curvature jet. -/
def actualWeakSpatialDivergence
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z0 : Circle) (side : Bool) : NativeEndProduct K side → SU2HilbertTrace.HilbertSU2 :=
  ∑ i : Fin 3, actualEndTensorComponent S (canonicalDerivative S hS u)
    z0 side ![i.succ,i.succ]

theorem actualCoreSpatialHessianScalar_eq_firstJet
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (S.order-1))
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualCoreSpatialHessianScalar S hS b z0 side p =
      ∑ i : Fin 3, actualEndTensorComponent S (actualConfigurationCoreFirstTensor S b)
        z0 side ![i.succ,i.succ] p := by
  let anchor : physicalEndOpen S.completion side :=
    ⟨nativeProductEndPoint S.completion side p,⟨(p.1.val,p.2),rfl⟩⟩
  exact actualTensorSpatial_nativeHessian_scalar S hS b.val.val b.val.property.1
    z0 side anchor p ht

theorem actualCoreSpatialHessianScalar_eq_firstJet_ae
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (S.order-1))
    (z0 : Circle) (side : Bool) :
    actualCoreSpatialHessianScalar S hS b z0 side =ᵐ[nativeProductEndTailMeasure K (nu : ℝ) side]
      ∑ i : Fin 3, actualEndTensorComponent S (actualConfigurationCoreFirstTensor S b)
        z0 side ![i.succ,i.succ] := by
  have ht : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side, 1 < p.2.val :=
    Measure.quasiMeasurePreserving_snd.ae nativeEndTailTime_gt_one
  filter_upwards [ht] with p hp
  simpa only [Finset.sum_apply] using actualCoreSpatialHessianScalar_eq_firstJet S hS b z0 side p hp

theorem actualCoreSpatialHessianScalar_memLp_two
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (S.order-1))
    (z0 : Circle) (side : Bool) :
    MemLp (actualCoreSpatialHessianScalar S hS b z0 side) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  apply (memLp_congr_ae (actualCoreSpatialHessianScalar_eq_firstJet_ae S hS b z0 side)).mpr
  apply memLp_finsetSum'
  intro i _
  exact actualConfigurationCoreFirst_endTensor_memLp_two S hS b z0 side ![i.succ,i.succ]

theorem actualWeakSpatialDivergence_memLp_two
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z0 : Circle) (side : Bool) :
    MemLp (actualWeakSpatialDivergence S hS u z0 side) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  apply memLp_finsetSum'
  intro i _
  exact actualConfigurationFirst_endTensor_memLp_two S hS u z0 side ![i.succ,i.succ]

set_option maxHeartbeats 500000 in
/-- The common original configuration core is selected BEFORE all frame and
end parameters. Both literal outputs of the original Hessian converge;
the scalar output has not been asserted to vanish. -/
theorem actualConfiguration_exists_same_spatial_full_native_core
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    ∃ b : ℕ → OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order-1),
      ∀ (z0 : Circle) (side : Bool),
      (∀ i : Fin 3,
        Tendsto (fun N => eLpNorm
          (actualEndTensorComponent S (b N).val.val z0 side ![i.succ] -
            actualEndTensorComponent S
              (canonicalBackground S hS u)
              z0 side ![i.succ]) 2 (nativeProductEndTailMeasure K (nu : ℝ) side)) atTop (𝓝 0) ∧
        Tendsto (fun N => eLpNorm
          (actualCoreSpatialHessianComponent S hS (b N) z0 side i -
            actualWeakSpatialCurlComponent S hS u z0 side i) 2
          (nativeProductEndTailMeasure K (nu : ℝ) side)) atTop (𝓝 0)) ∧
      Tendsto (fun N => eLpNorm
        (actualCoreSpatialHessianScalar S hS (b N) z0 side -
          actualWeakSpatialDivergence S hS u z0 side) 2
        (nativeProductEndTailMeasure K (nu : ℝ) side)) atTop (𝓝 0) := by
  obtain ⟨b,hb⟩ := actualConfiguration_exists_same_end_core_pair S hS u
  refine ⟨b,?_⟩
  intro z0 side
  let mu := nativeProductEndTailMeasure K (nu : ℝ) side
  let D := actualEndTensorComponent S (canonicalDerivative S hS u) z0 side
  let Dc := fun N => actualEndTensorComponent S
    (actualConfigurationCoreFirstTensor S (b N)) z0 side
  have hD (a : Fin 2 → Fin 4) : Tendsto (fun N => eLpNorm (Dc N a-D a) 2 mu) atTop (𝓝 0) :=
    ((hb z0 side).2 a).2
  constructor
  · intro i
    refine ⟨((hb z0 side).1 ![i.succ]).2,?_⟩
    let a : Fin 2 → Fin 4 := ![(coneHodgeFirst i).succ,(coneHodgeSecond i).succ]
    let c : Fin 2 → Fin 4 := ![(coneHodgeSecond i).succ,(coneHodgeFirst i).succ]
    have hu : Tendsto (fun N => eLpNorm (Dc N a-D a) 2 mu + eLpNorm (Dc N c-D c) 2 mu)
        atTop (𝓝 0) := by simpa only [add_zero] using (hD a).add (hD c)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le)
    intro N
    have he : actualCoreSpatialHessianComponent S hS (b N) z0 side i -
        actualWeakSpatialCurlComponent S hS u z0 side i =ᵐ[mu]
        (Dc N a-D a)-(Dc N c-D c) := by
      filter_upwards [actualCoreSpatialHessianComponent_eq_firstJet_ae S hS (b N) z0 side i]
        with p hp
      simp only [Pi.sub_apply] at hp ⊢
      rw [hp]
      change Dc N a p-Dc N c p-(D a p-D c p) = (Dc N a p-D a p)-(Dc N c p-D c p)
      abel
    change eLpNorm (actualCoreSpatialHessianComponent S hS (b N) z0 side i -
        actualWeakSpatialCurlComponent S hS u z0 side i) 2 mu ≤
      eLpNorm (Dc N a-D a) 2 mu+eLpNorm (Dc N c-D c) 2 mu
    exact (eLpNorm_congr_ae he).trans_le (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  · have hu : Tendsto (fun N => ∑ i : Fin 3, eLpNorm (Dc N ![i.succ,i.succ]-D ![i.succ,i.succ]) 2 mu)
        atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
        (fun (i : Fin 3) _ => hD ![i.succ,i.succ])
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le)
    intro N
    have he : actualCoreSpatialHessianScalar S hS (b N) z0 side -
        actualWeakSpatialDivergence S hS u z0 side =ᵐ[mu]
        ∑ i : Fin 3, (Dc N ![i.succ,i.succ]-D ![i.succ,i.succ]) := by
      have hc : actualCoreSpatialHessianScalar S hS (b N) z0 side =ᵐ[mu]
          ∑ i : Fin 3, Dc N ![i.succ,i.succ] :=
        actualCoreSpatialHessianScalar_eq_firstJet_ae S hS (b N) z0 side
      have hd : actualWeakSpatialDivergence S hS u z0 side =
          ∑ i : Fin 3, D ![i.succ,i.succ] := rfl
      rw [hd]
      have hs : (∑ i : Fin 3, Dc N ![i.succ,i.succ])-(∑ i : Fin 3, D ![i.succ,i.succ]) =
          ∑ i : Fin 3, (Dc N ![i.succ,i.succ]-D ![i.succ,i.succ]) := by
        rw [Finset.sum_sub_distrib]
      exact (hc.sub Filter.EventuallyEq.rfl).trans (Filter.Eventually.of_forall (congrFun hs))
    change eLpNorm (actualCoreSpatialHessianScalar S hS (b N) z0 side -
        actualWeakSpatialDivergence S hS u z0 side) 2 mu ≤
      ∑ i : Fin 3, eLpNorm (Dc N ![i.succ,i.succ]-D ![i.succ,i.succ]) 2 mu
    exact (eLpNorm_congr_ae he).trans_le (eLpNorm_sum_le
      (f := fun i : Fin 3 => Dc N ![i.succ,i.succ]-D ![i.succ,i.succ])
      (s := Finset.univ) (by norm_num : (1 : ℝ≥0∞) ≤ 2))

#print axioms actualConfigurationCoreFirst_endTensor_memLp_two
#print axioms actualCoreSpatialHessianComponent_eq_firstJet
#print axioms actualCoreSpatialHessianScalar_eq_firstJet
#print axioms actualWeakSpatialComponent_memLp_two
#print axioms actualWeakSpatialCurlComponent_memLp_two
#print axioms actualWeakSpatialDivergence_memLp_two
#print axioms actualConfiguration_exists_same_spatial_full_native_core
end KnotHolonomy.ContractRevision20261029.ActualConfigurationNativeReadout
end
