import KnotHolonomy.ContractRevision20261029.ActualTensorElectricScalar
import KnotHolonomy.ContractRevision20261029.ActualWeakElectricHessianCore

set_option maxRecDepth 8192

/-! Both outputs of the SAME original native Hessian are now retained.
ONE original curvature H2 core, chosen before all end/frame parameters,
approximates the actual electric field and both scalar and one-form
outputs in the original product-tail L2 measure. This is not yet a
claim that the rough time slices belong to the original maximal domain. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold Matrix ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualWeakElectricFullHessianCore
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
open ActualEndTensorReadout ActualEndTensorCoreConvergence ActualWeakCurvatureFirstJet
open ActualWeakCurvatureTimeDerivative ActualWeakEndFirstJetL2 ActualWeakEndBandTime
open ActualTensorElectricSlice ActualTensorElectricScalar ActualWeakElectricHessianCore

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The scalar OUTPUT of the original native Hessian is retained literally. -/
def actualCoreElectricHessianScalar
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 2)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) : SU2HilbertTrace.HilbertSU2 :=
  (nativeConeExtendedHessian (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    (0,actualTensorElectricSmoothSlice S b.val.val b.val.property.1 side p.2)).1 p.1

/-- Actual spatial trace of the SAME canonical weak first curvature jet. -/
def actualWeakElectricDivergence
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) : NativeEndProduct K side → SU2HilbertTrace.HilbertSU2 :=
  ∑ i : Fin 3, actualEndTensorComponent S (actualWeakCurvatureDerivative S hS hAbelian u)
    z0 side ![i.succ,0,i.succ]

theorem actualCoreElectricHessianScalar_eq_firstJet
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 2)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualCoreElectricHessianScalar S hS b z0 side p =
      ∑ i : Fin 3, actualEndTensorComponent S (originalCoreCovariantDerivative S hS 2 1 b).val.val
        z0 side ![i.succ,0,i.succ] p := by
  let anchor : physicalEndOpen S.completion side :=
    ⟨nativeProductEndPoint S.completion side p,⟨(p.1.val,p.2),rfl⟩⟩
  exact actualTensorElectric_nativeHessian_scalar S hS b.val.val b.val.property.1
    z0 side anchor p ht

theorem actualCoreElectricHessianScalar_eq_firstJet_ae
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 2)
    (z0 : Circle) (side : Bool) :
    actualCoreElectricHessianScalar S hS b z0 side =ᵐ[nativeProductEndTailMeasure K (nu : ℝ) side]
      ∑ i : Fin 3, actualEndTensorComponent S (originalCoreCovariantDerivative S hS 2 1 b).val.val
        z0 side ![i.succ,0,i.succ] := by
  have ht : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side, 1 < p.2.val :=
    Measure.quasiMeasurePreserving_snd.ae nativeEndTailTime_gt_one
  filter_upwards [ht] with p hp
  simpa only [Finset.sum_apply] using actualCoreElectricHessianScalar_eq_firstJet S hS b z0 side p hp

theorem actualCoreElectricHessianScalar_memLp_two
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 2)
    (z0 : Circle) (side : Bool) :
    MemLp (actualCoreElectricHessianScalar S hS b z0 side) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  apply (memLp_congr_ae (actualCoreElectricHessianScalar_eq_firstJet_ae S hS b z0 side)).mpr
  apply memLp_finsetSum'
  intro i _
  exact originalCore_endTensorComponent_memLp_two S hS 3 1
    (originalCoreCovariantDerivative S hS 2 1 b) z0 side ![i.succ,0,i.succ]

theorem actualWeakElectricDivergence_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    MemLp (actualWeakElectricDivergence S hS hAbelian u z0 side) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  apply memLp_finsetSum'
  intro i _
  exact actualWeakEndCurvatureDerivativeComponent_memLp_two S hS hAbelian u z0 side ![i.succ,0,i.succ]

set_option maxHeartbeats 500000 in
/-- The common original curvature core is selected BEFORE all frame and
end parameters. Both literal outputs of the original Hessian converge;
the scalar output has not been asserted to vanish. -/
theorem actualWeakCurvature_exists_same_electric_full_native_core
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    ∃ b : ℕ → OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 2,
      ∀ (z0 : Circle) (side : Bool),
      (∀ i : Fin 3,
        Tendsto (fun N => eLpNorm
          (actualEndTensorComponent S (b N).val.val z0 side ![0,i.succ] -
            actualEndTensorComponent S
              (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap)
              z0 side ![0,i.succ]) 2 (nativeProductEndTailMeasure K (nu : ℝ) side)) atTop (𝓝 0) ∧
        Tendsto (fun N => eLpNorm
          (actualCoreElectricHessianComponent S hS (b N) z0 side i -
            actualWeakElectricCurlComponent S hS hAbelian u z0 side i) 2
          (nativeProductEndTailMeasure K (nu : ℝ) side)) atTop (𝓝 0)) ∧
      Tendsto (fun N => eLpNorm
        (actualCoreElectricHessianScalar S hS (b N) z0 side -
          actualWeakElectricDivergence S hS hAbelian u z0 side) 2
        (nativeProductEndTailMeasure K (nu : ℝ) side)) atTop (𝓝 0) := by
  obtain ⟨b,hb⟩ := actualWeakCurvature_exists_same_end_core_pair S hS hAbelian u
  refine ⟨b,?_⟩
  intro z0 side
  let mu := nativeProductEndTailMeasure K (nu : ℝ) side
  let D := actualEndTensorComponent S (actualWeakCurvatureDerivative S hS hAbelian u) z0 side
  let Dc := fun N => actualEndTensorComponent S
    (originalCoreCovariantDerivative S hS 2 1 (b N)).val.val z0 side
  have hD (a : Fin 3 → Fin 4) : Tendsto (fun N => eLpNorm (Dc N a-D a) 2 mu) atTop (𝓝 0) :=
    (hb z0 side).2 a
  constructor
  · intro i
    refine ⟨(hb z0 side).1 ![0,i.succ],?_⟩
    let a : Fin 3 → Fin 4 := ![(coneHodgeFirst i).succ,0,(coneHodgeSecond i).succ]
    let c : Fin 3 → Fin 4 := ![(coneHodgeSecond i).succ,0,(coneHodgeFirst i).succ]
    have hu : Tendsto (fun N => eLpNorm (Dc N a-D a) 2 mu + eLpNorm (Dc N c-D c) 2 mu)
        atTop (𝓝 0) := by simpa only [add_zero] using (hD a).add (hD c)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le)
    intro N
    have he : actualCoreElectricHessianComponent S hS (b N) z0 side i -
        actualWeakElectricCurlComponent S hS hAbelian u z0 side i =ᵐ[mu]
        (Dc N a-D a)-(Dc N c-D c) := by
      filter_upwards [actualCoreElectricHessianComponent_eq_firstJet_ae S hS (b N) z0 side i]
        with p hp
      simp only [Pi.sub_apply] at hp ⊢
      rw [hp]
      change Dc N a p-Dc N c p-(D a p-D c p) = (Dc N a p-D a p)-(Dc N c p-D c p)
      abel
    change eLpNorm (actualCoreElectricHessianComponent S hS (b N) z0 side i -
        actualWeakElectricCurlComponent S hS hAbelian u z0 side i) 2 mu ≤
      eLpNorm (Dc N a-D a) 2 mu+eLpNorm (Dc N c-D c) 2 mu
    exact (eLpNorm_congr_ae he).trans_le (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  · have hu : Tendsto (fun N => ∑ i : Fin 3, eLpNorm (Dc N ![i.succ,0,i.succ]-D ![i.succ,0,i.succ]) 2 mu)
        atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
        (fun (i : Fin 3) _ => hD ![i.succ,0,i.succ])
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le)
    intro N
    have he : actualCoreElectricHessianScalar S hS (b N) z0 side -
        actualWeakElectricDivergence S hS hAbelian u z0 side =ᵐ[mu]
        ∑ i : Fin 3, (Dc N ![i.succ,0,i.succ]-D ![i.succ,0,i.succ]) := by
      have hc : actualCoreElectricHessianScalar S hS (b N) z0 side =ᵐ[mu]
          ∑ i : Fin 3, Dc N ![i.succ,0,i.succ] :=
        actualCoreElectricHessianScalar_eq_firstJet_ae S hS (b N) z0 side
      have hd : actualWeakElectricDivergence S hS hAbelian u z0 side =
          ∑ i : Fin 3, D ![i.succ,0,i.succ] := rfl
      rw [hd]
      have hs : (∑ i : Fin 3, Dc N ![i.succ,0,i.succ])-(∑ i : Fin 3, D ![i.succ,0,i.succ]) =
          ∑ i : Fin 3, (Dc N ![i.succ,0,i.succ]-D ![i.succ,0,i.succ]) := by
        rw [Finset.sum_sub_distrib]
      exact (hc.sub Filter.EventuallyEq.rfl).trans (Filter.Eventually.of_forall (congrFun hs))
    change eLpNorm (actualCoreElectricHessianScalar S hS (b N) z0 side -
        actualWeakElectricDivergence S hS hAbelian u z0 side) 2 mu ≤
      ∑ i : Fin 3, eLpNorm (Dc N ![i.succ,0,i.succ]-D ![i.succ,0,i.succ]) 2 mu
    exact (eLpNorm_congr_ae he).trans_le (eLpNorm_sum_le
      (f := fun i : Fin 3 => Dc N ![i.succ,0,i.succ]-D ![i.succ,0,i.succ])
      (s := Finset.univ) (by norm_num : (1 : ℝ≥0∞) ≤ 2))

#print axioms actualCoreElectricHessianScalar_eq_firstJet
#print axioms actualCoreElectricHessianScalar_memLp_two
#print axioms actualWeakElectricDivergence_memLp_two
#print axioms actualWeakCurvature_exists_same_electric_full_native_core
end KnotHolonomy.ContractRevision20261029.ActualWeakElectricFullHessianCore
end
