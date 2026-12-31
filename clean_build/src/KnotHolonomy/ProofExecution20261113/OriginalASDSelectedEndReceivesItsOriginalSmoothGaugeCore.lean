import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndGeometryPreservesItsPhysicalNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
import KnotHolonomy.ProofExecution20261113.OriginalASDEndReselectionPreservesWeightedTensorDistances
import KnotHolonomy.ProofExecution20261113.OriginalASDSameEndConnectionPreservesItsSmoothJets
import KnotHolonomy.ProofExecution20261113.LiteralJetReadout

noncomputable section

open Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 17000000
set_option synthInstance.maxHeartbeats 750000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndReceivesItsOriginalSmoothGaugeCore

universe u

private theorem weightedEndJet_eq_weightedTensor :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : FramedSU2Bundle.{u} disk G) (H : ASDWeightedGauge.EndGeometry E),
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDWeightedGauge.NativeEndConnection E H A) {p : ℕ}
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T) (k : ℕ),
      CovariantSobolev.weightedJet ASDWeightedGauge.EndModel g D.val
          ASDWeightedGauge.endCoefficientBasis (fun _ => 1) T k =
        CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel g
          ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
          (EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT k) := by
  intro K disk G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g A D p T hT k
  funext q
  have hJet := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
    ASDWeightedGauge.EndModel g D.val ASDWeightedGauge.endCoefficientBasis
    (fun _ => 1) T k q (EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT k q)
    (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g A D T hT k q).symm
  rw [hJet, CFCMetricReadout.originalTensorReadout_full_value]
  ext i
  rfl

private theorem toLp_eq_of_function_eq
    {P X : Type*} [MeasurableSpace P] [NormedAddCommGroup X]
    {μ : Measure P} {f g : P → X} (hf : MemLp f 2 μ) (h : f = g) :
    hf.toLp f = (h ▸ hf).toLp g := by
  subst g
  rfl

/-- The selected original End geometry receives each smooth gauge, keeping its
physical automorphism and the distances of every positive covariant jet. -/
theorem the_actual_selected_end_receives_every_original_smooth_gauge_core_with_its_positive_jet_distances :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let Tan := TangentSpace (𝓡 4) (M := P)
  let TanMap := Model 4 →L[ℝ] Model 4
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∃ (H : ASDWeightedGauge.EndGeometry S.bundle)
    (D : ASDWeightedGauge.NativeEndConnection S.bundle H S.reference.val.val),
    let R : ASDSetup.Raw.{u} disk ν omega := { S with endGeometry := H, nativeEnd := D }
    let EM := ASDWeightedGauge.EndModel
    let EV := ASDWeightedGauge.EndFiber R.bundle
    letI := R.endGeometry.fiberBundle
    letI := R.endGeometry.vectorBundle
    (R.GeometryConditions ↔ S.GeometryConditions) ∧
    (∀ a : P,
      @Measurable P (EM →L[ℝ] EM) (borel P) (borel (EM →L[ℝ] EM))
        (fun q => ((trivializationAt EM EV q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt EM EV a).symmL ℝ q)) ∧
      @Measurable P (EM →L[ℝ] EM) (borel P) (borel (EM →L[ℝ] EM))
        (fun q => ((trivializationAt EM EV a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt EM EV q).symmL ℝ q))) ∧
    ∃ F :
      ASDWeightedGauge.SmoothCore S.bundle S.endGeometry S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeEnd S.order →
      ASDWeightedGauge.SmoothCore R.bundle R.endGeometry R.atlas R.metricData.metric
        R.measure R.reference.val.val R.nativeEnd R.order,
      (∀ u, (F u).val = u.val) ∧
      ∀ (j : Fin S.order) u v,
        dist ((ASDWeightedGauge.positiveJetMap R.bundle R.endGeometry R.atlas R.metricData.metric
          R.measure R.reference.val.val R.nativeEnd R.order (F u)).ofLp j)
          ((ASDWeightedGauge.positiveJetMap R.bundle R.endGeometry R.atlas R.metricData.metric
            R.measure R.reference.val.val R.nativeEnd R.order (F v)).ofLp j) =
        dist ((ASDWeightedGauge.positiveJetMap S.bundle S.endGeometry S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeEnd S.order u).ofLp j)
          ((ASDWeightedGauge.positiveJetMap S.bundle S.endGeometry S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeEnd S.order v).ofLp j) := by
  intro K disk ν omega S G P Tan TanMap hTan
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let g := S.metricData.metric
  let A := S.reference.val.val
  let μ := S.measure
  obtain ⟨H, D, _, _, _, _, hGeometry, hSections, hTensors, hConnection, hBorel⟩ :=
    OriginalASDSelectedEndGeometryPreservesItsPhysicalNativeConnection.the_same_original_end_bundle_admits_borel_preferred_coordinates_and_preserves_its_smooth_native_connection
      S
  let R : ASDSetup.Raw.{u} disk ν omega := { S with endGeometry := H, nativeEnd := D }
  let Old := ASDWeightedGauge.SmoothCore E S.endGeometry S.atlas g μ A S.nativeEnd S.order
  let New := ASDWeightedGauge.SmoothCore R.bundle R.endGeometry R.atlas R.metricData.metric
    R.measure R.reference.val.val R.nativeEnd R.order
  let tensor (u : Old) := ASDWeightedGauge.gaugeTensor E
    (ASDWeightedGauge.ContinuousGauge.ofSmooth E u.val)
  let smooth (H' : ASDWeightedGauge.EndGeometry E) (u : Old) :=
    letI := H'.fiberBundle
    letI := H'.vectorBundle
    letI := H'.smoothBundle
    CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel (tensor u)
  let jet (H' : ASDWeightedGauge.EndGeometry E)
      (D' : ASDWeightedGauge.NativeEndConnection E H' A) (u : Old) (k : ℕ) :=
    letI := H'.fiberBundle
    letI := H'.vectorBundle
    letI := H'.smoothBundle
    CovariantSobolev.weightedJet ASDWeightedGauge.EndModel g D'.val
      ASDWeightedGauge.endCoefficientBasis (fun _ => 1) (tensor u) k
  let read (H' : ASDWeightedGauge.EndGeometry E) {p : ℕ}
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p) :=
    letI := H'.fiberBundle
    letI := H'.vectorBundle
    letI := H'.smoothBundle
    CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel g
      ASDWeightedGauge.endCoefficientBasis (fun _ => 1) T
  have newSmooth (u : Old) : smooth H u := (hTensors 0 (tensor u)).mpr u.property.2.1
  let physicalJet (u : Old) (k : ℕ) :=
    EndHigherCovariantJets.smoothEndJetTensor E S.endGeometry g A S.nativeEnd
      (tensor u) u.property.2.1 k
  have oldRead (u : Old) (k : ℕ) :
      jet S.endGeometry S.nativeEnd u k = read S.endGeometry (physicalJet u k) :=
    weightedEndJet_eq_weightedTensor E S.endGeometry g A S.nativeEnd
      (tensor u) u.property.2.1 k
  have newRead (u : Old) (k : ℕ) :
      jet H D u k = read H (physicalJet u k) := by
    have hJets :=
      OriginalASDSameEndConnectionPreservesItsSmoothJets.the_same_native_end_connection_keeps_its_smooth_tensors_and_all_covariant_jets
        E S.endGeometry H g A S.nativeEnd D hSections hConnection 0 (tensor u)
    exact (weightedEndJet_eq_weightedTensor E H g A D (tensor u) (newSmooth u) k).trans
      (congrArg (read H) (hJets.2 u.property.2.1 (newSmooth u) k))
  have newMeas (u : Old) (k : ℕ) : AEStronglyMeasurable (jet H D u k) μ := by
    have hMeas :=
      OriginalASDNativeEndProductAndBorelJets.originalEnd_smoothJet_is_measurable_inItsPreferredSlots
        R hTan (fun a => (hBorel a).1) (tensor u) (newSmooth u) k
    exact hMeas.aestronglyMeasurable
  have newMem (u : Old) (j : Fin S.order) : MemLp (jet H D u (j.val + 1)) 2 μ := by
    have hOld : MemLp (jet S.endGeometry S.nativeEnd u (j.val + 1)) 2 μ := u.property.2.2 j
    have hMeas := newMeas u (j.val + 1)
    rw [oldRead u (j.val + 1)] at hOld
    rw [newRead u (j.val + 1)] at hMeas ⊢
    let T := physicalJet u (j.val + 1)
    exact (OriginalASDEndReselectionPreservesWeightedTensorDistances.the_same_physical_weighted_end_tensor_keeps_its_pointwise_and_lp_distances
      E S.endGeometry H g μ (CovariantSobolev.tensorRank 0 (j.val + 1))
        (fun _ => 1) T T).2.2.1 hOld hMeas
  let lift (u : Old) : New := ⟨u.val, u.property.1, newSmooth u, newMem u⟩
  refine ⟨H, D, hGeometry, hBorel, lift, fun _ => rfl, ?_⟩
  intro j u v
  change dist ((newMem u j).toLp (jet H D u (j.val + 1)))
      ((newMem v j).toLp (jet H D v (j.val + 1))) =
    dist ((u.property.2.2 j).toLp (jet S.endGeometry S.nativeEnd u (j.val + 1)))
      ((v.property.2.2 j).toLp (jet S.endGeometry S.nativeEnd v (j.val + 1)))
  rw [toLp_eq_of_function_eq (newMem u j) (newRead u (j.val + 1)),
    toLp_eq_of_function_eq (newMem v j) (newRead v (j.val + 1)),
    toLp_eq_of_function_eq (u.property.2.2 j) (oldRead u (j.val + 1)),
    toLp_eq_of_function_eq (v.property.2.2 j) (oldRead v (j.val + 1))]
  exact ((OriginalASDEndReselectionPreservesWeightedTensorDistances.the_same_physical_weighted_end_tensor_keeps_its_pointwise_and_lp_distances
    E S.endGeometry H g μ (CovariantSobolev.tensorRank 0 (j.val + 1)) (fun _ => 1)
    (physicalJet u (j.val + 1)) (physicalJet v (j.val + 1))).2.2.2 _ _ _ _).symm

#print axioms the_actual_selected_end_receives_every_original_smooth_gauge_core_with_its_positive_jet_distances

end KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndReceivesItsOriginalSmoothGaugeCore
