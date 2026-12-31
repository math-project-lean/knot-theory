import KnotHolonomy.ProofExecution20261113.OriginalSharpInteriorBodyTableCommutesWithItsNativeGaugeArrows
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalCompactBodyAffineAtomFirstJet
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalSharpInteriorBodyTableCommutesWithItsNativeGaugeArrows

open OriginalASDNativeGaugeActionEndJetLimits (same_adjoint_end_measured_slots)
open private physical_fiber_end from
  KnotHolonomy.ProofExecution20261113.OriginalSharpInteriorBodyTableCommutesWithItsNativeGaugeArrows
open private model_conjugation model_conjugation_smooth model_conjugation_value
  same_end_tensor_restricts_smoothly_to_adjoint from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
open private measured_limit bounded_limit measured_list_sum mixed_rank_product_measured
  split_product actual_end_measured_l4 ordered_product_reads bounded_linear_map measured_linear_map from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open private end_star_slots endRank frobenius_star original_smooth_end_tensor_star
  actual_same_core_has_native_slot_limits endModelProduct model_unitary_apply_adjoint from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
open private originalEndMultiplication from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
open private OrderedSplit OrderedSplit.left OrderedSplit.right splits from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
open private blockProduct blockProduct_append from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule
open private originalDeckUnitaryAction_hasLiteralEquivalence from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore

namespace KnotHolonomy.ProofExecution20261113.OriginalFullResidualJetsAreTransportedByTheirMeasuredGauge
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

abbrev residualJet (S : ASDSetup.Raw.{u} disk ν omega) :=
  ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 2 (S.order-2)

def conjugateTensor (S : ASDSetup.Raw.{u} disk ν omega) (w : ArrowCore S)
    (a : ASDAdjoint.CovariantTensor S.bundle 2) : ASDAdjoint.CovariantTensor S.bundle 2 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro q
  let U := physicalFiberAction S (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle w.val) q q
  exact U.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap (a q)

/-- The entire rank two cover map is conjugated, including its deck law. -/
theorem coverTransport (S : ASDSetup.Raw.{u} disk ν omega) (w : ArrowCore S)
    (a : ASDAdjoint.CovariantTensor S.bundle 2)
    (ha : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 a) :
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 (conjugateTensor S w a) := by
  let G := S.completion
  let E := S.bundle
  let u := w.val
  let atlas := S.atlas
  have hu : ASDWeightedGauge.OrbifoldSmoothGauge E atlas u := w.property.1
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro s
  let C := atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  obtain ⟨f, hf, hfp, hfu, hfe⟩ := hu s
  obtain ⟨g, hg, hgp, hge⟩ := ha s
  let h : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) ASDAdjoint.AdjointModel :=
    fun z => (model_conjugation (f z)).compContinuousMultilinearMap (g z)
  have hh : ContDiffOn ℝ ∞ h U := by
    have hb : IsBoundedBilinearMap ℝ
        (fun p : (ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) ×
          (Model 4 [×2]→L[ℝ] ASDAdjoint.AdjointModel) =>
          p.1.compContinuousMultilinearMap p.2) :=
      { add_left := fun _ _ _ => by apply ContinuousMultilinearMap.ext; intro x; rfl
        smul_left := fun _ _ _ => by apply ContinuousMultilinearMap.ext; intro x; rfl
        add_right := fun A b c => by
          apply ContinuousMultilinearMap.ext
          intro x
          exact A.map_add (b x) (c x)
        smul_right := fun r A b => by
          apply ContinuousMultilinearMap.ext
          intro x
          exact A.map_smul r (b x)
        bound := ⟨1,zero_lt_one,fun A b => by
          simpa only [one_mul] using ContinuousLinearMap.norm_compContinuousMultilinearMap_le A b⟩ }
    have hpost : ContDiff ℝ ∞
        (fun p : (ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) ×
          (Model 4 [×2]→L[ℝ] ASDAdjoint.AdjointModel) =>
          p.1.compContinuousMultilinearMap p.2) := by
      apply IsBoundedBilinearMap.contDiff
      with_unfolding_all exact hb
    have hj := (model_conjugation_smooth.comp_contDiffOn hf).prodMk hg
    with_unfolding_all exact hpost.comp_contDiffOn hj
  have hval (z : Model 4) (hz : z ∈ U) (v : Fin 2 → Model 4) :
      ASDAdjoint.AdjointFiber.toEnd _ (h z v) =
        (f z).comp ((ASDAdjoint.AdjointFiber.toEnd _ (g z v)).comp (f z).adjoint) :=
    model_conjugation_value (f z) (fun x y => (hfu z hz x y).1) (g z v)
  refine ⟨h, hh, ?_, ?_⟩
  · intro z v
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd _ (h z.val v) =
      ASDAdjoint.AdjointFiber.toEnd _ (C.fiberIsometry z
        (conjugateTensor S w a
          (ASDAdjoint.coverPoint ν C.chart z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))))
    rw [hval z.val z.property.1 v, C.frame_conjugation]
    let Uz := C.unitaryFrame z
    let q := ASDAdjoint.coverPoint ν C.chart z
    have hfq (x : SU2Model) : f z.val x = Uz (u.map q (Uz.symm x)) := hfp z x
    obtain ⟨hL, _⟩ := model_unitary_apply_adjoint (f z.val) (fun x y => (hfu z.val z.property.1 x y).1)
    have hfadj (x : SU2Model) : (f z.val).adjoint x = Uz ((u.map q).symm (Uz.symm x)) := by
      let y := Uz ((u.map q).symm (Uz.symm x))
      have hy : f z.val y = x := by
        rw [hfq]
        simp only [y, LinearIsometryEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply,
          LinearIsometryEquiv.apply_symm_apply]
      exact (congrArg (f z.val).adjoint hy.symm).trans (hL y)
    have hgq (x : SU2Model) : ASDAdjoint.AdjointFiber.toEnd _ (g z.val v) x =
        Uz (ASDAdjoint.AdjointFiber.toEnd _
          (a q (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) (Uz.symm x)) := by
      rw [hgp z v, C.frame_conjugation]
      rfl
    have hact :
        ASDAdjoint.AdjointFiber.toEnd _ (conjugateTensor S w a q
          (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) =
          (u.map q).toContinuousLinearMap.comp
          ((ASDAdjoint.AdjointFiber.toEnd _ (a q
            (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))).comp
            (u.map q).symm.toContinuousLinearMap) :=
      physical_fiber_end S (ASDWeightedGauge.ContinuousGauge.ofSmooth E u) q q _
    apply ContinuousLinearMap.ext
    intro x
    change _ = Uz (ASDAdjoint.AdjointFiber.toEnd _ (conjugateTensor S w a q
      (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) (Uz.symm x))
    rw [hact]
    change f z.val (ASDAdjoint.AdjointFiber.toEnd _ (g z.val v) ((f z.val).adjoint x)) =
      Uz (u.map q (ASDAdjoint.AdjointFiber.toEnd _
        (a q (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) ((u.map q).symm (Uz.symm x))))
    rw [hfadj x, hgq, LinearIsometryEquiv.symm_apply_apply, hfq, LinearIsometryEquiv.symm_apply_apply]
  · intro k z hz v
    obtain ⟨d, hd, hd'⟩ := originalDeckUnitaryAction_hasLiteralEquivalence ν C.ell k
    let z' := ASDAdjoint.deckCoordinates ν k z
    have hkz : z' ∈ U := C.deck_source k z hz
    have hCancel (w : SU2Model) : ASDAdjoint.deckUnitaryAction ν C.ell (-k)
        (ASDAdjoint.deckUnitaryAction ν C.ell k w) = w := by
      rw [← hd, ← hd', ContinuousLinearEquiv.symm_apply_apply]
    have hCancel' (w : SU2Model) : ASDAdjoint.deckUnitaryAction ν C.ell k
        (ASDAdjoint.deckUnitaryAction ν C.ell (-k) w) = w := by
      rw [← hd, ← hd', ContinuousLinearEquiv.apply_symm_apply]
    obtain ⟨_, hR⟩ := model_unitary_apply_adjoint (f z) (fun x y => (hfu z hz x y).1)
    obtain ⟨hL', _⟩ := model_unitary_apply_adjoint (f z') (fun x y => (hfu z' hkz x y).1)
    have hfadj_deck (x : SU2Model) : (f z').adjoint x =
        ASDAdjoint.deckUnitaryAction ν C.ell k ((f z).adjoint (ASDAdjoint.deckUnitaryAction ν C.ell (-k) x)) := by
      let y := ASDAdjoint.deckUnitaryAction ν C.ell k
        ((f z).adjoint (ASDAdjoint.deckUnitaryAction ν C.ell (-k) x))
      have hy : f z' y = x := by
        rw [hfe k z hz y]
        dsimp [y]
        rw [hCancel, hR, hCancel']
      exact (congrArg (f z').adjoint hy.symm).trans (hL' y)
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd _
        (h z' (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v i))) =
      ASDAdjoint.AdjointFiber.toEnd _ (C.isotropy k (h z v))
    rw [hval z' hkz _, hge k z hz v]
    apply ContinuousLinearMap.ext
    intro x
    change f z' (ASDAdjoint.AdjointFiber.toEnd _ (C.isotropy k (g z v)) ((f z').adjoint x)) =
      ASDAdjoint.AdjointFiber.toEnd _ (C.isotropy k (h z v)) x
    rw [hfadj_deck x, C.isotropy_actual, C.isotropy_actual, hCancel, hfe k z hz, hCancel, hval z hz v]
    rfl

/-- Two ordered products. Every term uses precisely the total rank plus jet
order, including the inverse gauge at order zero. -/
theorem conjugatedSlotLimits (S : ASDSetup.Raw.{u} disk ν omega)
    (hGeom : S.GeometryConditions) (hM : Measured S) (u : S.Gauge)
    (un : ℕ → ArrowCore S) (hu : Tendsto (arrowRead S ∘ un) atTop (𝓝 u.val))
    (a : ℕ → ASDAdjoint.CovariantTensor S.bundle 2) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (NativeP S) := borel _
    let raw (b : ASDAdjoint.CovariantTensor S.bundle 2) :=
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b
    (∀ n, CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (a n)) →
    (∀ j, 2+j ≤ S.order → measured_limit S.measure 2 (fun n => raw (a n) j)) →
    (∀ n, CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
      (conjugateTensor S (un n) (a n))) ∧
    ∀ j, 2+j ≤ S.order → measured_limit S.measure 2
      (fun n => raw (conjugateTensor S (un n) (a n)) j) := by
  classical
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Dref := S.nativeAdjoint
  let μ := S.measure
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let F := ASDWeightedGauge.EndModel
  let V := ASDWeightedGauge.EndFiber E
  let Tan := TangentSpace (𝓡 4) (M := P)
  let Ad := ASDAdjoint.AdjointModel
  let m := S.order
  let T := CovariantSobolev.Tensor (n := 4) (V := V)
  let D := S.nativeEnd
  let read {p : ℕ} (a : T p) := CovariantSobolev.weightedJet F g D.val
    ASDWeightedGauge.endCoefficientBasis (fun _ => 1) a
  have hTan := fun q => (hM.1 q).2.2.2
  have hEnd := hM.2
  have hAdj := fun q => (hM.1 q).1
  intro raw ha ha2
  let r := ASDWeightedGauge.endCoefficientDimension
  let b := ASDWeightedGauge.endCoefficientBasis
  let U (n : ℕ) : T 0 := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E (un n).val)
  have hU (n : ℕ) : CovariantSobolev.SmoothTensor F (U n) := (un n).property.2.1
  let inv (n : ℕ) : T 0 := fun q =>
    (frobenius_star (X := E.Fiber q)).compContinuousMultilinearMap (U n q)
  have hInv (n : ℕ) := original_smooth_end_tensor_star S 0 (U n) (hU n)
  let incl (q : P) := (ASDAdjoint.adjointSubmodule (E.Fiber q)).subtypeL
  let Gc (n : ℕ) : T 2 := fun q => (incl q).compContinuousMultilinearMap (a n q)
  have hGc (n : ℕ) : CovariantSobolev.SmoothTensor F (Gc n) :=
    (OriginalASDPhysicalSmallGaugeAndCoulombSlice.originalAdjointEnd_inclusion_commutesWithNativeJets
      S 2 (a n) (ha n)).1
  have hG2 (j : ℕ) (hj : 2+j ≤ m) : measured_limit μ 2 (fun n => read (Gc n) j) :=
    (same_adjoint_end_measured_slots S hTan hEnd hAdj 2 a ha j).mpr (ha2 j hj)
  have hG4 (j : ℕ) (hj : 2+j < m) : measured_limit μ 4 (fun n => read (Gc n) j) :=
    actual_end_measured_l4 S hGeom 2 Gc hGc j (hG2 j (by omega)) (hG2 (j+1) (by omega))
  obtain ⟨lift4,_,_,_,hLift4,_,_,_,_⟩ :=
    OriginalASDActualGaugeGroupFromItsPositiveEndJets.the_original_gauge_has_its_positive_jet_products_and_literal_group_operations S hGeom hTan hEnd
  obtain ⟨hU0,hU2,hU4⟩ :=
    actual_same_core_has_native_slot_limits S hTan hEnd lift4 hLift4 u un hu
  have hInv0 : bounded_limit μ (fun n => read (inv n) 0) := by
    have hf := bounded_linear_map μ (end_star_slots r (endRank 0) b)
      (fun n => read (U n) 0) (show bounded_limit μ (fun n => read (U n) 0) from hU0)
    have he : (fun n => read (inv n) 0) =
        (fun n q => end_star_slots r (endRank 0) b (read (U n) 0 q)) :=
      funext fun n => funext fun q => (hInv n).2 0 q
    rwa [he]
  have hInv2 (k : ℕ) (hk : 0 < k) (hkm : k ≤ m) :
      measured_limit μ 2 (fun n => read (inv n) k) := by
    have hf := measured_linear_map μ 2 (end_star_slots r (endRank k) b)
      (fun n => read (U n) k) (show measured_limit μ 2 (fun n => read (U n) k) from hU2 k hk hkm)
    have he : (fun n => read (inv n) k) =
        (fun n q => end_star_slots r (endRank k) b (read (U n) k q)) :=
      funext fun n => funext fun q => (hInv n).2 k q
    rwa [he]
  have hInv4 (k : ℕ) (hk : 0 < k) (hkm : k < m) :
      measured_limit μ 4 (fun n => read (inv n) k) := by
    have hf := measured_linear_map μ 4 (end_star_slots r (endRank k) b)
      (fun n => read (U n) k) (show measured_limit μ 4 (fun n => read (U n) k) from hU4 k hk hkm)
    have he : (fun n => read (inv n) k) =
        (fun n q => end_star_slots r (endRank k) b (read (U n) k q)) :=
      funext fun n => funext fun q => (hInv n).2 k q
    rwa [he]
  let Mul (q : P) := originalEndMultiplication (E.Fiber q)
  let p₁ (n : ℕ) : T 2 := fun q => blockProduct (Mul q) (U n q) (Gc n q)
  have hp₁ (n : ℕ) := ordered_product_reads S 0 2 (U n) (Gc n) (hU n) (hGc n)
  have hp₂ (j : ℕ) (hj : 2+j ≤ m) : measured_limit μ 2 (fun n => read (p₁ n) j) := by
    have he : (fun n => read (p₁ n) j) =
      (fun n q => ((splits j).map fun o => split_product r 0 2 o (endModelProduct r b)
        (read (U n) (OrderedSplit.left o) q) (read (Gc n) (OrderedSplit.right o) q)).sum) :=
      funext fun n => funext fun q => (hp₁ n).2 j q
    rw [he]
    apply measured_list_sum μ _ _
    intro o
    apply mixed_rank_product_measured μ r 0 2 m j o (by omega) (by omega) (endModelProduct r b)
      (fun n k => read (U n) k) (fun n k => read (Gc n) k)
    · intro k hk
      have e : k = 0 := by omega
      subst k
      exact hU0
    · intro k hk
      omega
    · intro k hk hkm
      exact hU2 k (by omega) (by omega)
    · intro k _ hkm
      exact hG2 k (by omega)
    · intro k hk hkm
      exact hU4 k (by omega) (by omega)
    · intro k _ hkm
      exact hG4 k (by omega)
  let p := p₁
  have hp (n : ℕ) := hp₁ n
  have hpL := hp₂
  have hp4 (j : ℕ) (hj : 2+j < m) : measured_limit μ 4 (fun n => read (p n) j) :=
    actual_end_measured_l4 S hGeom 2 p (fun n => (hp n).1) j (hpL j (by omega)) (hpL (j+1) hj)
  let w (n : ℕ) : T 2 := fun q => blockProduct (Mul q) (p n q) (inv n q)
  have hw (n : ℕ) := ordered_product_reads S 2 0 (p n) (inv n) (hp n).1 (hInv n).1
  have hwL (j : ℕ) (hj : 2+j ≤ m) : measured_limit μ 2 (fun n => read (w n) j) := by
    have he : (fun n => read (w n) j) =
      (fun n q => ((splits j).map fun o => split_product r 2 0 o (endModelProduct r b)
        (read (p n) (OrderedSplit.left o) q) (read (inv n) (OrderedSplit.right o) q)).sum) :=
      funext fun n => funext fun q => (hw n).2 j q
    rw [he]
    apply measured_list_sum μ _ _
    intro o
    apply mixed_rank_product_measured μ r 2 0 m j o (by omega) (by omega) (endModelProduct r b)
      (fun n k => read (p n) k) (fun n k => read (inv n) k)
    · intro k hk
      omega
    · intro k hk
      have e : k = 0 := by omega
      subst k
      exact hInv0
    · intro k _ hkm
      exact hpL k (by omega)
    · intro k hk hkm
      exact hInv2 k (by omega) (by omega)
    · intro k _ hkm
      exact hp4 k (by omega)
    · intro k hk hkm
      exact hInv4 k (by omega) (by omega)
  let zt n := conjugateTensor S (un n) (a n)
  have hW (n : ℕ) : w n = fun q => (incl q).compContinuousMultilinearMap (zt n q) := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro z
    let w₀ := (un n).val
    let z₀ : Fin 0 → Tan q := Fin.elim0
    have ha₁ : Fin.append z z₀ = z := by funext i; fin_cases i <;> rfl
    have ha₂ : Fin.append z₀ z = z := by funext i; fin_cases i <;> rfl
    have he₀ : w n q z = Mul q (p n q z) (inv n q z₀) := by
      have he := blockProduct_append (Mul q) (p n q) (inv n q) z z₀
      rw [ha₁] at he
      exact he
    have he₁ : p n q z = Mul q (U n q z₀) (Gc n q z) := by
      have he := blockProduct_append (Mul q) (U n q) (Gc n q) z₀ z
      rw [ha₂] at he
      exact he
    have hSInv :
        ((w₀.map q).toContinuousLinearMap).adjoint = (w₀.map q).symm.toContinuousLinearMap := by
      symm
      apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
      intro t s
      have h := w₀.hermitian q ((w₀.map q).symm t) s
      change inner ℂ ((w₀.map q) ((w₀.map q).symm t)) (w₀.map q s) =
        inner ℂ ((w₀.map q).symm t) s at h
      rw [ContinuousLinearEquiv.apply_symm_apply] at h
      exact h.symm
    rw [he₀]
    change ASDAdjoint.FrobeniusEnd.toEnd _ (Mul q (p n q z) (inv n q z₀)) =
      ASDAdjoint.AdjointFiber.toEnd _ (physicalFiberAction S
        (ASDWeightedGauge.ContinuousGauge.ofSmooth E w₀) q q (a n q z))
    rw [physical_fiber_end,he₁]
    apply ContinuousLinearMap.ext
    intro s
    change w₀.map q (ASDAdjoint.AdjointFiber.toEnd _ (a n q z)
      (((w₀.map q).toContinuousLinearMap).adjoint s)) = _
    rw [hSInv]
    rfl
  have hSmooth (n : ℕ) : CovariantSobolev.SmoothTensor Ad (zt n) := by
    have hws : CovariantSobolev.SmoothTensor F (w n) := (hw n).1
    rw [hW n] at hws
    exact (same_end_tensor_restricts_smoothly_to_adjoint S 2 _ hws
      (fun q args => (zt n q args).property)).1
  refine ⟨hSmooth,fun j hj => ?_⟩
  apply (same_adjoint_end_measured_slots S hTan hEnd hAdj 2 zt hSmooth j).mp
  have htotal : w = fun n q => (incl q).compContinuousMultilinearMap (zt n q) := funext hW
  have hL := hwL j hj
  rw [htotal] at hL
  exact hL

private theorem halfClock : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2*b)] with n hn
  change b ≤ n / 2
  omega

private theorem insertZeros {P X : Type*} [MeasurableSpace P] [NormedAddCommGroup X]
    {μ : Measure P} (v : ℕ → Lp X 2 μ) (h : Tendsto v atTop (𝓝 0))
    (f : ℕ → P → X) (hr : ∀ n, (v n : P → X) =ᵐ[μ] f n) :
    measured_limit μ 2 (fun n => if n % 2 = 0 then f (n / 2) else 0) := by
  let a : ℕ → Lp X 2 μ := fun n => if n % 2 = 0 then v (n / 2) else 0
  refine ⟨a,0,?_,?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp (h.comp halfClock))
    by_cases he : n % 2 = 0
    · simp only [a,if_pos he,Function.comp_apply,le_refl]
    · simp only [a,if_neg he,norm_zero]
      exact norm_nonneg _
  · intro n
    by_cases he : n % 2 = 0
    · simp only [a,if_pos he]
      exact hr _
    · simp only [a,if_neg he]
      exact Lp.coeFn_zero X 2 μ

private theorem eraseZeros {P X : Type*} [MeasurableSpace P] [NormedAddCommGroup X]
    {μ : Measure P} (f : ℕ → P → X)
    (h : measured_limit μ 2 (fun n => if n % 2 = 0 then f (n / 2) else 0)) :
    ∃ w : ℕ → Lp X 2 μ, Tendsto w atTop (𝓝 0) ∧ ∀ n, (w n : P → X) =ᵐ[μ] f n := by
  obtain ⟨v,V,hv,hr⟩ := h
  have hodd : (fun n : ℕ => v (2*n+1)) = fun _ => 0 := by
    funext n
    apply Lp.ext
    have h' := hr (2*n+1)
    simp only [if_neg (show (2*n+1) % 2 ≠ 0 by omega)] at h'
    exact h'.trans (Lp.coeFn_zero X 2 μ).symm
  have hzero : V = 0 := by
    have hclock : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
      tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun n hn => by omega
    have hh : Tendsto (fun n : ℕ => v (2*n+1)) atTop (𝓝 V) := hv.comp hclock
    rw [hodd] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  subst V
  have hclock : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun n hn => by omega
  refine ⟨fun n => v (2*n),hv.comp hclock,fun n => ?_⟩
  have h' := hr (2*n)
  simp only [if_pos (show (2*n) % 2 = 0 by omega),show 2*n/2 = n by omega] at h'
  exact h'

def MeasuredGaugePreservesTheWholeVanishingHighResidual : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → Measured S →
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (u : S.Gauge) (un : ℕ → ArrowCore S) (d : ℕ → EquationCore S),
      Tendsto (arrowRead S ∘ un) atTop (𝓝 u.val) →
      Tendsto (residualJet S ∘ d) atTop (𝓝 0) →
      ∃ d' : ℕ → EquationCore S,
        (∀ n q v, (d' n).val.val q v =
          physicalFiberAction S (ASDWeightedGauge.ContinuousGauge.ofSmooth S.bundle (un n).val)
            q q ((d n).val.val q v)) ∧
        Tendsto (residualJet S ∘ d') atTop (𝓝 0)

theorem the_same_measured_gauge_transports_the_whole_vanishing_residual_jet :
    MeasuredGaugePreservesTheWholeVanishingHighResidual.{u} := by
  classical
  intro K disk ν omega S hGeom hM
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro u un d hu hd
  let E := S.bundle
  let m := S.order
  let μ := S.measure
  let Ad := ASDAdjoint.AdjointModel
  let raw (a : ASDAdjoint.CovariantTensor E 2) :=
    CovariantSobolev.weightedJet Ad S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) a
  let z : ℕ → ASDAdjoint.CovariantTensor E 2 := fun n => (d n).val.val
  let idle (f : ℕ → ASDAdjoint.CovariantTensor E 2) (n : ℕ) :=
    if n % 2 = 0 then f (n / 2) else 0
  have hRead (f : ℕ → ASDAdjoint.CovariantTensor E 2) (j : ℕ) :
      (fun n => raw (idle f n) j) =
        fun n => if n % 2 = 0 then raw (f (n / 2)) j else 0 := by
    funext n
    by_cases h : n % 2 = 0
    · simp only [idle,if_pos h]
    · simp only [idle,if_neg h,raw,CovariantSobolev.weightedJet_zero]
  have hs (n : ℕ) : CovariantSobolev.SmoothTensor Ad (idle z n) := by
    by_cases h : n % 2 = 0
    · simp only [idle,if_pos h]
      exact (d (n / 2)).val.property.1
    · simp only [idle,if_neg h]
      exact CovariantSobolev.SmoothTensor_zero Ad 2
  have h2 (j : ℕ) (hj : 2+j ≤ m) :
      measured_limit μ 2 (fun n => raw (idle z n) j) := by
    rw [hRead]
    let i : Fin (m-2+1) := ⟨j,by omega⟩
    have hlim : Tendsto (fun n => (residualJet S (d n)).ofLp i) atTop (𝓝 0) :=
      ((PiLp.continuous_apply 2 _ i).tendsto 0).comp hd
    exact insertZeros _ hlim (fun n => raw (z n) j)
      (fun n => ((d n).val.property.2 i).coeFn_toLp)
  let U : ℕ → ArrowCore S := fun n => un (n / 2)
  have hu' : Tendsto (arrowRead S ∘ U) atTop (𝓝 u.val) := hu.comp halfClock
  obtain ⟨ht,hL⟩ := conjugatedSlotLimits S hGeom hM u U hu' (idle z) hs h2
  let z' n := conjugateTensor S (un n) (z n)
  have he (n : ℕ) : conjugateTensor S (U n) (idle z n) = idle z' n := by
    by_cases h : n % 2 = 0
    · simp only [idle,if_pos h,z',U]
    · simp only [idle,if_neg h]
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      change physicalFiberAction S (ASDWeightedGauge.ContinuousGauge.ofSmooth E (U n).val) q q 0 = 0
      exact map_zero _
  have hsm (n : ℕ) : CovariantSobolev.SmoothTensor Ad (z' n) := by
    have h := ht (2*n)
    simp only [U,idle,if_pos (show 2*n%2=0 by omega),show 2*n/2=n by omega] at h
    exact h
  let X (j : Fin (m-2+1)) := CovariantSobolev.JetValue
    (n := 4) (r := ASDDomains.coefficientDimension) 2 j.val
  have hslt (j : Fin (m-2+1)) :
      ∃ w : ℕ → Lp (X j) 2 μ, Tendsto w atTop (𝓝 0) ∧
        ∀ n, (w n : P → X j) =ᵐ[μ] raw (z' n) j.val := by
    have hm : 4 ≤ m := hGeom.order_admissible
    have h := hL j.val (by have := j.isLt; omega)
    have hr : (fun n => raw (conjugateTensor S (U n) (idle z n)) j.val) =
        (fun n => raw (idle z' n) j.val) := funext fun n => by rw [he]
    rw [hr,hRead] at h
    exact eraseZeros _ h
  choose w hw hw' using hslt
  let d' (n : ℕ) : EquationCore S :=
    ⟨⟨z' n,hsm n,fun j => (Lp.memLp (w j n)).ae_eq (hw' j n)⟩,
      coverTransport S (un n) (z n) (d n).property⟩
  refine ⟨d',fun _ _ _ => rfl,?_⟩
  have hslot (n : ℕ) (j : Fin (m-2+1)) : (residualJet S (d' n)).ofLp j = w j n :=
    Lp.ext (((d' n).val.property.2 j).coeFn_toLp.trans (hw' j n).symm)
  let Z : ∀ j : Fin (m-2+1), Lp (X j) 2 μ := fun _ => 0
  have hw0 : Tendsto (fun n => fun j => w j n) atTop (𝓝 Z) :=
    tendsto_pi_nhds.mpr hw
  have hh := (PiLp.continuous_toLp 2 _ |>.tendsto Z).comp hw0
  exact hh.congr fun n => PiLp.ext fun j => (hslot n j).symm


open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``coverTransport
  let some (.thmInfo info) := env.find? decl | throwError "B3030 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``model_conjugation_value, 3),
    (``physical_fiber_end, 9),
    (``model_unitary_apply_adjoint, 2),
    (``originalDeckUnitaryAction_hasLiteralEquivalence, 3)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B3030 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B3030_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B3030 unexpected axioms {decl} {axs}"
  logInfo m!"B3030_STD3 {decl} {axs}"


open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``conjugatedSlotLimits
  let some (.thmInfo info) := env.find? decl | throwError "B3030 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice.originalAdjointEnd_inclusion_commutesWithNativeJets, 8),
    (``KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits.same_adjoint_end_measured_slots, 12),
    (``actual_end_measured_l4, 11),
    (``KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets.the_original_gauge_has_its_positive_jet_products_and_literal_group_operations, 8),
    (``actual_same_core_has_native_slot_limits, 12),
    (``original_smooth_end_tensor_star, 8),
    (``bounded_linear_map, 4),
    (``measured_linear_map, 5),
    (``ordered_product_reads, 11),
    (``mixed_rank_product_measured, 18),
    (``blockProduct_append, 5),
    (``physical_fiber_end, 9),
    (``same_end_tensor_restricts_smoothly_to_adjoint, 9)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B3030 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B3030_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B3030 unexpected axioms {decl} {axs}"
  logInfo m!"B3030_STD3 {decl} {axs}"


open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_same_measured_gauge_transports_the_whole_vanishing_residual_jet
  let some (.thmInfo info) := env.find? decl | throwError "B3030 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``coverTransport, 8),
    (``conjugatedSlotLimits, 13),
    (``insertZeros, 4),
    (``eraseZeros, 2),
    (``KnotHolonomy.FullContracts20261013.CovariantSobolev.SmoothTensor_zero, 2),
    (``KnotHolonomy.FullContracts20261013.CovariantSobolev.weightedJet_zero, 6)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B3030 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B3030_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B3030 unexpected axioms {decl} {axs}"
  logInfo m!"B3030_STD3 {decl} {axs}"

#print axioms the_same_measured_gauge_transports_the_whole_vanishing_residual_jet
end KnotHolonomy.ProofExecution20261113.OriginalFullResidualJetsAreTransportedByTheirMeasuredGauge
