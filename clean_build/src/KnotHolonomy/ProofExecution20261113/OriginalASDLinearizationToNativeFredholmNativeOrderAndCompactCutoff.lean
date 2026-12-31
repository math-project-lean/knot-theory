import KnotHolonomy.FullContracts20261013.ASDSetup

import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedAtlasAndFredholm

import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix

import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCompactModelDefect

import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAtlasFredholmAssembly

import KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich

import KnotHolonomy.ProofExecution20261113.OriginalASDCutoffCommutatorRealization

import KnotHolonomy.ProofExecution20261113.OriginalAxisASDWeakAdjointDomain

import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing

import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedCarrierEquivalences

import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph

import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel

import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay

import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Topology.Constructions

import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness



import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeJets

import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeCoreTransport


import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeSourceH1Read


import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeHigherLocalRellich


import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeTargetCoverRead

import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeTargetCompactWeakGraph

noncomputable section







open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism

open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise

set_option autoImplicit false

set_option Elab.async false

set_option maxHeartbeats 4500000

set_option debug.skipKernelTC false



namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm



universe u v



/-!

Actual constructions for corrected contract r2. The previous contract's

obstruction candidates remain preserved in temp/LAST_LOCAL_CANDIDATE.lean.

The required public ASD theorem is still under construction.

-/



































































































































































































set_option maxHeartbeats 500000

section ActualOriginalLiteralJetRestriction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (p l k : ℕ) (hlk : l ≤ k)

def actualOriginalJetRestriction :
    ASDDomains.JetSpace S.measure p k →L[ℝ] ASDDomains.JetSpace S.measure p l := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let B (j : Fin (k+1)) : Type := Lp
    (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p j.val) 2 S.measure
  let C (j : Fin (l+1)) : Type := Lp
    (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p j.val) 2 S.measure
  let Q : ASDDomains.JetSpace S.measure p k →L[ℝ] (∀ j : Fin (l+1), C j) :=
    ContinuousLinearMap.pi (fun j : Fin (l+1) =>
      (PiLp.proj (𝕜 := ℝ) 2 B (Fin.castLE (Nat.succ_le_succ hlk) j) :
        ASDDomains.JetSpace S.measure p k →L[ℝ] C j))
  exact (PiLp.continuousLinearEquiv 2 ℝ C).symm.toContinuousLinearMap.comp Q

theorem actual_original_jet_restriction_value (x : ASDDomains.JetSpace S.measure p k) :
    actualOriginalJetRestriction S p l k hlk x =
      WithLp.toLp 2 (fun j : Fin (l+1) => x (Fin.castLE (Nat.succ_le_succ hlk) j)) := rfl

def actualOriginalCoreRestriction
    (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) :
    ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p l := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  exact ⟨⟨b.val.val,b.val.property.1,
    fun j => b.val.property.2 (Fin.castLE (Nat.succ_le_succ hlk) j)⟩,b.property⟩

theorem actual_original_core_restriction_jet_value
    (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) :
    actualOriginalJetRestriction S p l k hlk
      (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k b) =
      ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p l
        (actualOriginalCoreRestriction S p l k hlk b) := rfl

theorem actual_original_jet_restriction_maps_sobolev_set
    (x : ASDDomains.JetSpace S.measure p k)
    (hx : x ∈ ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) :
    actualOriginalJetRestriction S p l k hlk x ∈
      ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p l := by
  let R := actualOriginalJetRestriction S p l k hlk
  have hmap : Set.MapsTo R
      (Set.range (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k))
      (Set.range (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p l)) := by
    rintro _ ⟨b,rfl⟩
    exact ⟨actualOriginalCoreRestriction S p l k hlk b,rfl⟩
  have hclosed : IsClosed (R ⁻¹' closure (Set.range
      (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p l))) :=
    isClosed_closure.preimage R.continuous
  have hsub : Set.range (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) ⊆
      R ⁻¹' closure (Set.range (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p l)) := by
    intro y hy
    exact subset_closure (hmap hy)
  exact (closure_minimal hsub hclosed) hx

theorem actual_original_jet_restriction_injOn_sobolev_set (hGeom : S.GeometryConditions) :
    Set.InjOn (actualOriginalJetRestriction S p l k hlk)
      (ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro x hx y hy hxy
  let xx : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k := ⟨x,hx⟩
  let yy : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint p k := ⟨y,hy⟩
  have hz : ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k xx =
      ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k yy := by
    exact congrArg (fun z : ASDDomains.JetSpace S.measure p l => z 0) hxy
  have heq := KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness.zeroJet_injective
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val
      S.nativeAdjoint p k hGeom.volume hz
  exact congrArg Subtype.val heq


end ActualOriginalLiteralJetRestriction






section ActualOriginalSourceOrderInclusion

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (l k : ℕ) (hlk : l ≤ k)
variable (SXl : Submodule ℝ (ASDLinearization.SourceSpace S.measure l))
variable (SXk : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
variable (hSXl : (SXl : Set (ASDLinearization.SourceSpace S.measure l)) =
  ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint l)
variable (hSXk : (SXk : Set (ASDLinearization.SourceSpace S.measure k)) =
  ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)

def actualOriginalSourceCarrierRestriction : SXk →L[ℝ] SXl := by
  let R := (actualOriginalJetRestriction S 1 l k hlk).comp SXk.subtypeL
  exact R.codRestrict SXl (fun x => by
    have hx : (x : ASDLinearization.SourceSpace S.measure k) ∈
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint k := by
      rw [←hSXk]
      exact x.property
    change R x ∈ (SXl : Set (ASDLinearization.SourceSpace S.measure l))
    rw [hSXl]
    exact actual_original_jet_restriction_maps_sobolev_set S 1 l k hlk x.val hx)

theorem actual_original_source_carrier_restriction_jet_value (x : SXk) :
    (actualOriginalSourceCarrierRestriction S l k hlk SXl SXk hSXl hSXk x :
      ASDLinearization.SourceSpace S.measure l) = actualOriginalJetRestriction S 1 l k hlk x.val := rfl

variable (Xl Xk : Type v)
variable [NormedAddCommGroup Xl] [NormedSpace ℝ Xl]
variable [NormedAddCommGroup Xk] [NormedSpace ℝ Xk]
variable (IXl : Xl ≃L[ℝ] SXl) (IXk : Xk ≃L[ℝ] SXk)

def actualOriginalSourceOrderInclusion : Xk →L[ℝ] Xl :=
  IXl.symm.toContinuousLinearMap.comp
    ((actualOriginalSourceCarrierRestriction S l k hlk SXl SXk hSXl hSXk).comp
      IXk.toContinuousLinearMap)

theorem actual_original_source_order_inclusion_jet_value (x : Xk) :
    (IXl (actualOriginalSourceOrderInclusion S l k hlk SXl SXk hSXl hSXk Xl Xk IXl IXk x) :
      ASDLinearization.SourceSpace S.measure l) =
      actualOriginalJetRestriction S 1 l k hlk (IXk x).val := by
  change (IXl (IXl.symm _) : ASDLinearization.SourceSpace S.measure l) = _
  rw [IXl.apply_symm_apply]
  rfl

theorem actual_original_source_order_inclusion_injective (hGeom : S.GeometryConditions) :
    Function.Injective (actualOriginalSourceOrderInclusion S l k hlk SXl SXk hSXl hSXk Xl Xk IXl IXk) := by
  intro x y hxy
  apply IXk.injective
  apply Subtype.ext
  apply actual_original_jet_restriction_injOn_sobolev_set S 1 l k hlk hGeom
  · change (IXk x).val ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint k
    rw [←hSXk]
    exact (IXk x).property
  · change (IXk y).val ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint k
    rw [←hSXk]
    exact (IXk y).property
  · have h := congrArg (fun z : Xl => (IXl z : ASDLinearization.SourceSpace S.measure l)) hxy
    simpa only [actual_original_source_order_inclusion_jet_value] using h


end ActualOriginalSourceOrderInclusion






section ActualOriginalTargetLiteralJetRestriction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (l k : ℕ) (hlk : l ≤ k)

def actualOriginalTargetJetRestriction :
    ASDLinearization.TargetSpace S.measure k →L[ℝ] ASDLinearization.TargetSpace S.measure l :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (ASDDomains.JetSpace S.measure 0 (l-1))
    (ASDDomains.JetSpace S.measure 2 (l-1))).symm.toContinuousLinearMap.comp
    (((actualOriginalJetRestriction S 0 (l-1) (k-1) (Nat.sub_le_sub_right hlk 1)).comp
      (actualOriginalTargetScalarJetProjection S k)).prod
      ((actualOriginalJetRestriction S 2 (l-1) (k-1) (Nat.sub_le_sub_right hlk 1)).comp
        (actualOriginalTargetTwoFormJetProjection S k)))

theorem actual_original_target_jet_restriction_value (x : ASDLinearization.TargetSpace S.measure k) :
    actualOriginalTargetJetRestriction S l k hlk x = WithLp.toLp 2
      (actualOriginalJetRestriction S 0 (l-1) (k-1) (Nat.sub_le_sub_right hlk 1) (WithLp.ofLp x).1,
       actualOriginalJetRestriction S 2 (l-1) (k-1) (Nat.sub_le_sub_right hlk 1) (WithLp.ofLp x).2) := rfl

theorem actual_original_target_jet_restriction_maps_core
    (x : ASDLinearization.TargetSpace S.measure k)
    (hx : x ∈ ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint k) :
    actualOriginalTargetJetRestriction S l k hlk x ∈
      ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint l := by
  obtain ⟨b0,b2,F,hx,hF⟩ := hx
  refine ⟨actualOriginalCoreRestriction S 0 (l-1) (k-1) (Nat.sub_le_sub_right hlk 1) b0,
    actualOriginalCoreRestriction S 2 (l-1) (k-1) (Nat.sub_le_sub_right hlk 1) b2,F,?_,hF⟩
  rw [hx]
  rfl

theorem actual_original_target_jet_restriction_maps_target_set
    (x : ASDLinearization.TargetSpace S.measure k)
    (hx : x ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint k) :
    actualOriginalTargetJetRestriction S l k hlk x ∈
      ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint l := by
  let R := actualOriginalTargetJetRestriction S l k hlk
  have hsub : ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint k ⊆
      R ⁻¹' closure (ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint l) := by
    intro y hy
    exact subset_closure (actual_original_target_jet_restriction_maps_core S l k hlk y hy)
  exact (closure_minimal hsub (isClosed_closure.preimage R.continuous)) hx

theorem actual_original_target_scalar_jet_mem_sobolev_set
    (x : ASDLinearization.TargetSpace S.measure k)
    (hx : x ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint k) :
    (WithLp.ofLp x).1 ∈ ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 0 (k-1) := by
  let R := actualOriginalTargetScalarJetProjection S k
  have hmap : ∀ y ∈ ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint k,
      R y ∈ ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 (k-1) := by
    rintro y ⟨b0,b2,F,hy,hF⟩
    rw [hy]
    exact subset_closure ⟨b0,rfl⟩
  exact closure_minimal hmap (isClosed_closure.preimage R.continuous) hx

theorem actual_original_target_two_form_jet_mem_sobolev_set
    (x : ASDLinearization.TargetSpace S.measure k)
    (hx : x ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint k) :
    (WithLp.ofLp x).2 ∈ ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 (k-1) := by
  let R := actualOriginalTargetTwoFormJetProjection S k
  have hmap : ∀ y ∈ ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint k,
      R y ∈ ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 2 (k-1) := by
    rintro y ⟨b0,b2,F,hy,hF⟩
    rw [hy]
    exact subset_closure ⟨b2,rfl⟩
  exact closure_minimal hmap (isClosed_closure.preimage R.continuous) hx

theorem actual_original_target_jet_restriction_injOn_target_set (hGeom : S.GeometryConditions) :
    Set.InjOn (actualOriginalTargetJetRestriction S l k hlk)
      (ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint k) := by
  intro x hx y hy hxy
  have h0 := congrArg (fun z : ASDLinearization.TargetSpace S.measure l => (WithLp.ofLp z).1) hxy
  have h2 := congrArg (fun z : ASDLinearization.TargetSpace S.measure l => (WithLp.ofLp z).2) hxy
  have h0eq := actual_original_jet_restriction_injOn_sobolev_set
    S 0 (l-1) (k-1) (Nat.sub_le_sub_right hlk 1) hGeom
    (actual_original_target_scalar_jet_mem_sobolev_set S k x hx)
    (actual_original_target_scalar_jet_mem_sobolev_set S k y hy) h0
  have h2eq := actual_original_jet_restriction_injOn_sobolev_set
    S 2 (l-1) (k-1) (Nat.sub_le_sub_right hlk 1) hGeom
    (actual_original_target_two_form_jet_mem_sobolev_set S k x hx)
    (actual_original_target_two_form_jet_mem_sobolev_set S k y hy) h2
  have h : WithLp.ofLp x = WithLp.ofLp y := Prod.ext h0eq h2eq
  exact congrArg (WithLp.toLp 2) h


end ActualOriginalTargetLiteralJetRestriction






section ActualOriginalTargetOrderInclusion

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (l k : ℕ) (hlk : l ≤ k)
variable (TYl : Submodule ℝ (ASDLinearization.TargetSpace S.measure l))
variable (TYk : Submodule ℝ (ASDLinearization.TargetSpace S.measure k))
variable (hTYl : (TYl : Set (ASDLinearization.TargetSpace S.measure l)) =
  ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint l)
variable (hTYk : (TYk : Set (ASDLinearization.TargetSpace S.measure k)) =
  ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)

def actualOriginalTargetCarrierRestriction : TYk →L[ℝ] TYl := by
  let R := (actualOriginalTargetJetRestriction S l k hlk).comp TYk.subtypeL
  exact R.codRestrict TYl (fun x => by
    have hx : (x : ASDLinearization.TargetSpace S.measure k) ∈
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint k := by
      rw [←hTYk]
      exact x.property
    change R x ∈ (TYl : Set (ASDLinearization.TargetSpace S.measure l))
    rw [hTYl]
    exact actual_original_target_jet_restriction_maps_target_set S l k hlk x.val hx)

theorem actual_original_target_carrier_restriction_jet_value (x : TYk) :
    (actualOriginalTargetCarrierRestriction S l k hlk TYl TYk hTYl hTYk x :
      ASDLinearization.TargetSpace S.measure l) = actualOriginalTargetJetRestriction S l k hlk x.val := rfl

variable (Yl : Type) (Yk : Type v)
variable [NormedAddCommGroup Yl] [NormedSpace ℝ Yl]
variable [NormedAddCommGroup Yk] [NormedSpace ℝ Yk]
variable (IYl : Yl ≃L[ℝ] TYl) (IYk : Yk ≃L[ℝ] TYk)

def actualOriginalTargetOrderInclusion : Yk →L[ℝ] Yl :=
  IYl.symm.toContinuousLinearMap.comp
    ((actualOriginalTargetCarrierRestriction S l k hlk TYl TYk hTYl hTYk).comp
      IYk.toContinuousLinearMap)

theorem actual_original_target_order_inclusion_jet_value (x : Yk) :
    (IYl (actualOriginalTargetOrderInclusion S l k hlk TYl TYk hTYl hTYk Yl Yk IYl IYk x) :
      ASDLinearization.TargetSpace S.measure l) =
      actualOriginalTargetJetRestriction S l k hlk (IYk x).val := by
  change (IYl (IYl.symm _) : ASDLinearization.TargetSpace S.measure l) = _
  rw [IYl.apply_symm_apply]
  rfl

theorem actual_original_target_order_inclusion_injective (hGeom : S.GeometryConditions) :
    Function.Injective (actualOriginalTargetOrderInclusion S l k hlk TYl TYk hTYl hTYk Yl Yk IYl IYk) := by
  intro x y hxy
  apply IYk.injective
  apply Subtype.ext
  apply actual_original_target_jet_restriction_injOn_target_set S l k hlk hGeom
  · rw [←hTYk]
    exact (IYk x).property
  · rw [←hTYk]
    exact (IYk y).property
  · have h := congrArg (fun z : Yl => (IYl z : ASDLinearization.TargetSpace S.measure l)) hxy
    simpa only [actual_original_target_order_inclusion_jet_value] using h


end ActualOriginalTargetOrderInclusion







section ActualOriginalCoverCutoffJetSymbol

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

def actualOriginalCoverCutoffJetSymbol (p : ℕ) (ell : Model 4 →L[ℝ] ℝ) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (p+1) => Model 4)
    ASDAdjoint.AdjointModel).symm.toLinearIsometry.toContinuousLinearMap.comp
      (ContinuousLinearMap.smulRightL ℝ (Model 4)
        (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) ell)

theorem actual_original_cover_cutoff_jet_symbol_value (p : ℕ) (ell : Model 4 →L[ℝ] ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (w : Fin (p+1) → Model 4) :
    actualOriginalCoverCutoffJetSymbol p ell T w = ell (w 0) • T (fun j => w j.succ) := rfl

theorem actual_original_cover_cutoff_jet_symbol_norm (p : ℕ) (ell : Model 4 →L[ℝ] ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :
    ‖actualOriginalCoverCutoffJetSymbol p ell T‖ = ‖ell‖ * ‖T‖ := by
  change ‖ContinuousLinearMap.uncurryLeft (Ei := fun _ : Fin (p+1) => Model 4)
    (ContinuousLinearMap.smulRight ell T)‖ = _
  rw [ContinuousLinearMap.uncurryLeft_norm,ContinuousLinearMap.norm_smulRight_apply]

theorem actual_original_cover_cutoff_jet_symbol_reconstruct (p : ℕ) (ell : Model 4 →L[ℝ] ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :
    fullCoverTensorReconstruct (p+1) (fun alpha =>
      ell (EuclideanSpace.basisFun (Fin 4) ℝ (alpha 0)) •
        T (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (alpha j.succ))) =
      actualOriginalCoverCutoffJetSymbol p ell T := by
  simpa only [actual_original_cover_cutoff_jet_symbol_value] using
    full_cover_tensor_reconstruct_exact (p+1) (actualOriginalCoverCutoffJetSymbol p ell T)

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

theorem actual_original_cover_first_jet_cutoff_leibniz
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (p : ℕ)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (chi : Model 4 → ℝ)
    (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (z : Model 4) (hchi : DifferentiableAt ℝ chi z) (htheta : DifferentiableAt ℝ theta z) :
    actualOriginalCoverFirstJetTensor S hGeom s p B (fun w => chi w • theta w) z =
      chi z • actualOriginalCoverFirstJetTensor S hGeom s p B theta z +
        actualOriginalCoverCutoffJetSymbol p (fderiv ℝ chi z) (theta z) := by
  have hprod (v : Model 4) : fderiv ℝ (fun w => chi w • theta w) z v =
      chi z • fderiv ℝ theta z v + fderiv ℝ chi z v • theta z := by
    rw [fderiv_fun_smul (c := chi) (f := theta) hchi htheta]
    rfl
  rw [←actual_original_cover_cutoff_jet_symbol_reconstruct]
  unfold actualOriginalCoverFirstJetTensor
  rw [←map_smul,←map_add]
  apply congrArg (fullCoverTensorReconstruct (F := ASDAdjoint.AdjointModel) (p+1))
  funext alpha
  simp only [Pi.add_apply,Pi.smul_apply,hprod,_root_.add_apply,
    _root_.smul_apply,map_smul,smul_add,smul_sub,Finset.smul_sum,smul_smul]
  simp only [mul_comm]
  abel


end ActualOriginalCoverCutoffJetSymbol







section ActualCoverBoundedL2OperatorField

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem actual_cover_bounded_operator_field_Lp_exists
    (mu : Measure (Model 4)) (Q : Model 4 → F →L[ℝ] G)
    (hQ : AEStronglyMeasurable Q mu) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ z, ‖Q z‖ ≤ M) :
    ∃ R : Lp F 2 mu →L[ℝ] Lp G 2 mu, ‖R‖ ≤ M ∧
      ∀ u : Lp F 2 mu, (fun z => R u z) =ᵐ[mu] fun z => Q z (u z) := by
  have hm (u : Lp F 2 mu) : MemLp (fun z => Q z (u z)) 2 mu :=
    (Lp.memLp u).of_le_mul
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := G)).continuous.comp_aestronglyMeasurable
        (hQ.prodMk (Lp.aestronglyMeasurable u)))
      (Eventually.of_forall fun z => ((Q z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)))
  let m : Lp F 2 mu → Lp G 2 mu := fun u => (hm u).toLp _
  have hv (u : Lp F 2 mu) : (fun z => m u z) =ᵐ[mu] fun z => Q z (u z) := (hm u).coeFn_toLp
  let q : Lp F 2 mu →ₗ[ℝ] Lp G 2 mu := {
    toFun := m
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [hv (u+v),hv u,hv v,Lp.coeFn_add u v,Lp.coeFn_add (m u) (m v)]
        with z h1 h2 h3 h4 h5
      change m (u+v) z = (m u + m v) z
      simp only [Pi.add_apply] at h4 h5
      rw [h1,h5,h4,map_add,h2,h3]
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [hv (c • u),hv u,Lp.coeFn_smul c u,Lp.coeFn_smul c (m u)]
        with z h1 h2 h3 h4
      change m (c • u) z = (c • m u) z
      simp only [Pi.smul_apply] at h3 h4
      rw [h1,h4,h3,map_smul,h2] }
  have hnorm (u : Lp F 2 mu) : ‖q u‖ ≤ M * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hv u] with z hz
    rw [show q u z = m u z from rfl,hz]
    exact ((Q z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))
  exact ⟨q.mkContinuous M hnorm,q.mkContinuous_norm_le hM hnorm,hv⟩

def actualCoverBoundedOperatorFieldLp
    (mu : Measure (Model 4)) (Q : Model 4 → F →L[ℝ] G)
    (hQ : AEStronglyMeasurable Q mu) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ z, ‖Q z‖ ≤ M) : Lp F 2 mu →L[ℝ] Lp G 2 mu :=
  (actual_cover_bounded_operator_field_Lp_exists mu Q hQ M hM hb).choose

theorem actual_cover_bounded_operator_field_Lp_norm
    (mu : Measure (Model 4)) (Q : Model 4 → F →L[ℝ] G)
    (hQ : AEStronglyMeasurable Q mu) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ z, ‖Q z‖ ≤ M) :
    ‖actualCoverBoundedOperatorFieldLp mu Q hQ M hM hb‖ ≤ M :=
  (actual_cover_bounded_operator_field_Lp_exists mu Q hQ M hM hb).choose_spec.1

theorem actual_cover_bounded_operator_field_Lp_value
    (mu : Measure (Model 4)) (Q : Model 4 → F →L[ℝ] G)
    (hQ : AEStronglyMeasurable Q mu) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ z, ‖Q z‖ ≤ M) (u : Lp F 2 mu) :
    (fun z => actualCoverBoundedOperatorFieldLp mu Q hQ M hM hb u z) =ᵐ[mu]
      fun z => Q z (u z) :=
  (actual_cover_bounded_operator_field_Lp_exists mu Q hQ M hM hb).choose_spec.2 u


end ActualCoverBoundedL2OperatorField






section ActualOriginalCoverCutoffJetLpMultiplier

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

local instance actualCutoffTensorNormedAddCommGroup (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup

local instance actualCutoffTensorNormedSpace (p : ℕ) : NormedSpace ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actual_original_cover_cutoff_jet_symbol_opNorm_le (p : ℕ) (ell : Model 4 →L[ℝ] ℝ) :
    ‖actualOriginalCoverCutoffJetSymbol p ell‖ ≤ ‖ell‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ell)
  intro T
  exact (actual_original_cover_cutoff_jet_symbol_norm p ell T).le

theorem actual_original_cover_cutoff_jet_symbol_continuous (p : ℕ) :
    Continuous (actualOriginalCoverCutoffJetSymbol p) := by
  let T0 : Type := ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel
  let R := ContinuousLinearMap.smulRightL ℝ (Model 4) T0
  let A := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (p+1) => Model 4)
    ASDAdjoint.AdjointModel).symm.toLinearIsometry.toContinuousLinearMap
  exact R.continuous.const_clm_comp A

theorem actual_original_cover_cutoff_jet_symbol_field_bounded (p : ℕ)
    (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖actualOriginalCoverCutoffJetSymbol p (fderiv ℝ chi z)‖ ≤ M := by
  obtain ⟨M0,hM0⟩ := hc.isCompact.exists_bound_of_continuousOn
    ((hchi.continuous_fderiv (by simp)).continuousOn)
  refine ⟨max M0 0,le_max_right _ _,?_⟩
  intro z
  have h := actual_original_cover_cutoff_jet_symbol_opNorm_le p (fderiv ℝ chi z)
  by_cases hz : z ∈ tsupport chi
  · exact h.trans ((hM0 z hz).trans (le_max_left _ _))
  · rw [fderiv_of_notMem_tsupport ℝ hz,norm_zero] at h
    rw [fderiv_of_notMem_tsupport ℝ hz]
    exact h.trans (le_max_right _ _)

theorem actual_original_cover_cutoff_jet_symbol_aestronglyMeasurable
    (p : ℕ) (mu : Measure (Model 4)) (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) :
    AEStronglyMeasurable (fun z => actualOriginalCoverCutoffJetSymbol p (fderiv ℝ chi z)) mu := by
  have hfield : Continuous (fun z => actualOriginalCoverCutoffJetSymbol p (fderiv ℝ chi z)) :=
    (actual_original_cover_cutoff_jet_symbol_continuous p).comp
      (hchi.continuous_fderiv (by simp))
  let : SecondCountableTopologyEither (Model 4)
      ((ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) :=
    ⟨Or.inl inferInstance⟩
  exact hfield.aestronglyMeasurable

def actualOriginalCoverCutoffJetMultiplier (p : ℕ) (mu : Measure (Model 4))
    (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi) :
    Lp (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) 2 mu →L[ℝ]
      Lp (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) 2 mu :=
  by
    let bound := actual_original_cover_cutoff_jet_symbol_field_bounded p chi hchi hc
    exact actualCoverBoundedOperatorFieldLp
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
      (G := ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel)
      mu (fun z => actualOriginalCoverCutoffJetSymbol p (fderiv ℝ chi z))
      (actual_original_cover_cutoff_jet_symbol_aestronglyMeasurable p mu chi hchi)
      bound.choose bound.choose_spec.1 bound.choose_spec.2

theorem actual_original_cover_cutoff_jet_multiplier_value (p : ℕ) (mu : Measure (Model 4))
    (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (u : Lp (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) 2 mu) :
    (fun z => actualOriginalCoverCutoffJetMultiplier p mu chi hchi hc u z) =ᵐ[mu]
      fun z => actualOriginalCoverCutoffJetSymbol p (fderiv ℝ chi z) (u z) := by
  let bound := actual_original_cover_cutoff_jet_symbol_field_bounded p chi hchi hc
  exact actual_cover_bounded_operator_field_Lp_value
    (F := ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (G := ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel)
    mu (fun z => actualOriginalCoverCutoffJetSymbol p (fderiv ℝ chi z))
    (actual_original_cover_cutoff_jet_symbol_aestronglyMeasurable p mu chi hchi)
    bound.choose bound.choose_spec.1 bound.choose_spec.2 u

theorem actual_original_cover_cutoff_jet_multiplier_compact_comp
    (p : ℕ) (mu : Measure (Model 4))
    (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : X →L[ℝ] Lp
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) 2 mu)
    (hJ : IsCompactOperator (J : X → Lp
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) 2 mu)) :
    IsCompactOperator ((actualOriginalCoverCutoffJetMultiplier p mu chi hchi hc).comp J : X → Lp
      (ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel) 2 mu) :=
  hJ.clm_comp (actualOriginalCoverCutoffJetMultiplier p mu chi hchi hc)


end ActualOriginalCoverCutoffJetLpMultiplier







section ActualOriginalSourceCompactTensorReconstruction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

def actualOriginalLowerJetTensorReturn (k j : ℕ) (hj : j+1 ≤ k) :
    (actualOriginalLowerJetReadIndex k → Lp FullCoverMatrix 2 (volume : Measure (Model 4))) →L[ℝ]
      Lp (ContinuousMultilinearMap ℝ
        (fun _ : Fin (CovariantSobolev.tensorRank 1 j) => Model 4) ASDAdjoint.AdjointModel)
        2 (volume : Measure (Model 4)) := by
  classical
  let r := CovariantSobolev.tensorRank 1 j
  let R (beta : Fin r → Fin 4) :=
    (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin r => Model 4) ASDAdjoint.AdjointModel
      (fullCoverCoordinateMonomial r beta)).comp originalAdjointMatrixReturn
  exact ∑ beta : Fin r → Fin 4,
    ((R beta).compLpL 2 (volume : Measure (Model 4))).comp
      (ContinuousLinearMap.proj (⟨⟨j,Nat.lt_of_succ_le hj⟩,beta⟩ : actualOriginalLowerJetReadIndex k))

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
variable (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
variable (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
  ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)
variable (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (j : ℕ) (hj : j+1 ≤ k) (s : Completion.Surface d)
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX)
variable (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hpsiL : tsupport psi ⊆ L)

def actualOriginalSourceHigherCompactTensorRead : X →L[ℝ] Lp
    (ContinuousMultilinearMap ℝ (fun _ : Fin (CovariantSobolev.tensorRank 1 j) => Model 4)
      ASDAdjoint.AdjointModel) 2 (volume : Measure (Model 4)) :=
  (actualOriginalLowerJetTensorReturn k j hj).comp
    (actualOriginalSourceAllLowerJetCompactRead S k SX hSX hGeom hP s L hL hLU X IX psi hpsi hpsiL)

theorem actual_original_source_higher_compact_tensor_read_isCompactOperator :
    IsCompactOperator (actualOriginalSourceHigherCompactTensorRead
      S k SX hSX hGeom hP j hj s L hL hLU X IX psi hpsi hpsiL : X → Lp
        (ContinuousMultilinearMap ℝ (fun _ : Fin (CovariantSobolev.tensorRank 1 j) => Model 4)
          ASDAdjoint.AdjointModel) 2 (volume : Measure (Model 4))) :=
  (actual_original_source_all_lower_jet_read_isCompactOperator
    S k SX hSX hGeom hP s L hL hLU X IX psi hpsi hpsiL).clm_comp
      (actualOriginalLowerJetTensorReturn k j hj)

theorem actual_original_source_higher_compact_tensor_read_coeff_value
    (c : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint k →₀ ℝ) :
    (fun z => actualOriginalSourceHigherCompactTensorRead
      S k SX hSX hGeom hP j hj s L hL hLU X IX psi hpsi hpsiL
      (actualOriginalSourceCoefficientMap S k SX hSX X IX c) z) =ᵐ[volume]
      fun z => psi z • originalOrbifoldTensorLift S.bundle (S.atlas.charts s)
        (CovariantSobolev.tensorRank 1 j)
        (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).val
        (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).property z := by
  classical
  let r := CovariantSobolev.tensorRank 1 j
  let T := actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c
  let theta := originalOrbifoldTensorLift S.bundle (S.atlas.charts s) r T.val T.property
  let Point := actualOriginalSourceCoefficientMap S k SX hSX X IX c
  let Tb (beta : Fin r → Fin 4) := ContinuousMultilinearMap.smulRightL ℝ
    (fun _ : Fin r => Model 4) ASDAdjoint.AdjointModel (fullCoverCoordinateMonomial r beta)
  let R (beta : Fin r → Fin 4) := (Tb beta).comp originalAdjointMatrixReturn
  let J (beta : Fin r → Fin 4) := actualOriginalSourceHigherCompactMatrixRead
    S k SX hSX hGeom hP j hj s L hL hLU X IX psi hpsi hpsiL beta
  have hvalue (beta : Fin r → Fin 4) :
      (fun z => J beta Point z) =ᵐ[volume] fun z => psi z •
        originalAdjointMatrixReadLinear
          (theta z (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))) :=
    (actual_original_source_higher_cutoff_weak_h1_read_coeff_values
      S k SX hSX hGeom hP j hj s L hL hLU X IX psi hpsi hpsiL beta c).1
  have hterm (beta : Fin r → Fin 4) :
      (fun z => (R beta).compLpL 2 (volume : Measure (Model 4)) (J beta Point) z) =ᵐ[volume]
        fun z => psi z • Tb beta (theta z (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))) := by
    apply ((R beta).coeFn_compLpL (J beta Point)).trans
    filter_upwards [hvalue beta] with z hz
    rw [hz,map_smul]
    congr 1
    change Tb beta (originalAdjointMatrixReturn (originalAdjointMatrixRead
      (theta z (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))))) = _
    rw [original_adjoint_matrix_return_read]
  have heq : actualOriginalSourceHigherCompactTensorRead
      S k SX hSX hGeom hP j hj s L hL hLU X IX psi hpsi hpsiL Point =
      ∑ beta : Fin r → Fin 4, (R beta).compLpL 2 (volume : Measure (Model 4)) (J beta Point) := by
    simp only [actualOriginalSourceHigherCompactTensorRead,actualOriginalLowerJetTensorReturn,
      ContinuousLinearMap.comp_apply,_root_.sum_apply,ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.pi_apply,actualOriginalSourceAllLowerJetCompactRead]
    rfl
  rw [heq]
  apply (Lp.coeFn_fun_finsetSum Finset.univ
    (fun beta : Fin r → Fin 4 => (R beta).compLpL 2 (volume : Measure (Model 4)) (J beta Point))).trans
  have hsum :
      (fun z => ∑ beta : Fin r → Fin 4,
        (R beta).compLpL 2 (volume : Measure (Model 4)) (J beta Point) z) =ᵐ[volume]
      fun z => ∑ beta : Fin r → Fin 4, psi z • Tb beta
        (theta z (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a))) := by
    filter_upwards [eventuallyEq_sum (s := Finset.univ) fun beta _ => hterm beta] with z hz
    simpa only [Finset.sum_apply] using hz
  apply hsum.trans
  apply Filter.Eventually.of_forall
  intro z
  change (∑ beta : Fin r → Fin 4, psi z • Tb beta
    (theta z (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (beta a)))) = psi z • theta z
  rw [←Finset.smul_sum]
  dsimp only [Tb]
  rw [←full_cover_tensor_reconstruct_coefficient_sum,full_cover_tensor_reconstruct_exact]


end ActualOriginalSourceCompactTensorReconstruction







section ActualOriginalSourceHigherCutoffJetDefect

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
variable (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
variable (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
  ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint k)
variable (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
variable (j : ℕ) (hj : j+1 ≤ k) (s : Completion.Surface d)
variable (L : Set (Model 4)) (hL : IsCompact L)
variable (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
variable (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX)
variable (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hpsiL : tsupport psi ⊆ L)
variable (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)

def actualOriginalSourceHigherCutoffJetDefect : X →L[ℝ] Lp
    (ContinuousMultilinearMap ℝ (fun _ : Fin (CovariantSobolev.tensorRank 1 j+1) => Model 4)
      ASDAdjoint.AdjointModel) 2 (volume : Measure (Model 4)) :=
  (actualOriginalCoverCutoffJetMultiplier (CovariantSobolev.tensorRank 1 j)
    (volume : Measure (Model 4)) chi hchi hc).comp
      (actualOriginalSourceHigherCompactTensorRead
        S k SX hSX hGeom hP j hj s L hL hLU X IX psi hpsi hpsiL)

theorem actual_original_source_higher_cutoff_jet_defect_isCompactOperator :
    IsCompactOperator (actualOriginalSourceHigherCutoffJetDefect
      S k SX hSX hGeom hP j hj s L hL hLU X IX psi hpsi hpsiL chi hchi hc : X → Lp
        (ContinuousMultilinearMap ℝ (fun _ : Fin (CovariantSobolev.tensorRank 1 j+1) => Model 4)
          ASDAdjoint.AdjointModel) 2 (volume : Measure (Model 4))) :=
  (actual_original_source_higher_compact_tensor_read_isCompactOperator
    S k SX hSX hGeom hP j hj s L hL hLU X IX psi hpsi hpsiL).clm_comp
      (actualOriginalCoverCutoffJetMultiplier (CovariantSobolev.tensorRank 1 j)
        (volume : Measure (Model 4)) chi hchi hc)

theorem actual_original_source_higher_cutoff_jet_defect_coeff_value
    (hplateau : ∀ z ∈ tsupport chi, psi z = 1)
    (c : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint k →₀ ℝ) :
    (fun z => actualOriginalSourceHigherCutoffJetDefect
      S k SX hSX hGeom hP j hj s L hL hLU X IX psi hpsi hpsiL chi hchi hc
      (actualOriginalSourceCoefficientMap S k SX hSX X IX c) z) =ᵐ[volume]
      fun z => actualOriginalCoverCutoffJetSymbol (CovariantSobolev.tensorRank 1 j)
        (fderiv ℝ chi z)
        (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 1 j)
          (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).val
          (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).property z) := by
  let r := CovariantSobolev.tensorRank 1 j
  let J := actualOriginalSourceHigherCompactTensorRead
    S k SX hSX hGeom hP j hj s L hL hLU X IX psi hpsi hpsiL
  let point := actualOriginalSourceCoefficientMap S k SX hSX X IX c
  have hzero (T : ContinuousMultilinearMap ℝ (fun _ : Fin r => Model 4) ASDAdjoint.AdjointModel) :
      actualOriginalCoverCutoffJetSymbol r 0 T = 0 := by
    apply ContinuousMultilinearMap.ext
    intro w
    change (0 : Model 4 →L[ℝ] ℝ) (w 0) • T (fun a => w a.succ) = 0
    simp only [ContinuousLinearMap.zero_apply,zero_smul]
  apply (actual_original_cover_cutoff_jet_multiplier_value r (volume : Measure (Model 4))
    chi hchi hc (J point)).trans
  filter_upwards [actual_original_source_higher_compact_tensor_read_coeff_value
    S k SX hSX hGeom hP j hj s L hL hLU X IX psi hpsi hpsiL c] with z hz
  change actualOriginalCoverCutoffJetSymbol r (fderiv ℝ chi z) (J point z) = _
  rw [hz]
  by_cases hzchi : z ∈ tsupport chi
  · rw [hplateau z hzchi]
    apply ContinuousMultilinearMap.ext
    intro w
    change fderiv ℝ chi z (w 0) • ((1 : ℝ) •
      originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 1 j)
        (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).val
        (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).property z
        (fun a => w a.succ)) = _
    rw [one_smul]
    rfl
  · rw [fderiv_of_notMem_tsupport ℝ hzchi,hzero,hzero]

theorem actual_original_source_higher_cutoff_jet_defect_coeff_leibniz
    (hplateau : ∀ z ∈ tsupport chi, psi z = 1)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (c : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint k →₀ ℝ) :
    let theta := originalOrbifoldTensorLift S.bundle (S.atlas.charts s)
      (CovariantSobolev.tensorRank 1 j)
      (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).val
      (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).property
    (fun z => actualOriginalSourceHigherCutoffJetDefect
      S k SX hSX hGeom hP j hj s L hL hLU X IX psi hpsi hpsiL chi hchi hc
      (actualOriginalSourceCoefficientMap S k SX hSX X IX c) z) =ᵐ[volume.restrict
        (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)]
      fun z => actualOriginalCoverFirstJetTensor S hGeom s (CovariantSobolev.tensorRank 1 j)
        B (fun w => chi w • theta w) z - chi z •
          actualOriginalCoverFirstJetTensor S hGeom s (CovariantSobolev.tensorRank 1 j) B theta z := by
  let T := actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c
  let theta := originalOrbifoldTensorLift S.bundle (S.atlas.charts s)
    (CovariantSobolev.tensorRank 1 j) T.val T.property
  have htheta : ContDiffOn ℝ ∞ theta
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
    original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s)
      (CovariantSobolev.tensorRank 1 j) T.val T.property
  have hv := ae_restrict_of_ae
    (s := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (actual_original_source_higher_cutoff_jet_defect_coeff_value
    S k SX hSX hGeom hP j hj s L hL hLU X IX psi hpsi hpsiL chi hchi hc hplateau c)
  filter_upwards [hv,ae_restrict_mem
    (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart).measurableSet]
    with z hz hzU
  rw [hz]
  have hd : DifferentiableAt ℝ theta z :=
    (htheta.contDiffAt
      ((ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart).mem_nhds
        hzU)).differentiableAt (by simp)
  rw [actual_original_cover_first_jet_cutoff_leibniz S hGeom s
    (CovariantSobolev.tensorRank 1 j) B chi theta z
    (hchi.differentiable (by simp)).differentiableAt hd]
  abel


end ActualOriginalSourceHigherCutoffJetDefect






section ActualOriginalSourceHigherCutoffJetDefectExistence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

theorem actual_original_cover_cutoff_compact_plateau
    (U : Set (Model 4)) (hU : IsOpen U) (chi : Model 4 → ℝ)
    (hc : HasCompactSupport chi) (hchiU : tsupport chi ⊆ U) :
    ∃ L : Set (Model 4), IsCompact L ∧ L ⊆ U ∧
      ∃ psi : Model 4 → ℝ, ContDiff ℝ ∞ psi ∧ tsupport psi ⊆ L ∧
        ∀ z ∈ tsupport chi, psi z = 1 := by
  obtain ⟨V,hV,hKV,hVU,hVc⟩ := exists_open_between_and_isCompact_closure hc.isCompact hU hchiU
  obtain ⟨psi,hpsi,_,hsupp,hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hV hc.isCompact.isClosed hKV
  refine ⟨closure V,hVc,hVU,psi,hpsi,?_,fun z hz => (hone z).mp hz⟩
  change closure (Function.support psi) ⊆ closure V
  exact closure_mono hsupp.subset

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

theorem actual_original_source_higher_cutoff_jet_compact_defect_exists
    (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ)
    (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
    (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint k)
    (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (j : ℕ) (hj : j+1 ≤ k) (s : Completion.Surface d)
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX)
    (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (hchiU : tsupport chi ⊆
      ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    ∃ D : X →L[ℝ] Lp
        (ContinuousMultilinearMap ℝ (fun _ : Fin (CovariantSobolev.tensorRank 1 j+1) => Model 4)
          ASDAdjoint.AdjointModel) 2 (volume : Measure (Model 4)),
      IsCompactOperator (D : X → Lp
        (ContinuousMultilinearMap ℝ (fun _ : Fin (CovariantSobolev.tensorRank 1 j+1) => Model 4)
          ASDAdjoint.AdjointModel) 2 (volume : Measure (Model 4))) ∧
      ∀ c : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k →₀ ℝ,
        (fun z => D (actualOriginalSourceCoefficientMap S k SX hSX X IX c) z) =ᵐ[volume]
          fun z => actualOriginalCoverCutoffJetSymbol (CovariantSobolev.tensorRank 1 j)
            (fderiv ℝ chi z)
            (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) (CovariantSobolev.tensorRank 1 j)
              (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).val
              (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP j s c).property z) := by
  obtain ⟨L,hL,hLU,psi,hpsi,hpsiL,hplateau⟩ := actual_original_cover_cutoff_compact_plateau
    (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart) chi hc hchiU
  refine ⟨actualOriginalSourceHigherCutoffJetDefect
    S k SX hSX hGeom hP j hj s L hL hLU X IX psi hpsi hpsiL chi hchi hc,?_,?_⟩
  · exact actual_original_source_higher_cutoff_jet_defect_isCompactOperator
      S k SX hSX hGeom hP j hj s L hL hLU X IX psi hpsi hpsiL chi hchi hc
  · exact actual_original_source_higher_cutoff_jet_defect_coeff_value
      S k SX hSX hGeom hP j hj s L hL hLU X IX psi hpsi hpsiL chi hchi hc hplateau


end ActualOriginalSourceHigherCutoffJetDefectExistence




end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
