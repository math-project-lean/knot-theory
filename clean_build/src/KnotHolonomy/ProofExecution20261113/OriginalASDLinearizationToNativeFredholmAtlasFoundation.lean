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



def recordBoundary (stage : String) : IO Unit := do

  IO.println ("AGY31_BOUNDARY " ++ stage)



run_cmd recordBoundary "ACTUAL_FINITE_JET_RESTRICTION_BEGIN"



/-- The literal initial finite jet coordinates, as a bounded map. -/

def restrictFiniteJets {M : Type u} [MeasurableSpace M] (μ : Measure M)

    (dimension degree low high : ℕ) (h : low ≤ high) :

    CovariantSobolev.JetL2 (n := 4) (r := dimension) μ degree high →L[ℝ]

      CovariantSobolev.JetL2 (n := 4) (r := dimension) μ degree low :=

  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp

    (ContinuousLinearMap.pi fun j : Fin (low + 1) =>

      PiLp.proj 2 _ (Fin.castLE (Nat.succ_le_succ h) j))



@[simp] theorem restrictFiniteJets_apply

    {M : Type u} [MeasurableSpace M] (μ : Measure M)

    (dimension degree low high : ℕ) (h : low ≤ high)

    (x : CovariantSobolev.JetL2 (n := 4) (r := dimension) μ degree high)

    (j : Fin (low + 1)) :

    restrictFiniteJets μ dimension degree low high h x j =

      x (Fin.castLE (Nat.succ_le_succ h) j) := rfl



run_cmd recordBoundary "ACTUAL_FINITE_JET_RESTRICTION_END"



/-- Restrict the scalar and two-form jet factors, preserving their original

`WithLp 2` product. No freely selected target readout is introduced. -/

def restrictTargetJets {M : Type u} [MeasurableSpace M] (μ : Measure M)

    (dimension low high : ℕ) (h : low ≤ high) :

    WithLp 2 (CovariantSobolev.JetL2 (n := 4) (r := dimension) μ 0 high ×

      CovariantSobolev.JetL2 (n := 4) (r := dimension) μ 2 high) →L[ℝ]

    WithLp 2 (CovariantSobolev.JetL2 (n := 4) (r := dimension) μ 0 low ×

      CovariantSobolev.JetL2 (n := 4) (r := dimension) μ 2 low) :=

  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp

    (((restrictFiniteJets μ dimension 0 low high h).prodMap

      (restrictFiniteJets μ dimension 2 low high h)).comp

      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap)



theorem restrictTargetJets_exact

    {M : Type u} [MeasurableSpace M] (μ : Measure M)

    (dimension low high : ℕ) (h : low ≤ high)

    (y : WithLp 2 (CovariantSobolev.JetL2 (n := 4) (r := dimension) μ 0 high ×

      CovariantSobolev.JetL2 (n := 4) (r := dimension) μ 2 high)) :

    restrictTargetJets μ dimension low high h y = WithLp.toLp 2

      (WithLp.toLp 2 (fun j : Fin (low + 1) =>

        (WithLp.ofLp y).1 (Fin.castLE (Nat.succ_le_succ h) j)),

       WithLp.toLp 2 (fun j : Fin (low + 1) =>

        (WithLp.ofLp y).2 (Fin.castLE (Nat.succ_le_succ h) j))) := rfl



run_cmd recordBoundary "ACTUAL_SCALAR_SD_JET_RESTRICTION_END"



section OrbifoldJetRestriction

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}

  (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)

  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)

  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)

  (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)



local instance : MeasurableSpace (ASDGeometry.Complement G) :=

  borel (ASDGeometry.Complement G)



/-- Drop only the higher integrability conditions of the very same smooth

orbifold tensor. The tensor, cover smoothness and lower jets are unchanged. -/

def restrictOrbifoldCore (degree low high : ℕ) (h : low ≤ high)

    (a : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree high) :

    ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree low := by

  letI := G.ambientCharts

  letI := G.ambientManifold

  letI := J.fiberBundle

  letI := J.vectorBundle

  letI := J.smoothBundle

  exact ⟨⟨a.val.val, a.val.property.1,

    fun j => a.val.property.2 (Fin.castLE (Nat.succ_le_succ h) j)⟩, a.property⟩



theorem jetMap_restrictOrbifoldCore (degree low high : ℕ) (h : low ≤ high)

    (a : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree high) :

    restrictFiniteJets μ ASDDomains.coefficientDimension degree low high h

      (ASDDomains.jetMap E J atlas g μ Aref Dref degree high a) =

    ASDDomains.jetMap E J atlas g μ Aref Dref degree low

      (restrictOrbifoldCore E J atlas g μ Aref Dref degree low high h a) := by

  rfl



/-- The literal bounded jet restriction sends the actual high-order core

closure into the actual low-order core closure. -/

theorem restrictFiniteJets_mem_original_sobolev

    (degree low high : ℕ) (h : low ≤ high)

    {x : ASDDomains.JetSpace μ degree high}

    (hx : x ∈ ASDDomains.SobolevJetSet E J atlas g μ Aref Dref degree high) :

    restrictFiniteJets μ ASDDomains.coefficientDimension degree low high h x ∈

      ASDDomains.SobolevJetSet E J atlas g μ Aref Dref degree low := by

  let f := restrictFiniteJets μ ASDDomains.coefficientDimension degree low high h

  have hcore : Set.MapsTo f

      (Set.range (ASDDomains.jetMap E J atlas g μ Aref Dref degree high))

      (Set.range (ASDDomains.jetMap E J atlas g μ Aref Dref degree low)) := by

    rintro y ⟨a, rfl⟩

    exact ⟨restrictOrbifoldCore E J atlas g μ Aref Dref degree low high h a,

      (jetMap_restrictOrbifoldCore E J atlas g μ Aref Dref degree low high h a).symm⟩

  exact hcore.closure_of_continuousOn f.continuous.continuousOn hx



/-- The actual high-order core closure is detected by its zeroth jet, so

restriction to any lower order is injective on that original domain. -/

theorem restrictFiniteJets_injective_original_sobolev

    (degree low high : ℕ) (h : low ≤ high)

    (hvol : ASDGeometry.MetricVolumeCondition G g μ) :

    Set.InjOn (restrictFiniteJets μ ASDDomains.coefficientDimension degree low high h)

      (ASDDomains.SobolevJetSet E J atlas g μ Aref Dref degree high) := by

  intro x hx y hy hxy

  have hzero :

      ASDDomains.zeroJet E J atlas g μ Aref Dref degree high ⟨x, hx⟩ =

      ASDDomains.zeroJet E J atlas g μ Aref Dref degree high ⟨y, hy⟩ := by

    exact congrArg (fun z : ASDDomains.JetSpace μ degree low => z 0) hxy

  have heq := AdjointZeroJetFaithfulness.zeroJet_injective E J atlas g μ Aref Dref

    degree high hvol hzero

  exact congrArg Subtype.val heq



/-- Transport the actual jet restriction between the prescribed carrier

equivalences. Membership is proved from the original two core closures. -/

def originalSourceInclusion

    {Xlow Xhigh : Type v}

    [NormedAddCommGroup Xlow] [NormedSpace ℝ Xlow]

    [NormedAddCommGroup Xhigh] [NormedSpace ℝ Xhigh]

    (degree low high : ℕ) (h : low ≤ high)

    (SL : Submodule ℝ (ASDDomains.JetSpace μ degree low))

    (SH : Submodule ℝ (ASDDomains.JetSpace μ degree high))

    (hSL : (SL : Set _) = ASDDomains.SobolevJetSet E J atlas g μ Aref Dref degree low)

    (hSH : (SH : Set _) = ASDDomains.SobolevJetSet E J atlas g μ Aref Dref degree high)

    (IL : Xlow ≃L[ℝ] SL) (IH : Xhigh ≃L[ℝ] SH) : Xhigh →L[ℝ] Xlow :=

  IL.symm.toContinuousLinearMap.comp

    (((restrictFiniteJets μ ASDDomains.coefficientDimension degree low high h).comp

      (SH.subtypeL.comp IH.toContinuousLinearMap)).codRestrict SL (by

        intro x

        change restrictFiniteJets μ ASDDomains.coefficientDimension degree low high h

          (IH x : ASDDomains.JetSpace μ degree high) ∈

            (SL : Set (ASDDomains.JetSpace μ degree low))

        rw [hSL]

        apply restrictFiniteJets_mem_original_sobolev E J atlas g μ Aref Dref degree low high h

        rw [← hSH]

        exact (IH x).property))



theorem originalSourceInclusion_exact

    {Xlow Xhigh : Type v}

    [NormedAddCommGroup Xlow] [NormedSpace ℝ Xlow]

    [NormedAddCommGroup Xhigh] [NormedSpace ℝ Xhigh]

    (degree low high : ℕ) (h : low ≤ high)

    (SL : Submodule ℝ (ASDDomains.JetSpace μ degree low))

    (SH : Submodule ℝ (ASDDomains.JetSpace μ degree high))

    (hSL : (SL : Set _) = ASDDomains.SobolevJetSet E J atlas g μ Aref Dref degree low)

    (hSH : (SH : Set _) = ASDDomains.SobolevJetSet E J atlas g μ Aref Dref degree high)

    (IL : Xlow ≃L[ℝ] SL) (IH : Xhigh ≃L[ℝ] SH) (x : Xhigh) :

    (IL (originalSourceInclusion E J atlas g μ Aref Dref degree low high h

      SL SH hSL hSH IL IH x) : ASDDomains.JetSpace μ degree low) =

    restrictFiniteJets μ ASDDomains.coefficientDimension degree low high h

      (IH x : ASDDomains.JetSpace μ degree high) := by

  simp [originalSourceInclusion]



theorem originalSourceInclusion_injective

    {Xlow Xhigh : Type v}

    [NormedAddCommGroup Xlow] [NormedSpace ℝ Xlow]

    [NormedAddCommGroup Xhigh] [NormedSpace ℝ Xhigh]

    (degree low high : ℕ) (h : low ≤ high)

    (SL : Submodule ℝ (ASDDomains.JetSpace μ degree low))

    (SH : Submodule ℝ (ASDDomains.JetSpace μ degree high))

    (hSL : (SL : Set _) = ASDDomains.SobolevJetSet E J atlas g μ Aref Dref degree low)

    (hSH : (SH : Set _) = ASDDomains.SobolevJetSet E J atlas g μ Aref Dref degree high)

    (IL : Xlow ≃L[ℝ] SL) (IH : Xhigh ≃L[ℝ] SH)

    (hvol : ASDGeometry.MetricVolumeCondition G g μ) :

    Function.Injective (originalSourceInclusion E J atlas g μ Aref Dref degree low high h

      SL SH hSL hSH IL IH) := by

  intro x y hxy

  apply IH.injective

  apply Subtype.ext

  have hlow := congrArg (fun z : Xlow => (IL z : ASDDomains.JetSpace μ degree low)) hxy

  rw [originalSourceInclusion_exact, originalSourceInclusion_exact] at hlow

  have hx : (IH x : ASDDomains.JetSpace μ degree high) ∈

      ASDDomains.SobolevJetSet E J atlas g μ Aref Dref degree high := by

    rw [← hSH]

    exact (IH x).property

  have hy : (IH y : ASDDomains.JetSpace μ degree high) ∈

      ASDDomains.SobolevJetSet E J atlas g μ Aref Dref degree high := by

    rw [← hSH]

    exact (IH y).property

  exact restrictFiniteJets_injective_original_sobolev E J atlas g μ Aref Dref

    degree low high h hvol hx hy hlow

end OrbifoldJetRestriction



run_cmd recordBoundary "ACTUAL_ORBIFOLD_CORE_CLOSURE_RESTRICTION_END"



section TargetJetRestriction

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}

  (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)

  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)

  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)

  (Aref : ASDConfiguration.SmoothSU2Connection E)

  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

local instance : MeasurableSpace (ASDGeometry.Complement G) :=

  borel (ASDGeometry.Complement G)



/-- The two actual target components lie in the corresponding original

Sobolev closures. This follows from the target core, including self-duality. -/

theorem originalTarget_components_mem_sobolev

    (order : ℕ) {y : ASDLinearization.TargetSpace μ order}

    (hy : y ∈ ASDLinearization.TargetSet E J atlas g μ Aref Dref order) :

    (WithLp.ofLp y).1 ∈ ASDDomains.SobolevJetSet E J atlas g μ Aref.val.val Dref 0 (order-1) ∧

    (WithLp.ofLp y).2 ∈ ASDDomains.SobolevJetSet E J atlas g μ Aref.val.val Dref 2 (order-1) := by

  have hclosed0 : IsClosed

      (ASDDomains.SobolevJetSet E J atlas g μ Aref.val.val Dref 0 (order-1)) :=

    isClosed_closure

  have hclosed2 : IsClosed

      (ASDDomains.SobolevJetSet E J atlas g μ Aref.val.val Dref 2 (order-1)) :=

    isClosed_closure

  have hc0 : Continuous (fun z : ASDLinearization.TargetSpace μ order => (WithLp.ofLp z).1) :=

    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)

  have hc2 : Continuous (fun z : ASDLinearization.TargetSpace μ order => (WithLp.ofLp z).2) :=

    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)

  have hcore0 : ASDLinearization.TargetCoreSet E J atlas g μ Aref Dref order ⊆

      {z | (WithLp.ofLp z).1 ∈

        ASDDomains.SobolevJetSet E J atlas g μ Aref.val.val Dref 0 (order-1)} := by

    rintro z ⟨b0, b2, F, rfl, hF⟩

    exact subset_closure ⟨b0, rfl⟩

  have hcore2 : ASDLinearization.TargetCoreSet E J atlas g μ Aref Dref order ⊆

      {z | (WithLp.ofLp z).2 ∈

        ASDDomains.SobolevJetSet E J atlas g μ Aref.val.val Dref 2 (order-1)} := by

    rintro z ⟨b0, b2, F, rfl, hF⟩

    exact subset_closure ⟨b2, rfl⟩

  exact ⟨(closure_minimal hcore0 (hclosed0.preimage hc0)) hy,

    (closure_minimal hcore2 (hclosed2.preimage hc2)) hy⟩



/-- Preserve the original scalar and self-dual target core while restricting

its actual jets. In particular the original two-form witness is unchanged. -/

theorem restrictTargetJets_mem_original_target_core

    (low high : ℕ) (h : low ≤ high)

    {y : ASDLinearization.TargetSpace μ high}

    (hy : y ∈ ASDLinearization.TargetCoreSet E J atlas g μ Aref Dref high) :

    restrictTargetJets μ ASDDomains.coefficientDimension (low-1) (high-1)

      (Nat.sub_le_sub_right h 1) y ∈

      ASDLinearization.TargetCoreSet E J atlas g μ Aref Dref low := by

  rcases hy with ⟨b0, b2, F, hy, hF⟩

  refine ⟨restrictOrbifoldCore E J atlas g μ Aref.val.val Dref 0 (low-1) (high-1)

      (Nat.sub_le_sub_right h 1) b0,

    restrictOrbifoldCore E J atlas g μ Aref.val.val Dref 2 (low-1) (high-1)

      (Nat.sub_le_sub_right h 1) b2, F, ?_, hF⟩

  rw [hy]

  rfl



/-- The target core closure uses the same scalar/self-dual condition and is

sent into the original lower-order target, not an enlarged two-form space. -/

theorem restrictTargetJets_mem_original_target

    (low high : ℕ) (h : low ≤ high)

    {y : ASDLinearization.TargetSpace μ high}

    (hy : y ∈ ASDLinearization.TargetSet E J atlas g μ Aref Dref high) :

    restrictTargetJets μ ASDDomains.coefficientDimension (low-1) (high-1)

      (Nat.sub_le_sub_right h 1) y ∈

      ASDLinearization.TargetSet E J atlas g μ Aref Dref low := by

  let f := restrictTargetJets μ ASDDomains.coefficientDimension (low-1) (high-1)

    (Nat.sub_le_sub_right h 1)

  have hcore : Set.MapsTo f

      (ASDLinearization.TargetCoreSet E J atlas g μ Aref Dref high)

      (ASDLinearization.TargetCoreSet E J atlas g μ Aref Dref low) := by

    intro x hx

    exact restrictTargetJets_mem_original_target_core E J atlas g μ Aref Dref low high h hx

  exact hcore.closure_of_continuousOn f.continuous.continuousOn hy



theorem restrictTargetJets_injective_original_target

    (low high : ℕ) (h : low ≤ high)

    (hvol : ASDGeometry.MetricVolumeCondition G g μ) :

    Set.InjOn (restrictTargetJets μ ASDDomains.coefficientDimension (low-1) (high-1)

      (Nat.sub_le_sub_right h 1))

      (ASDLinearization.TargetSet E J atlas g μ Aref Dref high) := by

  intro x hx y hy hxy

  obtain ⟨hx0, hx2⟩ := originalTarget_components_mem_sobolev E J atlas g μ Aref Dref high hx

  obtain ⟨hy0, hy2⟩ := originalTarget_components_mem_sobolev E J atlas g μ Aref Dref high hy

  have hz0 : (WithLp.ofLp x).1 0 = (WithLp.ofLp y).1 0 := by

    exact congrArg (fun z : ASDLinearization.TargetSpace μ low => (WithLp.ofLp z).1 0) hxy

  have hz2 : (WithLp.ofLp x).2 0 = (WithLp.ofLp y).2 0 := by

    exact congrArg (fun z : ASDLinearization.TargetSpace μ low => (WithLp.ofLp z).2 0) hxy

  have heq0 : (⟨(WithLp.ofLp x).1, hx0⟩ :

      ASDDomains.Sobolev E J atlas g μ Aref.val.val Dref 0 (high-1)) =

      ⟨(WithLp.ofLp y).1, hy0⟩ := by

    apply AdjointZeroJetFaithfulness.zeroJet_injective E J atlas g μ Aref.val.val Dref

      0 (high-1) hvol

    exact hz0

  have heq2 : (⟨(WithLp.ofLp x).2, hx2⟩ :

      ASDDomains.Sobolev E J atlas g μ Aref.val.val Dref 2 (high-1)) =

      ⟨(WithLp.ofLp y).2, hy2⟩ := by

    apply AdjointZeroJetFaithfulness.zeroJet_injective E J atlas g μ Aref.val.val Dref

      2 (high-1) hvol

    exact hz2

  exact congrArg (WithLp.toLp 2)

    (Prod.ext (congrArg Subtype.val heq0) (congrArg Subtype.val heq2))



/-- The prescribed low/high target equivalences transport exactly the

original scalar/self-dual jet restriction. -/

def originalTargetInclusion

    {Ylow : Type} {Yhigh : Type v}

    [NormedAddCommGroup Ylow] [NormedSpace ℝ Ylow]

    [NormedAddCommGroup Yhigh] [NormedSpace ℝ Yhigh]

    (low high : ℕ) (h : low ≤ high)

    (SL : Submodule ℝ (ASDLinearization.TargetSpace μ low))

    (SH : Submodule ℝ (ASDLinearization.TargetSpace μ high))

    (hSL : (SL : Set _) = ASDLinearization.TargetSet E J atlas g μ Aref Dref low)

    (hSH : (SH : Set _) = ASDLinearization.TargetSet E J atlas g μ Aref Dref high)

    (IL : Ylow ≃L[ℝ] SL) (IH : Yhigh ≃L[ℝ] SH) : Yhigh →L[ℝ] Ylow :=

  IL.symm.toContinuousLinearMap.comp

    (((restrictTargetJets μ ASDDomains.coefficientDimension (low-1) (high-1)

      (Nat.sub_le_sub_right h 1)).comp

      (SH.subtypeL.comp IH.toContinuousLinearMap)).codRestrict SL (by

        intro x

        change restrictTargetJets μ ASDDomains.coefficientDimension (low-1) (high-1)

          (Nat.sub_le_sub_right h 1) (IH x : ASDLinearization.TargetSpace μ high) ∈

            (SL : Set (ASDLinearization.TargetSpace μ low))

        rw [hSL]

        apply restrictTargetJets_mem_original_target E J atlas g μ Aref Dref low high h

        rw [← hSH]

        exact (IH x).property))



theorem originalTargetInclusion_exact

    {Ylow : Type} {Yhigh : Type v}

    [NormedAddCommGroup Ylow] [NormedSpace ℝ Ylow]

    [NormedAddCommGroup Yhigh] [NormedSpace ℝ Yhigh]

    (low high : ℕ) (h : low ≤ high)

    (SL : Submodule ℝ (ASDLinearization.TargetSpace μ low))

    (SH : Submodule ℝ (ASDLinearization.TargetSpace μ high))

    (hSL : (SL : Set _) = ASDLinearization.TargetSet E J atlas g μ Aref Dref low)

    (hSH : (SH : Set _) = ASDLinearization.TargetSet E J atlas g μ Aref Dref high)

    (IL : Ylow ≃L[ℝ] SL) (IH : Yhigh ≃L[ℝ] SH) (x : Yhigh) :

    (IL (originalTargetInclusion E J atlas g μ Aref Dref low high h

      SL SH hSL hSH IL IH x) : ASDLinearization.TargetSpace μ low) =

    restrictTargetJets μ ASDDomains.coefficientDimension (low-1) (high-1)

      (Nat.sub_le_sub_right h 1) (IH x : ASDLinearization.TargetSpace μ high) := by

  simp [originalTargetInclusion]



theorem originalTargetInclusion_injective

    {Ylow : Type} {Yhigh : Type v}

    [NormedAddCommGroup Ylow] [NormedSpace ℝ Ylow]

    [NormedAddCommGroup Yhigh] [NormedSpace ℝ Yhigh]

    (low high : ℕ) (h : low ≤ high)

    (SL : Submodule ℝ (ASDLinearization.TargetSpace μ low))

    (SH : Submodule ℝ (ASDLinearization.TargetSpace μ high))

    (hSL : (SL : Set _) = ASDLinearization.TargetSet E J atlas g μ Aref Dref low)

    (hSH : (SH : Set _) = ASDLinearization.TargetSet E J atlas g μ Aref Dref high)

    (IL : Ylow ≃L[ℝ] SL) (IH : Yhigh ≃L[ℝ] SH)

    (hvol : ASDGeometry.MetricVolumeCondition G g μ) :

    Function.Injective (originalTargetInclusion E J atlas g μ Aref Dref low high h

      SL SH hSL hSH IL IH) := by

  intro x y hxy

  apply IH.injective

  apply Subtype.ext

  have hlow := congrArg

    (fun z : Ylow => (IL z : ASDLinearization.TargetSpace μ low)) hxy

  rw [originalTargetInclusion_exact, originalTargetInclusion_exact] at hlow

  have hx : (IH x : ASDLinearization.TargetSpace μ high) ∈

      ASDLinearization.TargetSet E J atlas g μ Aref Dref high := by

    rw [← hSH]

    exact (IH x).property

  have hy : (IH y : ASDLinearization.TargetSpace μ high) ∈

      ASDLinearization.TargetSet E J atlas g μ Aref Dref high := by

    rw [← hSH]

    exact (IH y).property

  exact restrictTargetJets_injective_original_target E J atlas g μ Aref Dref

    low high h hvol hx hy hlow



/-- Supply both original inclusion maps from precisely the prescribed

`ASDLinearization.SourceSet/TargetSet` carriers. Their jet formulas and

injectivity are conclusions, not additional caller assumptions. -/

theorem original_asd_source_and_target_inclusions

    {Xlow Xhigh Yhigh : Type v} {Ylow : Type}

    [NormedAddCommGroup Xlow] [NormedSpace ℝ Xlow]

    [NormedAddCommGroup Xhigh] [NormedSpace ℝ Xhigh]

    [NormedAddCommGroup Ylow] [NormedSpace ℝ Ylow]

    [NormedAddCommGroup Yhigh] [NormedSpace ℝ Yhigh]

    (low high : ℕ) (h : low ≤ high)

    (SLX : Submodule ℝ (ASDLinearization.SourceSpace μ low))

    (SHX : Submodule ℝ (ASDLinearization.SourceSpace μ high))

    (SLY : Submodule ℝ (ASDLinearization.TargetSpace μ low))

    (SHY : Submodule ℝ (ASDLinearization.TargetSpace μ high))

    (IXl : Xlow ≃L[ℝ] SLX) (IXh : Xhigh ≃L[ℝ] SHX)

    (IYl : Ylow ≃L[ℝ] SLY) (IYh : Yhigh ≃L[ℝ] SHY)

    (hSLX : (SLX : Set _) = ASDLinearization.SourceSet E J atlas g μ Aref Dref low)

    (hSHX : (SHX : Set _) = ASDLinearization.SourceSet E J atlas g μ Aref Dref high)

    (hSLY : (SLY : Set _) = ASDLinearization.TargetSet E J atlas g μ Aref Dref low)

    (hSHY : (SHY : Set _) = ASDLinearization.TargetSet E J atlas g μ Aref Dref high)

    (hvol : ASDGeometry.MetricVolumeCondition G g μ) :

    ∃ (iX : Xhigh →L[ℝ] Xlow) (iY : Yhigh →L[ℝ] Ylow),

      (∀ x : Xhigh, (IXl (iX x) : ASDLinearization.SourceSpace μ low) =

        restrictFiniteJets μ ASDDomains.coefficientDimension 1 low high h

          (IXh x : ASDLinearization.SourceSpace μ high)) ∧

      (∀ y : Yhigh, (IYl (iY y) : ASDLinearization.TargetSpace μ low) =

        restrictTargetJets μ ASDDomains.coefficientDimension (low-1) (high-1)

          (Nat.sub_le_sub_right h 1) (IYh y : ASDLinearization.TargetSpace μ high)) ∧

      Function.Injective iX ∧ Function.Injective iY := by

  let iX := originalSourceInclusion E J atlas g μ Aref.val.val Dref

    1 low high h SLX SHX hSLX hSHX IXl IXh

  let iY := originalTargetInclusion E J atlas g μ Aref Dref

    low high h SLY SHY hSLY hSHY IYl IYh

  refine ⟨iX, iY, ?_, ?_, ?_, ?_⟩

  · exact originalSourceInclusion_exact E J atlas g μ Aref.val.val Dref

      1 low high h SLX SHX hSLX hSHX IXl IXh

  · exact originalTargetInclusion_exact E J atlas g μ Aref Dref

      low high h SLY SHY hSLY hSHY IYl IYh

  · exact originalSourceInclusion_injective E J atlas g μ Aref.val.val Dref

      1 low high h SLX SHX hSLX hSHX IXl IXh hvol

  · exact originalTargetInclusion_injective E J atlas g μ Aref Dref

      low high h SLY SHY hSLY hSHY IYl IYh hvol

end TargetJetRestriction



run_cmd recordBoundary "ACTUAL_SCALAR_SELFDUAL_TARGET_CLOSURE_RESTRICTION_END"



section HigherPerturbation

variable {XT YT Xm Ym : Type v}

  [NormedAddCommGroup XT] [NormedSpace ℝ XT]

  [NormedAddCommGroup YT] [NormedSpace ℝ YT]

  [NormedAddCommGroup Xm] [NormedSpace ℝ Xm]

  [NormedAddCommGroup Ym] [NormedSpace ℝ Ym]

  (SXm : Submodule ℝ XT) (TYm : Submodule ℝ YT)

  (IXm : Xm ≃L[ℝ] SXm) (IYm : Ym ≃L[ℝ] TYm)

  (Hzm HΩm : XT →L[ℝ] YT)

  (hmem : ∀ x : Xm, (Hzm + HΩm) (IXm x : XT) ∈ TYm)



/-- The actual perturbation sum is restricted to its proved target, then

transported by the prescribed high-order target equivalence. -/

def higherPerturbationMap : Xm →L[ℝ] Ym :=

  IYm.symm.toContinuousLinearMap.comp

    (((Hzm + HΩm).comp

      (SXm.subtypeL.comp IXm.toContinuousLinearMap)).codRestrict TYm hmem)



@[simp] theorem higherPerturbationMap_exact (x : Xm) :

    (IYm (higherPerturbationMap SXm TYm IXm IYm Hzm HΩm hmem x) : YT) =

      (Hzm + HΩm) (IXm x : XT) := by

  simp [higherPerturbationMap]



include hmem in

/-- This discharges the `Tmh` existential of the corrected contract, with

exactly the supplied `IXm/IYm/Hzm/HΩm` values. -/

theorem exists_actual_higher_perturbation_map :

    ∃ Tmh : Xm →L[ℝ] Ym, ∀ x : Xm,

      (IYm (Tmh x) : YT) = (Hzm + HΩm) (IXm x : XT) :=

  ⟨higherPerturbationMap SXm TYm IXm IYm Hzm HΩm hmem,

    higherPerturbationMap_exact SXm TYm IXm IYm Hzm HΩm hmem⟩

end HigherPerturbation



run_cmd recordBoundary "ACTUAL_HIGHER_PERTURBATION_END"



section PhysicalWeightReading



/-- The prescribed physical weight is a bounded L2 reading map. Apply the

actual coordinate-cutoff theorem with the identity coordinate and frame. -/

theorem actual_weight_reading_is_bounded

    (P : Type u) [MeasurableSpace P] (μ : Measure P)

    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

    (phi : P → ℝ) (hphi : Measurable phi) (hbound : ∀ p, |phi p| ≤ 1) :

    ∃ W : Lp F 2 μ →L[ℝ] Lp F 2 μ, ‖W‖ ≤ 1 ∧

      ∀ u : Lp F 2 μ, (fun p => W u p) =ᵐ[μ] fun p => phi p • u p := by

  have hpres : MeasurePreserving (id : P → P) μ (μ.restrict (Set.range id)) := by

    simpa only [Set.range_id, Measure.restrict_univ] using MeasurePreserving.id μ

  have hsupport : ∀ p : P, p ∉ Set.range (id : P → P) → phi p = 0 := by

    intro p hp

    exact False.elim (hp ⟨p, rfl⟩)

  have hframes : ∀ᵐ p : P ∂μ,

      ‖ContinuousLinearMap.id ℝ F‖ ≤ (1 : ℝ) ∧

      ‖ContinuousLinearMap.id ℝ F‖ ≤ (1 : ℝ) ∧

      (ContinuousLinearMap.id ℝ F).comp (ContinuousLinearMap.id ℝ F) =

        ContinuousLinearMap.id ℝ F ∧

      (ContinuousLinearMap.id ℝ F).comp (ContinuousLinearMap.id ℝ F) =

        ContinuousLinearMap.id ℝ F := by

    filter_upwards [] with p

    exact ⟨ContinuousLinearMap.norm_id_le, ContinuousLinearMap.norm_id_le, by simp, by simp⟩

  obtain ⟨W, ret, sqX, sqY, hW, hret, hsqX, hsqY, hval, hrest⟩ :=

    OriginalASDPhysicalAtlasFredholmAssembly.actual_body_or_end_coordinate_cutoffs_are_bounded_and_compose_to_their_square

      P P μ μ F F id MeasurableEmbedding.id hpres phi hphi hbound hsupport

      (fun _ => ContinuousLinearMap.id ℝ F) (fun _ => ContinuousLinearMap.id ℝ F)

      1 1 zero_le_one zero_le_one aestronglyMeasurable_const aestronglyMeasurable_const hframes

  refine ⟨W, hW, ?_⟩

  intro u

  simpa only [id_eq, ContinuousLinearMap.id_apply] using hval u

end PhysicalWeightReading



run_cmd recordBoundary "ACTUAL_PHYSICAL_WEIGHT_READING_END"



section ActualEndInverse

open KnotHolonomy.ProofExecution20261021

open SourceGenericEndpointShiftCoercivity SourceGenericRealTimeInverse

open Task0606TimeConvolution



/-- Use the actual kernel predicate and actual small weight. Both signs of

the original time coordinate are retained in the spatial shift. -/

theorem actual_end_shifted_bound

    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

    (T : E →ₗ.[ℝ] E) (hAdj : T.adjoint = T)

    (eta : ℝ) (heta : 0 < eta)

    (hgap : ∀ u : T.domain,

      (∀ z : T.domain, T z = 0 → inner ℝ (u : E) (z : E) = 0) →

        eta * ‖(u : E)‖ ≤ ‖T u‖)

    (isR : Prop) [Decidable isR]

    (hkernel : isR ↔ ∃ z : T.domain, T z = 0 ∧ (z : E) ≠ 0)

    (delta sig : ℝ) (hsig : sig = 1 ∨ sig = -1)

    (hdelta : isR → 0 < delta) (hsmall : isR → delta < eta / 2) :

    let shift := if isR then -sig * delta else 0

    let kap := if isR then delta else eta

    0 < kap ∧ ∀ u : T.domain,

      kap * ‖(u : E)‖ ≤ ‖T u + shift • (u : E)‖ := by

  dsimp only

  by_cases hr : isR

  · simp only [ite_eq_left hr]

    refine ⟨hdelta hr, ?_⟩

    apply endpoint_shift_coercivity E T (LinearPMap.isSelfAdjoint_def.mpr hAdj)

      eta heta hgap delta (hdelta hr) (hsmall hr) (-sig * delta)

    rcases hsig with hs | hs

    · right

      rw [hs]

      ring

    · left

      rw [hs]

      ring

  · simp only [ite_eq_right hr]

    refine ⟨heta, ?_⟩

    intro u

    have horth : ∀ z : T.domain, T z = 0 → inner ℝ (u : E) (z : E) = 0 := by

      intro z hz

      have hzero : (z : E) = 0 := by

        by_contra hne

        exact hr (hkernel.mpr ⟨z, hz, hne⟩)

      rw [hzero, inner_zero_right]

    simpa only [zero_smul, add_zero] using hgap u horth



/-- The general verified constant-cylinder inverse is applied to this same

partial Hessian, without replacing an incoming unknot by a SOURCE R_B end. -/

theorem actual_end_constant_inverse

    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

    (T : E →ₗ.[ℝ] E) (hAdj : T.adjoint = T)

    (eta : ℝ) (heta : 0 < eta)

    (hgap : ∀ u : T.domain,

      (∀ z : T.domain, T z = 0 → inner ℝ (u : E) (z : E) = 0) →

        eta * ‖(u : E)‖ ≤ ‖T u‖)

    (isR : Prop) [Decidable isR]

    (hkernel : isR ↔ ∃ z : T.domain, T z = 0 ∧ (z : E) ≠ 0)

    (delta sig : ℝ) (hsig : sig = 1 ∨ sig = -1)

    (hdelta : isR → 0 < delta) (hsmall : isR → delta < eta / 2) :

    ConstantEndInverse E T sig (if isR then -sig * delta else 0)

      (if isR then delta else eta) := by

  obtain ⟨hkap, hbound⟩ := actual_end_shifted_bound E T hAdj eta heta hgap

    isR hkernel delta sig hsig hdelta hsmall

  exact source_constant_end_inverse E T hAdj sig _ _ hsig hkap hbound



run_cmd recordBoundary "ACTUAL_SAME_HESSIAN_END_INVERSE_END"



/-- Instantiate the general inverse with the literal boundary Hessian of

each end of this Raw setup. The original weight supplies delta positivity. -/

theorem actual_raw_end_constant_inverses

    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

    (S : ASDSetup.Raw.{u} disk nu omega)

    (isR : Bool → Prop) [∀ e : Bool, Decidable (isR e)]

    (hweight : S.EndWeightConditions isR)

    (hnu : 0 < (nu : ℝ)) (zEnd : Bool → Circle) (eta : Bool → ℝ) :

    let EndK := fun e : Bool => ASDGeometry.endKnot (K := K) e

    let EndH := fun e : Bool =>

      KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H (EndK e) (nu : ℝ)

    let EndT := fun e : Bool =>

      KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian

        (EndK e) hnu (zEnd e) (S.boundary e).val

          (S.boundary e).property.1 (S.boundary e).property.2

    (∀ e : Bool,

      (EndT e).adjoint = EndT e ∧ 0 < eta e ∧

      (∀ x : (EndT e).domain,

        (∀ z : (EndT e).domain, EndT e z = 0 →

          inner ℝ (x : EndH e) (z : EndH e) = 0) →

        eta e * ‖(x : EndH e)‖ ≤ ‖EndT e x‖) ∧

      (isR e ↔ ∃ z : (EndT e).domain, EndT e z = 0 ∧ (z : EndH e) ≠ 0) ∧

      (isR e → S.delta e < eta e / 2)) →

    ∀ e : Bool,

      ConstantEndInverse (EndH e) (EndT e) (ASDGeometry.endTimeSign e)

        (if isR e then -(ASDGeometry.endTimeSign e) * S.delta e else 0)

        (if isR e then S.delta e else eta e) := by

  intro EndK EndH EndT hspec e

  rcases hspec e with ⟨hAdj, heta, hgap, hkernel, hsmall⟩

  have hsig : ASDGeometry.endTimeSign e = 1 ∨ ASDGeometry.endTimeSign e = -1 := by

    cases e <;> simp [ASDGeometry.endTimeSign]

  have hdelta : isR e → 0 < S.delta e := by

    intro hr

    exact hweight.1.2.2.1 e hr

  exact actual_end_constant_inverse (EndH e) (EndT e) hAdj (eta e) heta hgap

    (isR e) hkernel (S.delta e) (ASDGeometry.endTimeSign e) hsig hdelta hsmall



run_cmd recordBoundary "ACTUAL_RAW_BOUNDARY_END_INVERSES_END"



/-- The original two boundary Hessians now supply their complete closed weak

cylinder graphs, literal differential formulas, and two-sided inverse maps. -/

theorem actual_raw_end_closed_graphs_and_two_sided_inverses

    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

    (S : ASDSetup.Raw.{u} disk nu omega)

    (isR : Bool → Prop) [∀ e : Bool, Decidable (isR e)]

    (hweight : S.EndWeightConditions isR)

    (hnu : 0 < (nu : ℝ)) (zEnd : Bool → Circle) (eta : Bool → ℝ) :

    let EndK := fun e : Bool => ASDGeometry.endKnot (K := K) e

    let EndH := fun e : Bool =>

      KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H (EndK e) (nu : ℝ)

    let EndT := fun e : Bool =>

      KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian

        (EndK e) hnu (zEnd e) (S.boundary e).val

          (S.boundary e).property.1 (S.boundary e).property.2

    (∀ e : Bool,

      (EndT e).adjoint = EndT e ∧ 0 < eta e ∧

      (∀ x : (EndT e).domain,

        (∀ z : (EndT e).domain, EndT e z = 0 →

          inner ℝ (x : EndH e) (z : EndH e) = 0) →

        eta e * ‖(x : EndH e)‖ ≤ ‖EndT e x‖) ∧

      (isR e ↔ ∃ z : (EndT e).domain, EndT e z = 0 ∧ (z : EndH e) ≠ 0) ∧

      (isR e → S.delta e < eta e / 2)) →

    ∀ e : Bool,

      let LE := TimeL2 (EndH e)

      let sig := ASDGeometry.endTimeSign e

      let shift := if isR e then -sig * S.delta e else 0

      let kap := if isR e then S.delta e else eta e

      ∃ XE : ClosedSubmodule ℝ (LE × LE × LE),

        (∀ j : LE × LE × LE, j ∈ XE.toSubmodule ↔

          Task0606GenericRegularity.WeakTimeDerivative (EndH e) j.1 j.2.1 ∧

          (∀ᵐ t : ℝ ∂(volume : Measure ℝ), (j.1 t, j.2.2 t) ∈ (EndT e).graph)) ∧

        ∃ (PE : XE →L[ℝ] LE) (RE : LE →L[ℝ] XE),

          (∀ x : XE, let j := (x : LE × LE × LE)

            PE x = sig • j.2.1 + j.2.2 + shift • j.1) ∧

          RE.comp PE = ContinuousLinearMap.id ℝ XE ∧

          PE.comp RE = ContinuousLinearMap.id ℝ LE ∧

          (∀ f : LE, let j := (RE f : LE × LE × LE)

            ‖j.1‖ ≤ kap⁻¹ * ‖f‖ ∧ ‖j.2.1‖ ≤ ‖f‖ ∧ ‖j.2.2 + shift • j.1‖ ≤ ‖f‖) ∧

          IsCompactOperator ((ContinuousLinearMap.id ℝ XE - RE.comp PE) : XE →L[ℝ] XE) ∧

          IsCompactOperator ((ContinuousLinearMap.id ℝ LE - PE.comp RE) : LE →L[ℝ] LE) := by

  intro EndK EndH EndT hspec e

  exact OriginalASDEndHessianCylinderParametrix.closed_cylinder_jet_from_inverse

    (EndH e) (EndT e) (ASDGeometry.endTimeSign e)

    (if isR e then -(ASDGeometry.endTimeSign e) * S.delta e else 0)

    (if isR e then S.delta e else eta e)

    (actual_raw_end_constant_inverses S isR hweight hnu zEnd eta hspec e)



run_cmd recordBoundary "ACTUAL_RAW_END_CLOSED_GRAPHS_AND_TWO_SIDED_INVERSES_END"

end ActualEndInverse



section ActualCompletedBody



variable {M : Type u} (A : Set M)



/-- The literal nonnegative time on the attached half cylinders, zero on the

original compact piece. It is defined on the actual adjunction quotient. -/

def attachmentHeightPiece : Completion.Pieces M A → ℝ :=

  Sum.elim (fun _ => 0) (fun p => p.2.val)



theorem attachmentHeightPiece_respects {x y : Completion.Pieces M A}

    (h : Relation.EqvGen (Completion.seam A) x y) :

    attachmentHeightPiece A x = attachmentHeightPiece A y := by

  induction h with

  | rel x y h =>

    obtain ⟨a, rfl, rfl⟩ := h

    rfl

  | refl x => rfl

  | symm x y _ ih => exact ih.symm

  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂



def attachmentHeight : Completion.Attach M A → ℝ :=

  Quotient.lift (attachmentHeightPiece A)

    (fun _ _ h => attachmentHeightPiece_respects A h)



@[simp] theorem attachmentHeight_core (x : M) :

    attachmentHeight A (Completion.core A x) = 0 := rfl



@[simp] theorem attachmentHeight_end (p : A × Completion.EndTime) :

    attachmentHeight A (Completion.endMap A p) = p.2.val := rfl



theorem attachmentHeight_nonneg (x : Completion.Attach M A) :

    0 ≤ attachmentHeight A x := by

  induction x using Quotient.inductionOn with

  | h x =>

    cases x with

    | inl x => exact le_rfl

    | inr p => exact p.2.property



variable [TopologicalSpace M]



theorem continuous_attachmentHeight : Continuous (attachmentHeight A) := by

  exact (continuous_const.sumElim

    (continuous_subtype_val.comp continuous_snd)).quotient_lift _



/-- A sublevel of the actual quotient is the continuous image of the original

compact piece together with its compact boundary times a bounded time interval.

No compactness of the punctured complement is asserted. -/

theorem isCompact_attachmentHeight_sublevel [CompactSpace M] (hA : IsClosed A)

    (R : ℝ) (hR : 0 ≤ R) :

    IsCompact {x : Completion.Attach M A | attachmentHeight A x ≤ R} := by

  have : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact

  let boundedEnd : A × Icc (0 : ℝ) R → Completion.Attach M A :=

    fun p => Completion.endMap A (p.1, ⟨p.2.val, p.2.property.1⟩)

  have hboundedEnd : Continuous boundedEnd :=

    (Completion.endMap_continuous A).comp

      (continuous_fst.prodMk

        ((continuous_subtype_val.comp continuous_snd).subtype_mk _))

  have hcore := isCompact_range (Completion.core_continuous A)

  have hend := isCompact_range hboundedEnd

  have heq : {x : Completion.Attach M A | attachmentHeight A x ≤ R} =

      range (Completion.core A) ∪ range boundedEnd := by

    ext x

    constructor

    · intro hx

      induction x using Quotient.inductionOn with

      | h x =>

        cases x with

        | inl x => exact Or.inl ⟨x, rfl⟩

        | inr p =>

          exact Or.inr ⟨(p.1, ⟨p.2.val, p.2.property, hx⟩), rfl⟩

    · rintro (⟨x, rfl⟩ | ⟨p, rfl⟩)

      · exact hR

      · exact p.2.property.2

  rw [heq]

  exact hcore.union hend



end ActualCompletedBody



run_cmd recordBoundary "ACTUAL_COMPLETED_BODY_COMPACT_SUBLEVELS_END"



section PositiveAttachedEndTopology

variable {M : Type u} (A : Set M)



/-- The only seam has time zero, so a positive-time representative cannot be

identified with any distinct representative. -/

theorem positive_attachment_representative_is_unique {x y : Completion.Pieces M A}

    (h : Relation.EqvGen (Completion.seam A) x y) :

    0 < attachmentHeightPiece A x → x = y := by

  induction h with

  | rel x y h =>

    obtain ⟨a, rfl, rfl⟩ := h

    intro hx

    exact (lt_irrefl (0 : ℝ) hx).elim

  | refl x => exact fun _ => rfl

  | symm x y h ih =>

    intro hy

    have hx : 0 < attachmentHeightPiece A x := by

      rw [attachmentHeightPiece_respects A h]

      exact hy

    exact (ih hx).symm

  | trans x y z _ _ ih₁ ih₂ =>

    intro hx

    have heq := ih₁ hx

    exact heq.trans (ih₂ (heq ▸ hx))



variable [TopologicalSpace M]



theorem isClosed_positive_attached_end_image

    (s : Set (A × Completion.EndTime)) (hs : IsClosed s)

    (hpositive : ∀ p ∈ s, 0 < p.2.val) :

    IsClosed (Completion.endMap A '' s) := by

  have hpre : (Quotient.mk (Completion.seamSetoid A)) ⁻¹' (Completion.endMap A '' s) =

      Sum.inr '' s := by

    ext x

    constructor

    · rintro ⟨p, hp, hpx⟩

      have heq : Sum.inr p = x :=

        positive_attachment_representative_is_unique A (Quotient.exact hpx) (hpositive p hp)

      exact ⟨p, hp, heq⟩

    · rintro ⟨p, hp, rfl⟩

      exact ⟨p, hp, rfl⟩

  apply isQuotientMap_quotient_mk'.isClosed_preimage.mp

  change IsClosed ((Quotient.mk (Completion.seamSetoid A)) ⁻¹' (Completion.endMap A '' s))

  rw [hpre]

  exact isClosedMap_inr s hs



end PositiveAttachedEndTopology



section ActualOriginalCompletedBody

variable {K : Representative} (disk : ImmersedDisk K)



/-- The time function on the original completed blow-up, including the axis. -/

def actualCompletedHeight : Completion.Ambient disk → ℝ :=

  attachmentHeight (Completion.AmbientBoundary disk)



theorem actualCompletedHeight_continuous : Continuous (actualCompletedHeight disk) :=

  continuous_attachmentHeight _



@[simp] theorem actualCompletedHeight_core (x : GlobalBlowup disk) :

    actualCompletedHeight disk (Completion.ambientCore disk x) = 0 := rfl



@[simp] theorem actualCompletedHeight_openEnd (e : Bool)

    (p : UnitS3 × Completion.PositiveTime) :

    actualCompletedHeight disk (ASDGeometry.openEndMap (d := disk) e p) = p.2.val := by

  cases e <;> rfl



theorem actualCompletedHeight_sublevel_isCompact (R : ℝ) (hR : 0 ≤ R) :

    IsCompact {x : Completion.Ambient disk | actualCompletedHeight disk x ≤ R} := by

  apply isCompact_attachmentHeight_sublevel _ _ R hR

  exact (𝓡∂ 4).isClosed_boundary (n := ∞) (by simp)



theorem actual_completion_is_sigmaCompact : SigmaCompactSpace (Completion.Ambient disk) := by

  refine ⟨⟨fun n : ℕ => {x | actualCompletedHeight disk x ≤ (n : ℝ)},

    fun n => actualCompletedHeight_sublevel_isCompact disk n (Nat.cast_nonneg n), ?_⟩⟩

  apply Set.eq_univ_of_forall

  intro x

  obtain ⟨n, hn⟩ := exists_nat_gt (actualCompletedHeight disk x)

  exact mem_iUnion.mpr ⟨n, hn.le⟩



theorem actual_boundary_is_one_of_the_two_original_boundaries

    (p : Completion.AmbientBoundary disk) :

    (∃ s : UnitS3, Completion.outerBoundary disk s = p) ∨

    (∃ s : UnitS3, Completion.innerBoundary disk s = p) := by

  have hp := p.property

  change (p : GlobalBlowup disk) ∈ (𝓡∂ 4).boundary (GlobalBlowup disk) at hp

  rw [global_boundary_collar_ends] at hp

  rcases hp with ⟨s, hs⟩ | ⟨s, hs⟩

  · exact Or.inl ⟨s, Subtype.ext hs⟩

  · exact Or.inr ⟨s, Subtype.ext hs⟩



theorem actual_completed_height_above_core_is_on_an_original_end

    (R : ℝ) (hR : 0 ≤ R) (x : Completion.Ambient disk)

    (hx : R < actualCompletedHeight disk x) :

    ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime),

      R < p.2.val ∧ ASDGeometry.openEndMap (d := disk) e p = x := by

  induction x using Quotient.inductionOn with

  | h x =>

    cases x with

    | inl x =>

      change R < 0 at hx

      exact (not_lt_of_ge hR hx).elim

    | inr p =>

      change R < p.2.val at hx

      have hpos : 0 < p.2.val := hR.trans_lt hx

      rcases actual_boundary_is_one_of_the_two_original_boundaries disk p.1 with

        ⟨s, hs⟩ | ⟨s, hs⟩

      · refine ⟨true, (s, ⟨p.2.val, hpos⟩), hx, ?_⟩

        change Completion.endMap (Completion.AmbientBoundary disk)

          (Completion.outerBoundary disk s, p.2) = _

        rw [hs]

        rfl

      · refine ⟨false, (s, ⟨p.2.val, hpos⟩), hx, ?_⟩

        change Completion.endMap (Completion.AmbientBoundary disk)

          (Completion.innerBoundary disk s, p.2) = _

        rw [hs]

        rfl



/-- A smooth cutoff is first built on the actual completion, so its restriction

also crosses the full axis. The nonsmooth seam of the auxiliary height is never

differentiated. -/

theorem actual_completed_axis_has_smooth_height_freeze

    (G : Completion.Geometry disk) (R : ℝ) (hR : 0 ≤ R) :

    letI := G.ambientT2

    letI := G.ambientSecondCountable

    letI := G.ambientCharts

    letI := G.ambientManifold

    ∃ f : Completion.Ambient disk → ℝ,

      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f ∧ HasCompactSupport f ∧

      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧

      (∀ x, actualCompletedHeight disk x ≤ R → f x = 1) ∧

      (∀ x, R + 1 ≤ actualCompletedHeight disk x → f x = 0) := by

  let _ := G.ambientT2

  let _ := G.ambientSecondCountable

  let _ := G.ambientCharts

  let _ := G.ambientManifold

  let _ := actual_completion_is_sigmaCompact disk

  have hheight := actualCompletedHeight_continuous disk

  have hzero : IsClosed {x | R + 1 ≤ actualCompletedHeight disk x} :=

    isClosed_le continuous_const hheight

  have hone : IsClosed {x | actualCompletedHeight disk x ≤ R} :=

    isClosed_le hheight continuous_const

  have hdis : Disjoint {x | R + 1 ≤ actualCompletedHeight disk x}

      {x | actualCompletedHeight disk x ≤ R} := by

    apply Set.disjoint_left.mpr

    intro x hx hy

    change R + 1 ≤ actualCompletedHeight disk x at hx

    change actualCompletedHeight disk x ≤ R at hy

    linarith

  obtain ⟨f, hfzero, hfone, hfbounds⟩ :=

    exists_contMDiffMap_zero_one_of_isClosed (𝓡 4) hzero hone hdis (n := (⊤ : ℕ∞))

  have hsupp : tsupport f ⊆ {x | actualCompletedHeight disk x ≤ R + 1} := by

    apply closure_minimal _ (isClosed_le hheight continuous_const)

    intro x hx

    change actualCompletedHeight disk x ≤ R + 1

    apply le_of_lt

    by_contra hn

    exact hx (hfzero (le_of_not_gt hn))

  refine ⟨f, f.contMDiff, ?_, hfbounds, hfone, hfzero⟩

  exact (actualCompletedHeight_sublevel_isCompact disk (R + 1) (by linarith)).of_isClosed_subset

    isClosed_closure hsupp



end ActualOriginalCompletedBody



section ActualOriginalFreeze

variable {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)



/-- The first cutoff in the fixed contract, obtained from the actual completion

and the literal time coordinate of its two ends. -/

theorem original_full_axis_freeze_exists

    (endRegion : Bool → Set (ASDGeometry.Complement G))

    (r : Bool → ASDGeometry.Complement G → ℝ)

    (hregion : ∀ e p, p ∈ endRegion e ↔

      ∃ (z : UnitS3 × Completion.PositiveTime)

        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),

        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p)

    (hr : ∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)

      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),

      1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) :

    letI := G.ambientCharts

    letI := G.ambientManifold

    ∃ (T : ℝ) (freeze : ASDGeometry.Complement G → ℝ),

      T = 2 ∧ 0 ≤ T ∧ ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ freeze ∧

      (∀ p, 0 ≤ freeze p ∧ freeze p ≤ 1) ∧

      (∀ p, p ∉ endRegion false ∪ endRegion true → freeze p = 1) ∧

      (∀ e, ∀ p ∈ endRegion e, r e p ≤ T → freeze p = 1) ∧

      (∀ e, ∀ p ∈ endRegion e, T + 1 ≤ r e p → freeze p = 0) := by

  let _ := G.ambientCharts

  let _ := G.ambientManifold

  obtain ⟨f, hfsmooth, _, hfbounds, hfone, hfzero⟩ :=

    actual_completed_axis_has_smooth_height_freeze disk G 2 (by norm_num)

  have htime (e : Bool) (p : ASDGeometry.Complement G) (hp : p ∈ endRegion e) :

      actualCompletedHeight disk p.val = r e p := by

    obtain ⟨z, hz, hzt, rfl⟩ := (hregion e p).mp hp

    rw [hr e z hz hzt]

    exact actualCompletedHeight_openEnd disk e z

  refine ⟨2, (fun p => f p.val), rfl, by norm_num, ?_, ?_, ?_, ?_, ?_⟩

  · exact hfsmooth.comp contMDiff_subtype_val

  · exact fun p => hfbounds p.val

  · intro p hp

    apply hfone

    by_contra hn

    obtain ⟨e, z, hzt, heq⟩ :=

      actual_completed_height_above_core_is_on_an_original_end disk 2 (by norm_num) p.val

        (lt_of_not_ge hn)

    have hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk) := by

      rw [heq]

      exact p.property

    have hep : ASDGeometry.endPoint G e z hz = p := Subtype.ext heq

    have hpe : p ∈ endRegion e := (hregion e p).mpr ⟨z, hz, by linarith, hep⟩

    cases e

    · exact hp (Or.inl hpe)

    · exact hp (Or.inr hpe)

  · intro e p hp hpt

    exact hfone p.val (by rwa [htime e p hp])

  · intro e p hp hpt

    exact hfzero p.val (by rwa [htime e p hp])



end ActualOriginalFreeze



run_cmd recordBoundary "ACTUAL_FULL_AXIS_FREEZE_END"



section ActualBodyChartCover

variable {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)



/-- The finite body cover is chosen in genuine charts of the completion before

restriction to the punctured complement. Its ambient closure includes the axis. -/

theorem original_bounded_body_has_finite_actual_chart_cover (R : ℝ) (hR : 0 ≤ R) :

    letI := G.ambientCharts

    ∃ (q : ℕ) (site : Fin q → Completion.Ambient disk)

      (V : Fin q → Set (ASDGeometry.Complement G)),

      (∀ j, IsOpen (V j) ∧ IsCompact (closure (Subtype.val '' V j)) ∧

        Subtype.val '' V j ⊆ (chartAt (Model 4) (site j)).source) ∧

      (∀ p : ASDGeometry.Complement G, actualCompletedHeight disk p.val ≤ R →

        ∃ j : Fin q, p ∈ V j) := by

  classical

  let _ := G.ambientCharts

  let _ := G.ambientT2

  let _ := Manifold.locallyCompact_of_finiteDimensional (M := Completion.Ambient disk) (𝓡 4)

  choose U hUopen hUmem hUcompact using

    fun x : Completion.Ambient disk => exists_isOpen_mem_isCompact_closure x

  let W : Completion.Ambient disk → Set (Completion.Ambient disk) :=

    fun x => U x ∩ (chartAt (Model 4) x).source

  have hWopen (x) : IsOpen (W x) := (hUopen x).inter (chartAt (Model 4) x).open_source

  have hWmem (x) : x ∈ W x := ⟨hUmem x, mem_chart_source (Model 4) x⟩

  have hWcompact (x) : IsCompact (closure (W x)) :=

    (hUcompact x).of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)

  have hcover : {x | actualCompletedHeight disk x ≤ R} ⊆ ⋃ x, W x :=

    fun x _ => mem_iUnion.mpr ⟨x, hWmem x⟩

  obtain ⟨sites, hsites⟩ :=

    (actualCompletedHeight_sublevel_isCompact disk R hR).elim_finite_subcover W hWopen hcover

  let q := sites.card

  let site : Fin q → Completion.Ambient disk := fun j => (sites.equivFin.symm j).val

  let V : Fin q → Set (ASDGeometry.Complement G) := fun j => Subtype.val ⁻¹' W (site j)

  refine ⟨q, site, V, ?_, ?_⟩

  · intro j

    have himage : Subtype.val '' V j ⊆ W (site j) := image_preimage_subset _ _

    exact ⟨(hWopen _).preimage continuous_subtype_val,

      (hWcompact _).of_isClosed_subset isClosed_closure (closure_mono himage),

      himage.trans inter_subset_right⟩

  · intro p hp

    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.mp (hsites hp)

    let j : Fin q := sites.equivFin ⟨x, hx⟩

    have hsite : site j = x := by simp [site, j]

    refine ⟨j, ?_⟩

    change p.val ∈ W (site j)

    rwa [hsite]



end ActualBodyChartCover



run_cmd recordBoundary "ACTUAL_FINITE_BODY_CHART_COVER_END"



section ActualClosedFarEnds

variable {K : Representative} (disk : ImmersedDisk K)



def actualEndBoundary (e : Bool) (s : UnitS3) : Completion.AmbientBoundary disk :=

  if e then Completion.outerBoundary disk s else Completion.innerBoundary disk s



theorem actualEndBoundary_continuous (e : Bool) : Continuous (actualEndBoundary disk e) := by

  cases e

  · exact ((globalInnerCollar_smooth disk).continuous.comp

      (continuous_id.prodMk continuous_const)).subtype_mk _

  · exact ((globalOuterCollar_smooth disk).continuous.comp

      (continuous_id.prodMk continuous_const)).subtype_mk _



theorem actual_openEnd_eq_attached_boundary (e : Bool)

    (p : UnitS3 × Completion.PositiveTime) :

    ASDGeometry.openEndMap (d := disk) e p =

      Completion.endMap (Completion.AmbientBoundary disk)

        (actualEndBoundary disk e p.1, Completion.positiveTimeToEndTime p.2) := by

  cases e <;> rfl



def actualFarAmbient (e : Bool) (R : ℝ) : Set (Completion.Ambient disk) :=

  Completion.endMap (Completion.AmbientBoundary disk) ''

    {p : Completion.AmbientBoundary disk × Completion.EndTime |

      p.1 ∈ range (actualEndBoundary disk e) ∧ R ≤ p.2.val}



theorem actualFarAmbient_isClosed (e : Bool) (R : ℝ) (hR : 0 < R) :

    IsClosed (actualFarAmbient disk e R) := by

  have hboundary : IsClosed (range (actualEndBoundary disk e)) :=

    (isCompact_range (actualEndBoundary_continuous disk e)).isClosed

  apply isClosed_positive_attached_end_image

  · exact (hboundary.preimage continuous_fst).inter

      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd))

  · intro p hp

    exact hR.trans_le hp.2



theorem actualFarAmbient_iff_end_coordinates (e : Bool) (R : ℝ) (hR : 0 < R)

    (x : Completion.Ambient disk) :

    x ∈ actualFarAmbient disk e R ↔

      ∃ p : UnitS3 × Completion.PositiveTime,

        R ≤ p.2.val ∧ ASDGeometry.openEndMap (d := disk) e p = x := by

  constructor

  · rintro ⟨⟨a, t⟩, ⟨⟨s, hs⟩, ht⟩, heq⟩

    refine ⟨(s, ⟨t.val, hR.trans_le ht⟩), ht, ?_⟩

    rw [actual_openEnd_eq_attached_boundary]

    change Completion.endMap (Completion.AmbientBoundary disk)

      (actualEndBoundary disk e s, t) = x

    rw [hs]

    exact heq

  · rintro ⟨p, ht, heq⟩

    refine ⟨(actualEndBoundary disk e p.1, Completion.positiveTimeToEndTime p.2),

      ⟨⟨p.1, rfl⟩, ht⟩, ?_⟩

    rw [← actual_openEnd_eq_attached_boundary]

    exact heq



theorem original_far_end_in_time_coordinates_isClosed

    (G : Completion.Geometry disk)

    (endRegion : Bool → Set (ASDGeometry.Complement G))

    (r : Bool → ASDGeometry.Complement G → ℝ)

    (hregion : ∀ e p, p ∈ endRegion e ↔

      ∃ (z : UnitS3 × Completion.PositiveTime)

        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),

        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p)

    (hr : ∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)

      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),

      1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val)

    (e : Bool) (R : ℝ) (hR : 1 < R) :

    IsClosed {p : ASDGeometry.Complement G | p ∈ endRegion e ∧ R ≤ r e p} := by

  have heq : {p : ASDGeometry.Complement G | p ∈ endRegion e ∧ R ≤ r e p} =

      Subtype.val ⁻¹' actualFarAmbient disk e R := by

    ext p

    constructor

    · rintro ⟨hp, hpt⟩

      obtain ⟨z, hz, hzt, rfl⟩ := (hregion e p).mp hp

      apply (actualFarAmbient_iff_end_coordinates disk e R (by linarith) _).mpr

      exact ⟨z, by rwa [hr e z hz hzt] at hpt, rfl⟩

    · intro hp

      obtain ⟨z, hzt, heq⟩ :=

        (actualFarAmbient_iff_end_coordinates disk e R (by linarith) _).mp hp

      have hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk) := by

        rw [heq]

        exact p.property

      have hep : ASDGeometry.endPoint G e z hz = p := Subtype.ext heq

      have hzt' : 1 < z.2.val := hR.trans_le hzt

      refine ⟨(hregion e p).mpr ⟨z, hz, hzt', hep⟩, ?_⟩

      rw [← hep, hr e z hz hzt']

      exact hzt

  rw [heq]

  exact (actualFarAmbient_isClosed disk e R (by linarith)).preimage continuous_subtype_val



end ActualClosedFarEnds



run_cmd recordBoundary "ACTUAL_CLOSED_FAR_ENDS_END"



section FiniteSquarePartition

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]

  [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]



/-- The finite cover has already been chosen on the unpunctured completion.

Smooth subordination on its open complement therefore needs no false claim

that the body remains compact after removing the axis. -/

theorem finite_body_and_two_end_square_partition

    (q : ℕ) (V : Fin q → Set M) (tail far : Bool → Set M)

    (hV : ∀ j, IsOpen (V j)) (htail : ∀ e, IsOpen (tail e))

    (hfar : ∀ e, IsClosed (far e) ∧ far e ⊆ tail e)

    (hdis : Disjoint (far false) (far true))

    (hcover : ∀ x, (∃ j, x ∈ V j) ∨ x ∈ tail false ∨ x ∈ tail true) :

    ∃ χ : (Fin q ⊕ Bool) → M → ℝ,

      (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (χ i)) ∧

      (∀ i x, 0 ≤ χ i x ∧ χ i x ≤ 1) ∧

      (∀ x, ∑ i, χ i x ^ 2 = 1) ∧

      (∀ j, tsupport (χ (.inl j)) ⊆ V j) ∧

      (∀ e, tsupport (χ (.inr e)) ⊆ tail e) ∧

      (∀ e x, x ∈ far e → ∀ i, χ i x = if i = .inr e then 1 else 0) := by

  classical

  let U : (Fin q ⊕ Bool) → Set M

    | .inl j => V j ∩ (far false)ᶜ ∩ (far true)ᶜ

    | .inr false => tail false ∩ (far true)ᶜ

    | .inr true => tail true ∩ (far false)ᶜ

  have ho : ∀ i, IsOpen (U i) := by

    rintro (j | (_ | _))

    · exact ((hV j).inter (hfar false).1.isOpen_compl).inter (hfar true).1.isOpen_compl

    · exact (htail false).inter (hfar true).1.isOpen_compl

    · exact (htail true).inter (hfar false).1.isOpen_compl

  have hUcover : (univ : Set M) ⊆ ⋃ i, U i := by

    intro x _

    by_cases h0 : x ∈ far false

    · exact mem_iUnion_of_mem (.inr false)

        ⟨(hfar false).2 h0, fun h1 => Set.disjoint_left.mp hdis h0 h1⟩

    by_cases h1 : x ∈ far true

    · exact mem_iUnion_of_mem (.inr true)

        ⟨(hfar true).2 h1, h0⟩

    rcases hcover x with ⟨j, hj⟩ | hx | hx

    · exact mem_iUnion_of_mem (.inl j) ⟨⟨hj, h0⟩, h1⟩

    · exact mem_iUnion_of_mem (.inr false) ⟨hx, h1⟩

    · exact mem_iUnion_of_mem (.inr true) ⟨hx, h0⟩

  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate

    (𝓡 4) isClosed_univ U ho hUcover

  have hsum (x : M) : ∑ i, ρ i x = 1 := by

    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)

  let normSq : M → ℝ := fun x => ∑ i, ρ i x ^ 2

  have hpos (x : M) : 0 < normSq x := by

    obtain ⟨i, hi⟩ : ∃ i, 0 < ρ i x := by

      by_contra hc

      push Not at hc

      have hz : ∀ i, ρ i x = 0 := fun i => le_antisymm (hc i) (ρ.nonneg i x)

      have hh := hsum x

      simp [hz] at hh

    exact (sq_pos_of_pos hi).trans_le

      (Finset.single_le_sum (fun j _ => sq_nonneg (ρ j x)) (Finset.mem_univ i))

  have hnormSq : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ normSq :=

    contMDiff_finsetSum (fun i _ => (ρ i).contMDiff.pow 2)

  have hsqrt : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun x => Real.sqrt (normSq x)) :=

    fun x => (Real.contDiffAt_sqrt (hpos x).ne').comp_contMDiffAt (hnormSq x)

  let χ : (Fin q ⊕ Bool) → M → ℝ := fun i x => ρ i x / Real.sqrt (normSq x)

  have hχ (i) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (χ i) :=

    (ρ i).contMDiff.div₀ hsqrt (fun x => (Real.sqrt_pos.mpr (hpos x)).ne')

  have hsupp (i) : tsupport (χ i) ⊆ U i := by

    apply Subset.trans (closure_mono ?_) (hρ i)

    intro x hx

    exact (div_ne_zero_iff.mp hx).1

  have hρfar (e : Bool) (x : M) (hx : x ∈ far e) :

      ∀ i, ρ i x = if i = .inr e then 1 else 0 := by

    have hz : ∀ i : Fin q ⊕ Bool, i ≠ .inr e → ρ i x = 0 := by

      intro i hi

      apply image_eq_zero_of_notMem_tsupport

      intro hs

      have hu := hρ i hs

      cases e <;> rcases i with j | (_ | _) <;> simp_all [U]

    have hone : ρ (.inr e) x = 1 := by

      have h := hsum x

      rw [Finset.sum_eq_single (.inr e) (fun i _ hi => hz i hi) (by simp)] at h

      exact h

    intro i

    by_cases hi : i = .inr e

    · simpa [hi] using hone

    · simpa [hi] using hz i hi

  refine ⟨χ, hχ, ?_, ?_, ?_, ?_, ?_⟩

  · intro i x

    refine ⟨div_nonneg (ρ.nonneg i x) (Real.sqrt_nonneg _), ?_⟩

    apply (div_le_one (Real.sqrt_pos.mpr (hpos x))).mpr

    have hs : ρ i x ^ 2 ≤ normSq x :=

      Finset.single_le_sum (fun j _ => sq_nonneg (ρ j x)) (Finset.mem_univ i)

    nlinarith [Real.sq_sqrt (hpos x).le, Real.sqrt_nonneg (normSq x), ρ.nonneg i x]

  · intro x

    simp only [χ, div_pow, ← Finset.sum_div]

    rw [Real.sq_sqrt (hpos x).le]

    exact div_self (hpos x).ne'

  · exact fun j x hx => (hsupp _ hx).1.1

  · rintro (_ | _) x hx

    · exact (hsupp _ hx).1

    · exact (hsupp _ hx).1

  · intro e x hx i

    have hnorm : normSq x = 1 := by cases e <;> simp [normSq, hρfar _ x hx]

    simp [χ, hnorm, hρfar e x hx i]



end FiniteSquarePartition



section ActualOriginalSquarePartition

variable {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)



theorem original_full_axis_atlas_has_actual_finite_square_partition

    (endRegion : Bool → Set (ASDGeometry.Complement G))

    (r : Bool → ASDGeometry.Complement G → ℝ)

    (hopen : ∀ e, IsOpen (endRegion e))

    (hdis : Disjoint (endRegion false) (endRegion true))

    (hregion : ∀ e p, p ∈ endRegion e ↔

      ∃ (z : UnitS3 × Completion.PositiveTime)

        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),

        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p)

    (hr : ∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)

      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),

      1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) :

    letI := G.ambientCharts

    letI := G.ambientManifold

    ∃ (q : ℕ) (site : Fin q → Completion.Ambient disk)

      (V : Fin q → Set (ASDGeometry.Complement G))

      (χ : (Fin q ⊕ Bool) → ASDGeometry.Complement G → ℝ),

      (∀ j, IsOpen (V j) ∧ IsCompact (closure (Subtype.val '' V j)) ∧

        Subtype.val '' V j ⊆ (chartAt (Model 4) (site j)).source) ∧

      (∀ p, (∃ j, p ∈ V j) ∨ p ∈ endRegion false ∨ p ∈ endRegion true) ∧

      (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (χ i) ∧ ∀ p, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧

      (∀ p, ∑ i, χ i p ^ 2 = 1) ∧

      (∀ j, tsupport (χ (.inl j)) ⊆ V j) ∧

      (∀ e, tsupport (χ (.inr e)) ⊆ endRegion e) ∧

      (∀ e, ∀ p ∈ endRegion e, 4 ≤ r e p →

        χ (.inr e) p = 1 ∧ ∀ i, i ≠ .inr e → χ i p = 0) := by

  classical

  let _ := G.ambientCharts

  let _ := G.ambientManifold

  let _ := Manifold.locallyCompact_of_finiteDimensional (M := ASDGeometry.Complement G) (𝓡 4)

  obtain ⟨q, site, V, hV, hVcover⟩ :=

    original_bounded_body_has_finite_actual_chart_cover G 2 (by norm_num)

  have hcover (p : ASDGeometry.Complement G) :

      (∃ j, p ∈ V j) ∨ p ∈ endRegion false ∨ p ∈ endRegion true := by

    by_cases hp : actualCompletedHeight disk p.val ≤ 2

    · exact Or.inl (hVcover p hp)

    obtain ⟨e, z, hzt, heq⟩ :=

      actual_completed_height_above_core_is_on_an_original_end disk 2 (by norm_num) p.val

        (lt_of_not_ge hp)

    have hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk) := by

      rw [heq]

      exact p.property

    have hep : ASDGeometry.endPoint G e z hz = p := Subtype.ext heq

    have hpe : p ∈ endRegion e := (hregion e p).mpr ⟨z, hz, by linarith, hep⟩

    cases e

    · exact Or.inr (Or.inl hpe)

    · exact Or.inr (Or.inr hpe)

  let far : Bool → Set (ASDGeometry.Complement G) := fun e =>

    {p | p ∈ endRegion e ∧ 4 ≤ r e p}

  have hfar (e) : IsClosed (far e) ∧ far e ⊆ endRegion e :=

    ⟨original_far_end_in_time_coordinates_isClosed disk G endRegion r hregion hr e 4

      (by norm_num), fun _ hp => hp.1⟩

  have hdisfar : Disjoint (far false) (far true) :=

    hdis.mono (hfar false).2 (hfar true).2

  obtain ⟨χ, hχsmooth, hχbounds, hχsum, hχbody, hχtail, hχfar⟩ :=

    finite_body_and_two_end_square_partition q V endRegion far (fun j => (hV j).1)

      hopen hfar hdisfar hcover

  refine ⟨q, site, V, χ, hV, hcover, ?_, hχsum, hχbody, hχtail, ?_⟩

  · exact fun i => ⟨hχsmooth i, hχbounds i⟩

  · intro e p hp hpt

    have hfarpoint : p ∈ far e := ⟨hp, hpt⟩

    refine ⟨?_, ?_⟩

    · simpa using hχfar e p hfarpoint (.inr e)

    · intro i hi

      simpa [hi] using hχfar e p hfarpoint i



end ActualOriginalSquarePartition



run_cmd recordBoundary "ACTUAL_ORIGINAL_SQUARE_PARTITION_END"



theorem actual_chart_comap_measures_are_measure_preserving

    {M : Type u} [MeasurableSpace M] (μ : Measure M)

    {I : Type v} (chart : I → Set M) (hmeas : ∀ i, MeasurableSet (chart i)) :

    ∃ νloc : ∀ i, Measure (chart i),

      (∀ i, νloc i = Measure.comap (fun p : chart i => p.val) μ) ∧

      (∀ i, MeasurePreserving (fun p : chart i => p.val) (νloc i) (μ.restrict (chart i))) := by

  refine ⟨fun i => Measure.comap (fun p : chart i => p.val) μ, fun _ => rfl, ?_⟩

  intro i

  exact ⟨measurable_subtype_coe, map_comap_subtype_coe (hmeas i) μ⟩



run_cmd recordBoundary "ACTUAL_CHART_COMAP_MEASURES_END"



section ActualGeometryBundle

variable {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)



theorem original_geometry_supplies_freeze_partition_and_actual_chart_measures

    (endRegion : Bool → Set (ASDGeometry.Complement G))

    (r : Bool → ASDGeometry.Complement G → ℝ)

    (hopen : ∀ e, IsOpen (endRegion e))

    (hdis : Disjoint (endRegion false) (endRegion true))

    (hregion : ∀ e p, p ∈ endRegion e ↔

      ∃ (z : UnitS3 × Completion.PositiveTime)

        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),

        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p)

    (hr : ∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)

      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),

      1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) :

    letI := G.ambientCharts

    letI := G.ambientManifold

    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)

    ∀ μ : Measure (ASDGeometry.Complement G),

    ∃ (T : ℝ) (freeze : ASDGeometry.Complement G → ℝ)

      (q : ℕ) (site : Fin q → Completion.Ambient disk)

      (V : Fin q → Set (ASDGeometry.Complement G))

      (χ : (Fin q ⊕ Bool) → ASDGeometry.Complement G → ℝ),

      T = 2 ∧ 0 ≤ T ∧ ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ freeze ∧

      (∀ p, 0 ≤ freeze p ∧ freeze p ≤ 1) ∧

      (∀ p, p ∉ endRegion false ∪ endRegion true → freeze p = 1) ∧

      (∀ e, ∀ p ∈ endRegion e, r e p ≤ T → freeze p = 1) ∧

      (∀ e, ∀ p ∈ endRegion e, T + 1 ≤ r e p → freeze p = 0) ∧

      (∀ j, IsOpen (V j) ∧ IsCompact (closure (Subtype.val '' V j)) ∧

        Subtype.val '' V j ⊆ (chartAt (Model 4) (site j)).source) ∧

      (∀ p, (∃ j, p ∈ V j) ∨ p ∈ endRegion false ∨ p ∈ endRegion true) ∧

      (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (χ i) ∧ ∀ p, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧

      (∀ p, ∑ i, χ i p ^ 2 = 1) ∧

      (∀ j, tsupport (χ (.inl j)) ⊆ V j) ∧

      (∀ e, tsupport (χ (.inr e)) ⊆ endRegion e) ∧

      (∀ e, ∀ p ∈ endRegion e, T + 2 ≤ r e p →

        χ (.inr e) p = 1 ∧ ∀ i, i ≠ .inr e → χ i p = 0) ∧

      let chart := Sum.elim V endRegion

      ∃ νloc : ∀ i, Measure (chart i),

        (∀ i, νloc i = Measure.comap (fun p : chart i => p.val) μ) ∧

        (∀ i, MeasurePreserving (fun p : chart i => p.val) (νloc i) (μ.restrict (chart i))) := by

  let _ := G.ambientCharts

  let _ := G.ambientManifold

  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)

  have : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

  intro μ

  obtain ⟨T, freeze, rfl, hT, hfreezeSmooth, hfreezeBounds, hfreezeBody, hfreezeIn, hfreezeOut⟩ :=

    original_full_axis_freeze_exists G endRegion r hregion hr

  obtain ⟨q, site, V, χ, hV, hcover, hχsmooth, hχsum, hχbody, hχend, hχfar⟩ :=

    original_full_axis_atlas_has_actual_finite_square_partition G endRegion r hopen hdis hregion hr

  refine ⟨2, freeze, q, site, V, χ, rfl, hT, hfreezeSmooth, hfreezeBounds,

    hfreezeBody, hfreezeIn, hfreezeOut, hV, hcover, hχsmooth, hχsum, hχbody, hχend, ?_, ?_⟩

  · intro e p hp hpt

    apply hχfar e p hp

    norm_num at hpt ⊢

    exact hpt

  · apply actual_chart_comap_measures_are_measure_preserving μ (Sum.elim V endRegion)

    rintro (j | e)

    · exact (hV j).1.measurableSet

    · exact (hopen e).measurableSet



end ActualGeometryBundle



run_cmd recordBoundary "ACTUAL_FULL_AXIS_GEOMETRY_BUNDLE_END"



section ActualL2ChartMaps



/-- Restriction and cutoff return on an actual measurable chart, together with

the uncut zero extension used to read a local vector as a global physical one.

All three maps use the literal comap measure of this chart. -/

theorem actual_L2_chart_read_return_and_physical_extension

    {M : Type u} [MeasurableSpace M] (μ : Measure M)

    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

    (chart : Set M) (hchart : MeasurableSet chart)

    (χ : M → ℝ) (hχ : Measurable χ) (hχbound : ∀ p, |χ p| ≤ 1)

    (hχout : ∀ p ∉ chart, χ p = 0) :

    let ν := Measure.comap (fun p : chart => p.val) μ

    ∃ (read : Lp F 2 μ →L[ℝ] Lp F 2 ν)

      (ret extend : Lp F 2 ν →L[ℝ] Lp F 2 μ),

      ‖read‖ ≤ 1 ∧ ‖ret‖ ≤ 1 ∧ ‖extend‖ ≤ 1 ∧

      (∀ f, (fun p => read f p) =ᵐ[ν] fun p => χ p.val • f p.val) ∧

      (∀ g, (fun p : chart => extend g p.val) =ᵐ[ν] fun p => g p) ∧

      (∀ g, (fun p => extend g p) =ᵐ[μ.restrict chartᶜ] 0) ∧

      (∀ f, (fun p => extend (read f) p) =ᵐ[μ] fun p => χ p • f p) ∧

      (∀ g, (fun p => ret g p) =ᵐ[μ] fun p => χ p • extend g p) ∧

      (∀ f, (fun p => ret (read f) p) =ᵐ[μ] fun p => χ p ^ 2 • f p) := by

  classical

  let ν := Measure.comap (fun p : chart => p.val) μ

  have he : MeasurableEmbedding (fun p : chart => p.val) :=

    MeasurableEmbedding.subtype_coe hchart

  have hpres : MeasurePreserving (fun p : chart => p.val) ν

      (μ.restrict (range (fun p : chart => p.val))) := by

    simpa only [Subtype.range_coe] using

      (show MeasurePreserving (fun p : chart => p.val) ν (μ.restrict chart) from

        ⟨measurable_subtype_coe, map_comap_subtype_coe hchart μ⟩)

  have hframes : ∀ᵐ p : chart ∂ν,

      ‖ContinuousLinearMap.id ℝ F‖ ≤ (1 : ℝ) ∧

      ‖ContinuousLinearMap.id ℝ F‖ ≤ (1 : ℝ) ∧

      (ContinuousLinearMap.id ℝ F).comp (ContinuousLinearMap.id ℝ F) =

        ContinuousLinearMap.id ℝ F ∧

      (ContinuousLinearMap.id ℝ F).comp (ContinuousLinearMap.id ℝ F) =

        ContinuousLinearMap.id ℝ F := by

    filter_upwards [] with p

    exact ⟨ContinuousLinearMap.norm_id_le, ContinuousLinearMap.norm_id_le, by simp, by simp⟩

  have hχrange : ∀ p, p ∉ range (fun p : chart => p.val) → χ p = 0 := by

    simpa only [Subtype.range_coe] using hχout

  obtain ⟨read, ret, sq, sqc, hreadNorm, hretNorm, _, _, hread, hret,

      hretOut, hsq, _, hcomp, _⟩ :=

    OriginalASDPhysicalAtlasFredholmAssembly.actual_body_or_end_coordinate_cutoffs_are_bounded_and_compose_to_their_square

      M chart μ ν F F (fun p : chart => p.val) he hpres χ hχ hχbound hχrange

      (fun _ => ContinuousLinearMap.id ℝ F) (fun _ => ContinuousLinearMap.id ℝ F)

      1 1 zero_le_one zero_le_one aestronglyMeasurable_const aestronglyMeasurable_const hframes

  let unitCut : M → ℝ := chart.indicator (fun _ => 1)

  have hunitMeas : Measurable unitCut := measurable_const.indicator hchart

  have hunitBound (p : M) : |unitCut p| ≤ 1 := by

    by_cases hp : p ∈ chart <;> simp [unitCut, hp]

  have hunitOut : ∀ p, p ∉ range (fun p : chart => p.val) → unitCut p = 0 := by

    simp only [Subtype.range_coe]

    intro p hp

    simp [unitCut, hp]

  obtain ⟨pull, extend, _, _, _, hextendNorm, _, _, _, hextendIn,

      hextendOut, _⟩ :=

    OriginalASDPhysicalAtlasFredholmAssembly.actual_body_or_end_coordinate_cutoffs_are_bounded_and_compose_to_their_square

      M chart μ ν F F (fun p : chart => p.val) he hpres unitCut hunitMeas hunitBound hunitOut

      (fun _ => ContinuousLinearMap.id ℝ F) (fun _ => ContinuousLinearMap.id ℝ F)

      1 1 zero_le_one zero_le_one aestronglyMeasurable_const aestronglyMeasurable_const hframes

  have hextendIn' (g : Lp F 2 ν) :

      (fun p : chart => extend g p.val) =ᵐ[ν] fun p => g p := by

    simpa only [unitCut, Set.indicator_of_mem (Subtype.property _),

      ContinuousLinearMap.id_apply, one_smul] using hextendIn g

  have hextendOut' (g : Lp F 2 ν) :

      (fun p => extend g p) =ᵐ[μ.restrict chartᶜ] 0 := by

    simpa only [Subtype.range_coe] using hextendOut g

  have hread' (f : Lp F 2 μ) :

      (fun p => read f p) =ᵐ[ν] fun p => χ p.val • f p.val := by

    simpa only [ContinuousLinearMap.id_apply] using hread f

  have hret' (g : Lp F 2 ν) :

      (fun p : chart => ret g p.val) =ᵐ[ν] fun p => χ p.val • g p := by

    simpa only [ContinuousLinearMap.id_apply] using hret g

  have hretOut' (g : Lp F 2 ν) :

      (fun p => ret g p) =ᵐ[μ.restrict chartᶜ] 0 := by

    simpa only [Subtype.range_coe] using hretOut g

  have split_ae {a b : M → F}

      (hin : (fun p : chart => a p.val) =ᵐ[ν] fun p => b p.val)

      (hout : a =ᵐ[μ.restrict chartᶜ] b) : a =ᵐ[μ] b := by

    apply ae_of_ae_restrict_of_ae_restrict_compl chart _ hout

    rw [← map_comap_subtype_coe hchart μ]

    exact he.ae_map_iff.mpr hin

  refine ⟨read, ret, extend, hreadNorm, hretNorm, hextendNorm,

    hread', hextendIn', hextendOut', ?_, ?_, ?_⟩

  · intro f

    apply split_ae

    · filter_upwards [hextendIn' (read f), hread' f] with p hp hreadp

      exact hp.trans hreadp

    · filter_upwards [hextendOut' (read f), ae_restrict_mem hchart.compl] with p hp hpc

      simpa only [hχout p hpc, zero_smul, Pi.zero_apply] using hp

  · intro g

    apply split_ae

    · filter_upwards [hret' g, hextendIn' g] with p hp hext

      rw [hp, hext]

    · filter_upwards [hretOut' g, ae_restrict_mem hchart.compl] with p hp hpc

      simpa only [hχout p hpc, zero_smul, Pi.zero_apply] using hp

  · intro f

    have heq : ret (read f) = sq f := congrArg (fun T => T f) hcomp

    rw [heq]

    exact hsq f



end ActualL2ChartMaps



run_cmd recordBoundary "ACTUAL_L2_CHART_PHYSICAL_READ_RETURN_END"



section ActualFiniteL2Assembly



/-- The actual finite partition gives the exact target reconstruction identity,

with the same read, return and physical zero-extension maps at every site. -/

theorem actual_finite_L2_chart_maps_reconstruct_the_same_target

    {M : Type u} [MeasurableSpace M] (μ : Measure M)

    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

    {I : Type*} [Fintype I] (chart : I → Set M) (hmeas : ∀ i, MeasurableSet (chart i))

    (χ : I → M → ℝ) (hχmeas : ∀ i, Measurable (χ i))

    (hχbound : ∀ i p, |χ i p| ≤ 1) (hχout : ∀ i p, p ∉ chart i → χ i p = 0)

    (hχsum : ∀ p, ∑ i, χ i p ^ 2 = 1) :

    let ν := fun i => Measure.comap (fun p : chart i => p.val) μ

    ∃ (read : ∀ i, Lp F 2 μ →L[ℝ] Lp F 2 (ν i))

      (ret extend : ∀ i, Lp F 2 (ν i) →L[ℝ] Lp F 2 μ),

      (∀ i, ‖read i‖ ≤ 1 ∧ ‖ret i‖ ≤ 1 ∧ ‖extend i‖ ≤ 1) ∧

      (∀ i f, (fun p => extend i (read i f) p) =ᵐ[μ] fun p => χ i p • f p) ∧

      (∀ i g, (fun p => ret i g p) =ᵐ[μ] fun p => χ i p • extend i g p) ∧

      (∀ i f, (fun p => ret i (read i f) p) =ᵐ[μ] fun p => χ i p ^ 2 • f p) ∧

      (∑ i, (ret i).comp (read i)) = ContinuousLinearMap.id ℝ (Lp F 2 μ) := by

  classical

  let ν := fun i => Measure.comap (fun p : chart i => p.val) μ

  choose read ret extend hreadNorm hretNorm hextendNorm _ _ _ hread hret hsq using

    fun i => actual_L2_chart_read_return_and_physical_extension μ F

      (chart i) (hmeas i) (χ i) (hχmeas i) (hχbound i) (hχout i)

  refine ⟨read, ret, extend, (fun i => ⟨hreadNorm i, hretNorm i, hextendNorm i⟩),

    hread, hret, hsq, ?_⟩

  apply ContinuousLinearMap.ext

  intro f

  simp only [sum_apply, ContinuousLinearMap.comp_apply,

    ContinuousLinearMap.id_apply]

  apply Lp.ext

  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => ret i (read i f)),

    ae_all_iff.mpr (fun i => hsq i f)] with p hp hall

  calc

    (∑ i, ret i (read i f)) p = ∑ i, ret i (read i f) p := by simpa using hp

    _ = ∑ i, χ i p ^ 2 • f p := Finset.sum_congr rfl (fun i _ => hall i)

    _ = f p := by rw [← Finset.sum_smul, hχsum, one_smul]



end ActualFiniteL2Assembly



run_cmd recordBoundary "ACTUAL_FINITE_TARGET_RECONSTRUCTION_END"



theorem original_raw_target_cutoffs_have_exact_physical_reconstruction

    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

    (S : ASDSetup.Raw.{u} disk nu omega)

    (q : ℕ) (V : Fin q → Set (ASDGeometry.Complement S.completion))

    (endRegion : Bool → Set (ASDGeometry.Complement S.completion))

    (χ : (Fin q ⊕ Bool) → ASDGeometry.Complement S.completion → ℝ) :

    letI := S.completion.ambientCharts

    letI := S.completion.ambientManifold

    let P := ASDGeometry.Complement S.completion

    letI : MeasurableSpace P := borel P

    (∀ j, IsOpen (V j)) → (∀ e, IsOpen (endRegion e)) →

    (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (χ i) ∧ ∀ p, 0 ≤ χ i p ∧ χ i p ≤ 1) →

    (∀ p, ∑ i, χ i p ^ 2 = 1) →

    (∀ j, tsupport (χ (.inl j)) ⊆ V j) →

    (∀ e, tsupport (χ (.inr e)) ⊆ endRegion e) →

    let chart := Sum.elim V endRegion

    let νloc := fun i => Measure.comap (fun p : chart i => p.val) S.measure

    let N := EuclideanSpace ℝ (Fin 12)

    let Y := Lp N 2 S.measure

    ∃ (tIn : ∀ i, Y →L[ℝ] Lp N 2 (νloc i))

      (tOut readN : ∀ i, Lp N 2 (νloc i) →L[ℝ] Y),

      (∀ i, ‖tIn i‖ ≤ 1 ∧ ‖tOut i‖ ≤ 1 ∧ ‖readN i‖ ≤ 1) ∧

      (∀ i f, (fun p => readN i (tIn i f) p) =ᵐ[S.measure] fun p => χ i p • f p) ∧

      (∀ i f, (fun p => tOut i f p) =ᵐ[S.measure] fun p => χ i p • readN i f p) ∧

      (∀ i f, (fun p => tOut i (tIn i f) p) =ᵐ[S.measure] fun p => χ i p ^ 2 • f p) ∧

      (∀ f, ∑ i, tOut i (tIn i f) = f) := by

  let _ := S.completion.ambientCharts

  let _ := S.completion.ambientManifold

  let P := ASDGeometry.Complement S.completion

  let _ : MeasurableSpace P := borel P

  have : BorelSpace P := ⟨rfl⟩

  dsimp only

  intro hV hopen hχsmooth hχsum hχbody hχend

  let chart := Sum.elim V endRegion

  have hmeas (i) : MeasurableSet (chart i) := by

    rcases i with j | e

    · exact (hV j).measurableSet

    · exact (hopen e).measurableSet

  have hsupp (i) : tsupport (χ i) ⊆ chart i := by

    rcases i with j | e

    · exact hχbody j

    · exact hχend e

  have hχmeas (i) : Measurable (χ i) := (hχsmooth i).1.continuous.measurable

  have hχbound (i) (p) : |χ i p| ≤ 1 := by

    rw [abs_of_nonneg ((hχsmooth i).2 p).1]

    exact ((hχsmooth i).2 p).2

  have hχout (i) (p) (hp : p ∉ chart i) : χ i p = 0 :=

    image_eq_zero_of_notMem_tsupport (fun hx => hp (hsupp i hx))

  obtain ⟨tIn, tOut, readN, hnorm, hread, hret, hsq, hsum⟩ :=

    actual_finite_L2_chart_maps_reconstruct_the_same_target S.measure

      (EuclideanSpace ℝ (Fin 12)) chart hmeas χ hχmeas hχbound hχout hχsum

  refine ⟨tIn, tOut, readN, hnorm, hread, hret, hsq, ?_⟩

  intro f

  simpa only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using

    congrArg (fun T => T f) hsum



run_cmd recordBoundary "ACTUAL_RAW_TARGET_READ_RETURN_RECONSTRUCTION_END"



section OriginalInputCoreDensity



theorem exact_carrier_of_closure_has_dense_original_core

    {H : Type u} {X : Type v}

    [NormedAddCommGroup H] [NormedSpace ℝ H]

    [NormedAddCommGroup X] [NormedSpace ℝ X]

    (C : Set H) (S : Submodule ℝ H) (hS : (S : Set H) = closure C)

    (I : X ≃L[ℝ] S) : Dense {x : X | (I x : H) ∈ C} := by

  let f : X → H := fun x => (I x : H)

  have hf : Topology.IsInducing f :=

    Topology.IsInducing.subtypeVal.comp I.toHomeomorph.isInducing

  have himage : f '' {x : X | f x ∈ C} = C := by

    apply Set.Subset.antisymm

    · rintro y ⟨x, hx, rfl⟩

      exact hx

    · intro y hy

      have hmem : y ∈ (S : Set H) := by

        rw [hS]

        exact subset_closure hy

      let x := I.symm ⟨y, hmem⟩

      have hfx : f x = y := by simp [f, x]

      exact ⟨x, by change f x ∈ C; rwa [hfx], hfx⟩

  change Dense {x : X | f x ∈ C}

  apply hf.dense_iff.mpr

  intro x

  rw [himage]

  have hx : f x ∈ (S : Set H) := (I x).property

  rwa [hS] at hx



variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}

  (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)

  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)

  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)

  (Aref : ASDConfiguration.SmoothSU2Connection E)

  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)



local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)



/-- These are the actual source and self-dual target input cores. Their density

does not yet assert that every input core element has its differential output. -/

theorem original_source_and_target_input_cores_are_dense

    (k : ℕ) {X Y : Type v}

    [NormedAddCommGroup X] [NormedSpace ℝ X]

    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

    (SX : Submodule ℝ (ASDLinearization.SourceSpace μ k))

    (TY : Submodule ℝ (ASDLinearization.TargetSpace μ k))

    (hSX : (SX : Set _) = ASDLinearization.SourceSet E J atlas g μ Aref Dref k)

    (hTY : (TY : Set _) = ASDLinearization.TargetSet E J atlas g μ Aref Dref k)

    (IX : X ≃L[ℝ] SX) (IY : Y ≃L[ℝ] TY) :

    Dense {x : X | (IX x : ASDLinearization.SourceSpace μ k) ∈

      range (ASDDomains.jetMap E J atlas g μ Aref.val.val Dref 1 k)} ∧

    Dense {y : Y | (IY y : ASDLinearization.TargetSpace μ k) ∈

      ASDLinearization.TargetCoreSet E J atlas g μ Aref Dref k} := by

  exact ⟨exact_carrier_of_closure_has_dense_original_core _ SX hSX IX,

    exact_carrier_of_closure_has_dense_original_core _ TY hTY IY⟩



end OriginalInputCoreDensity



run_cmd recordBoundary "ACTUAL_ORIGINAL_INPUT_CORE_DENSITY_END"



section OriginalNativeCutoffLeibniz

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}

  (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)



local instance nativeBaseNormed : ∀ q, NormedAddCommGroup (E.Fiber q) :=

  fun q => ASDSectors.FramedSU2Bundle.normedFiber E q

local instance nativeBaseHermitian : ∀ q, InnerProductSpace ℂ (E.Fiber q) :=

  fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q

local instance nativeBaseRealNormed : ∀ q, NormedSpace ℝ (E.Fiber q) :=

  fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q

local instance nativeBaseScalarTower : ∀ q, IsScalarTower ℝ ℂ (E.Fiber q) :=

  fun q => ASDSectors.FramedSU2Bundle.scalarTower E q

local instance nativeBaseFinite : ∀ q, FiniteDimensional ℂ (E.Fiber q) :=

  fun q => ASDAdjoint.fiberFiniteDimensional E q

local instance nativeBaseComplete : ∀ q, CompleteSpace (E.Fiber q) :=

  fun q => ASDAdjoint.fiberCompleteSpace E q

local instance nativeAdjointNormed : ∀ q, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=

  fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))

local instance nativeAdjointInner : ∀ q, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=

  fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))

local instance nativeAdjointRealNormed : ∀ q, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=

  fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))



/-- The first covariant jet of the actual tensor has the literal cutoff

Leibniz term. The native connection and all LC correction slots are retained. -/

theorem original_first_covariant_jet_cutoff_leibniz :

    letI := G.ambientCharts

    letI := G.ambientManifold

    letI := J.fiberBundle

    letI := J.vectorBundle

    letI := J.smoothBundle

    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)

      (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}

      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)

      (_hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)

      (χ : ASDGeometry.Complement G → ℝ) (q : ASDGeometry.Complement G)

      (_hχ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) χ q)

      (v : Fin (p + 1) → TangentSpace (𝓡 4) q),

      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val (fun x => χ x • T x) 1 q v =

        χ q • CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 q v +

        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (χ q))

          (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) χ q (v 0))) • T q (fun i => v i.succ) := by

  let _ := G.ambientCharts

  let _ := G.ambientManifold

  let _ := J.fiberBundle

  let _ := J.vectorBundle

  let _ := J.smoothBundle

  intro g A D p T hT χ q hχ v

  let Y : Fin p → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=

    fun i => FiberBundle.extend (Model 4) (v i.succ)

  have hY (i) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent

      (fun x => (⟨x, Y i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q :=

    FiberBundle.mdifferentiableAt_extend (𝓡 4) (Model 4) (v i.succ)

  have hTe := AdjointTensorEvaluation.tensorEvaluation_mdiffAt E J T hT q Y hY

  have hcov := D.val.isCovariantDerivativeOnUniv.leibniz hTe hχ

  simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,

    CovariantSobolev.covariantStep, smul_apply]

  change D.val (χ • (fun x => T x (fun i => Y i x))) q _ - _ = _

  rw [hcov]

  simp only [add_apply, smul_apply,

    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,

    mvfderiv, Finset.smul_sum, smul_sub]

  simp only [Y, FiberBundle.extend_apply_self]

  exact add_sub_right_comm _ _ _



set_option backward.isDefEq.respectTransparency false in

/-- The zero-order background commutators cancel from the cutoff defect of the

original native covariant action, leaving exactly the same directional dχ. -/

theorem original_covariant_action_cutoff_leibniz :

    letI := G.ambientCharts

    letI := G.ambientManifold

    letI := J.fiberBundle

    letI := J.vectorBundle

    letI := J.smoothBundle

    ∀ (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)

      (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

      (a b : ASDAdjoint.CovariantTensor E 1)

      (_hb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)

      (χ : ASDGeometry.Complement G → ℝ) (q : ASDGeometry.Complement G)

      (_hχ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) χ q)

      (X Y : TangentSpace (𝓡 4) q) (s : E.Fiber q),

      ASDLinearization.covariantAction E J g Aref Dref a (fun p => χ p • b p) q X Y s =

        χ q • ASDLinearization.covariantAction E J g Aref Dref a b q X Y s +

        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (χ q))

          (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) χ q X)) •

            ASDAdjoint.AdjointFiber.toEnd _ (b q ![Y]) s := by

  let _ := G.ambientCharts

  let _ := G.ambientManifold

  let _ := J.fiberBundle

  let _ := J.vectorBundle

  let _ := J.smoothBundle

  intro g Aref Dref a b hb χ q hχ X Y s

  have htail : (fun i : Fin 1 => (![X, Y] : Fin 2 → TangentSpace (𝓡 4) q) i.succ) = ![Y] := by

    funext i

    fin_cases i

    rfl

  have hjet := original_first_covariant_jet_cutoff_leibniz E J g Aref.val.val Dref

    b hb χ q hχ ![X, Y]

  simp only [htail, Matrix.cons_val_zero] at hjet

  have hendAdd (U V : ASDAdjoint.Fiber E q) (z : E.Fiber q) :

      ASDAdjoint.AdjointFiber.toEnd _ (U + V) z =

        ASDAdjoint.AdjointFiber.toEnd _ U z + ASDAdjoint.AdjointFiber.toEnd _ V z := rfl

  have hendSmul (c : ℝ) (U : ASDAdjoint.Fiber E q) (z : E.Fiber q) :

      ASDAdjoint.AdjointFiber.toEnd _ (c • U) z =

        c • ASDAdjoint.AdjointFiber.toEnd _ U z := by

    change (algebraMap ℝ ℂ c) • (ASDAdjoint.AdjointFiber.toEnd _ U z) = _

    exact IsScalarTower.algebraMap_smul ℂ c _

  have hreal (U : E.Fiber q →L[ℂ] E.Fiber q) (c : ℝ) (z : E.Fiber q) :

      U (c • z) = c • U z := (U.restrictScalars ℝ).map_smul c z

  dsimp only [ASDLinearization.covariantAction]

  rw [hjet]

  simp only [smul_apply, hendAdd, hendSmul, hreal, smul_add, smul_sub]

  abel



set_option backward.isDefEq.respectTransparency false in

/-- The actual exterior-derivative row has the alternating dχ tensor, with the

same original background action on both sides. -/

theorem original_exterior_action_cutoff_commutator :

    letI := G.ambientCharts

    letI := G.ambientManifold

    letI := J.fiberBundle

    letI := J.vectorBundle

    letI := J.smoothBundle

    ∀ (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)

      (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

      (a b : ASDAdjoint.CovariantTensor E 1)

      (_hb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)

      (χ : ASDGeometry.Complement G → ℝ) (q : ASDGeometry.Complement G)

      (_hχ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) χ q)

      (X Y : TangentSpace (𝓡 4) q) (s : E.Fiber q),

      ASDLinearization.covariantAction E J g Aref Dref a (fun p => χ p • b p) q X Y s -

        ASDLinearization.covariantAction E J g Aref Dref a (fun p => χ p • b p) q Y X s =

      χ q • (ASDLinearization.covariantAction E J g Aref Dref a b q X Y s -

        ASDLinearization.covariantAction E J g Aref Dref a b q Y X s) +

      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (χ q))

        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) χ q X)) • ASDAdjoint.AdjointFiber.toEnd _ (b q ![Y]) s -

      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (χ q))

        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) χ q Y)) • ASDAdjoint.AdjointFiber.toEnd _ (b q ![X]) s := by

  let _ := G.ambientCharts

  let _ := G.ambientManifold

  let _ := J.fiberBundle

  let _ := J.vectorBundle

  let _ := J.smoothBundle

  intro g Aref Dref a b hb χ q hχ X Y s

  rw [original_covariant_action_cutoff_leibniz E J g Aref Dref a b hb χ q hχ X Y s,

    original_covariant_action_cutoff_leibniz E J g Aref Dref a b hb χ q hχ Y X s]

  simp only [smul_sub]

  abel



set_option backward.isDefEq.respectTransparency false in

/-- The actual negative-codifferential row evaluates its principal symbol on

the same dχ, using the original inverse metric Gram coefficients. -/

theorem original_negative_codifferential_cutoff_commutator :

    letI := G.ambientCharts

    letI := G.ambientManifold

    letI := J.fiberBundle

    letI := J.vectorBundle

    letI := J.smoothBundle

    ∀ (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)

      (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

      (a b : ASDAdjoint.CovariantTensor E 1)

      (_hb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)

      (χ : ASDGeometry.Complement G → ℝ) (q : ASDGeometry.Complement G)

      (_hχ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) χ q) (s : E.Fiber q),

      ASDLinearization.negativeCodifferentialAction E J g Aref Dref a

        (fun p => χ p • b p) q s =

      χ q • ASDLinearization.negativeCodifferentialAction E J g Aref Dref a b q s +

        ∑ i : Fin 4, ∑ j : Fin 4,

          (((CovariantSobolev.metricGram g q)⁻¹ i j) *

            (NormedSpace.fromTangentSpace (𝕜 := ℝ) (χ q))

              (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) χ q (CovariantSobolev.tangentFrame q i))) •

            ASDAdjoint.AdjointFiber.toEnd _ (b q ![CovariantSobolev.tangentFrame q j]) s := by

  let _ := G.ambientCharts

  let _ := G.ambientManifold

  let _ := J.fiberBundle

  let _ := J.vectorBundle

  let _ := J.smoothBundle

  intro g Aref Dref a b hb χ q hχ s

  simp only [ASDLinearization.negativeCodifferentialAction]

  simp_rw [original_covariant_action_cutoff_leibniz E J g Aref Dref a b hb χ q hχ]

  simp only [smul_add, smul_smul, Finset.sum_add_distrib, Finset.smul_sum]

  congr 1

  apply Finset.sum_congr rfl

  intro i hi

  apply Finset.sum_congr rfl

  intro j hj

  rw [mul_comm]



set_option backward.isDefEq.respectTransparency false in

/-- Additivity of the literal metric/orientation Hodge formula on this fiber. -/

theorem original_hodgeAt_add :

    letI := G.ambientCharts

    letI := G.ambientManifold

    ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G)

      (A B : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),

      ASDGeometry.hodgeAt G g q (A + B) =

        ASDGeometry.hodgeAt G g q A + ASDGeometry.hodgeAt G g q B := by

  let _ := G.ambientCharts

  let _ := G.ambientManifold

  intro g q A B

  apply ContinuousAlternatingMap.ext

  intro v

  simp only [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient,

    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.add_apply,

    ContinuousAlternatingMap.smulRight_apply, smul_add, Finset.sum_add_distrib]



set_option backward.isDefEq.respectTransparency false in

/-- Scalar linearity of the same original Hodge formula, including its actual

inverse Gram and orientation coefficient. -/

theorem original_hodgeAt_smul :

    letI := G.ambientCharts

    letI := G.ambientManifold

    ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) (c : ℝ)

      (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),

      ASDGeometry.hodgeAt G g q (c • A) = c • ASDGeometry.hodgeAt G g q A := by

  let _ := G.ambientCharts

  let _ := G.ambientManifold

  intro g q c A

  apply ContinuousAlternatingMap.ext

  intro v

  simp only [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient,

    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,

    ContinuousAlternatingMap.smulRight_apply, Finset.smul_sum, smul_smul]

  apply Finset.sum_congr rfl

  intro k hk

  apply Finset.sum_congr rfl

  intro i hi

  apply Finset.sum_congr rfl

  intro j hj

  congr 1

  ring



set_option backward.isDefEq.respectTransparency false in

/-- Project the actual exterior cutoff decomposition to the same self-dual

target. The projected commutator retains the same tensor C and dχ. -/

theorem original_selfDualPart_cutoff_sum :

    letI := G.ambientCharts

    letI := G.ambientManifold

    ∀ (g : ASDGeometry.Metric G) (χ : ASDGeometry.Complement G → ℝ)

      (F C : ASDClosedGraph.TwoForm E),

      ASDClosedGraph.selfDualPart E g (fun q => χ q • F q + C q) =

        fun q => χ q • ASDClosedGraph.selfDualPart E g F q +

          ASDClosedGraph.selfDualPart E g C q := by

  let _ := G.ambientCharts

  let _ := G.ambientManifold

  intro g χ F C

  funext q

  simp only [ASDClosedGraph.selfDualPart, original_hodgeAt_add,

    original_hodgeAt_smul, smul_add, smul_smul]

  all_goals module



end OriginalNativeCutoffLeibniz



run_cmd recordBoundary "ACTUAL_NATIVE_CUTOFF_LEIBNIZ_END"



section BoundedVectorValuedWedge

variable {T : Type u} {F : Type v}

  [NormedAddCommGroup T] [NormedSpace ℝ T]

  [NormedAddCommGroup F] [NormedSpace ℝ F]



def originalBilinearTensor (B : T →L[ℝ] T →L[ℝ] F) :

    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => T) F :=

  (((continuousMultilinearCurryFin1 ℝ T F).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp

    B).uncurryLeft



@[simp] theorem originalBilinearTensor_apply (B : T →L[ℝ] T →L[ℝ] F) (v : Fin 2 → T) :

    originalBilinearTensor B v = B (v 0) (v 1) := rfl



/-- The literal vector-valued wedge α∧β, rather than an assigned alternating

tensor. Its two evaluations are exactly the two native cutoff terms. -/

def originalCovectorWedge (α : T →L[ℝ] ℝ) (β : T →L[ℝ] F) :

    T [⋀^Fin 2]→L[ℝ] F :=

  ⟨originalBilinearTensor (α.smulRight β) - originalBilinearTensor (α.smulRight β).flip, by

    intro v i j hv hne

    have hv01 : v 0 = v 1 := by

      fin_cases i <;> fin_cases j <;> simp_all

    change α (v 0) • β (v 1) - α (v 1) • β (v 0) = 0

    rw [hv01, sub_self]⟩



@[simp] theorem originalCovectorWedge_apply (α : T →L[ℝ] ℝ) (β : T →L[ℝ] F)

    (v : Fin 2 → T) :

    originalCovectorWedge α β v = α (v 0) • β (v 1) - α (v 1) • β (v 0) := rfl



theorem originalCovectorWedge_norm_le (α : T →L[ℝ] ℝ) (β : T →L[ℝ] F) :

    ‖originalCovectorWedge α β‖ ≤ 2 * ‖α‖ * ‖β‖ := by

  apply ContinuousAlternatingMap.opNorm_le_bound _ (by positivity)

  intro v

  rw [originalCovectorWedge_apply]

  calc

    ‖α (v 0) • β (v 1) - α (v 1) • β (v 0)‖ ≤

        ‖α (v 0) • β (v 1)‖ + ‖α (v 1) • β (v 0)‖ := norm_sub_le _ _

    _ = ‖α (v 0)‖ * ‖β (v 1)‖ + ‖α (v 1)‖ * ‖β (v 0)‖ := by

      rw [norm_smul, norm_smul]

    _ ≤ (‖α‖ * ‖v 0‖) * (‖β‖ * ‖v 1‖) +

        (‖α‖ * ‖v 1‖) * (‖β‖ * ‖v 0‖) := by

      gcongr

      · exact α.le_opNorm _

      · exact β.le_opNorm _

      · exact α.le_opNorm _

      · exact β.le_opNorm _

    _ = (2 * ‖α‖ * ‖β‖) * ∏ i : Fin 2, ‖v i‖ := by

      rw [Fin.prod_univ_two]

      ring



end BoundedVectorValuedWedge



run_cmd recordBoundary "ACTUAL_BOUNDED_VECTOR_VALUED_CUTOFF_WEDGE_END"



section OriginalNativeExteriorSymbol

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}

  (E : ASDSectors.FramedSU2Bundle.{u} disk G)

attribute [local instance] nativeBaseNormed nativeBaseHermitian nativeBaseRealNormed

  nativeBaseScalarTower nativeBaseFinite nativeBaseComplete nativeAdjointNormed

  nativeAdjointInner nativeAdjointRealNormed

local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)



def originalScalarDifferential :

    letI := G.ambientCharts

    letI := G.ambientManifold

    ∀ (_χ : ASDGeometry.Complement G → ℝ) (q : ASDGeometry.Complement G),

      TangentSpace (𝓡 4) q →L[ℝ] ℝ := by

  letI := G.ambientCharts

  letI := G.ambientManifold

  intro χ q

  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (χ q)).toContinuousLinearMap.comp

    (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) χ q)



def originalCoordinateScalarDifferential :

    letI := G.ambientCharts

    letI := G.ambientManifold

    ∀ (_χ : ASDGeometry.Complement G → ℝ) (_q : ASDGeometry.Complement G),

      Model 4 →L[ℝ] ℝ := by

  letI := G.ambientCharts

  letI := G.ambientManifold

  intro χ q

  exact (originalScalarDifferential χ q).comp

    (CovariantSobolev.tangentCoordinates q).symm.toContinuousLinearMap



def originalCoordinateOneForm :

    letI := G.ambientCharts

    letI := G.ambientManifold

    ∀ (_b : ASDAdjoint.CovariantTensor E 1) (q : ASDGeometry.Complement G),

      ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) (ASDAdjoint.Fiber E q) := by

  letI := G.ambientCharts

  letI := G.ambientManifold

  intro b q

  exact (b q).compContinuousLinearMap

    (fun _ => (CovariantSobolev.tangentCoordinates q).symm.toContinuousLinearMap)



/-- Build the wedge in the genuine native coordinates, then transport it back

to the actual tangent space. No unprovided norm on the tangent bundle is chosen. -/

def originalExteriorCutoffSymbol :

    letI := G.ambientCharts

    letI := G.ambientManifold

    (ASDGeometry.Complement G → ℝ) → ASDAdjoint.CovariantTensor E 1 →

      ASDClosedGraph.TwoForm E := by

  letI := G.ambientCharts

  letI := G.ambientManifold

  intro χ b q

  exact (originalCovectorWedge (originalCoordinateScalarDifferential χ q)

    (continuousMultilinearCurryFin1 ℝ (Model 4) (ASDAdjoint.Fiber E q)

      (originalCoordinateOneForm E b q))).compContinuousLinearMap

        (CovariantSobolev.tangentCoordinates q).toContinuousLinearMap



set_option backward.isDefEq.respectTransparency false in

theorem originalExteriorCutoffSymbol_apply :

    letI := G.ambientCharts

    letI := G.ambientManifold

    ∀ (χ : ASDGeometry.Complement G → ℝ) (b : ASDAdjoint.CovariantTensor E 1)

      (q : ASDGeometry.Complement G) (X Y : TangentSpace (𝓡 4) q),

      originalExteriorCutoffSymbol E χ b q ![X, Y] =

        originalScalarDifferential χ q X • b q ![Y] -

          originalScalarDifferential χ q Y • b q ![X] := by

  let _ := G.ambientCharts

  let _ := G.ambientManifold

  intro χ b q X Y

  have honeform (Z : TangentSpace (𝓡 4) q) :

      continuousMultilinearCurryFin1 ℝ (Model 4) (ASDAdjoint.Fiber E q)

        (originalCoordinateOneForm E b q) ((CovariantSobolev.tangentCoordinates q) Z) =

          b q ![Z] := by

    rw [continuousMultilinearCurryFin1_apply]

    simp only [originalCoordinateOneForm, ContinuousMultilinearMap.compContinuousLinearMap_apply]

    congr 1

    funext i

    fin_cases i

    simp

  simp only [originalExteriorCutoffSymbol, ContinuousAlternatingMap.compContinuousLinearMap_apply,

    originalCovectorWedge_apply, Function.comp_apply, ContinuousLinearEquiv.coe_coe,

    Matrix.cons_val_zero, Matrix.cons_val_one,

    honeform, originalCoordinateScalarDifferential, ContinuousLinearMap.comp_apply,

    ContinuousLinearEquiv.symm_apply_apply]



set_option backward.isDefEq.respectTransparency false in

theorem originalExteriorCutoffSymbol_norm_le :

    letI := G.ambientCharts

    letI := G.ambientManifold

    ∀ (χ : ASDGeometry.Complement G → ℝ) (b : ASDAdjoint.CovariantTensor E 1)

      (q : ASDGeometry.Complement G),

      ‖(originalExteriorCutoffSymbol E χ b q).compContinuousLinearMap

          (CovariantSobolev.tangentCoordinates q).symm.toContinuousLinearMap‖ ≤

        2 * ‖originalCoordinateScalarDifferential χ q‖ * ‖originalCoordinateOneForm E b q‖ := by

  let _ := G.ambientCharts

  let _ := G.ambientManifold

  intro χ b q

  have hread : (originalExteriorCutoffSymbol E χ b q).compContinuousLinearMap

      (CovariantSobolev.tangentCoordinates q).symm.toContinuousLinearMap =

      originalCovectorWedge (originalCoordinateScalarDifferential χ q)

        (continuousMultilinearCurryFin1 ℝ (Model 4) (ASDAdjoint.Fiber E q)

          (originalCoordinateOneForm E b q)) := by

    apply ContinuousAlternatingMap.ext

    intro v

    simp only [originalExteriorCutoffSymbol,

      ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,

      ContinuousLinearEquiv.coe_coe,

      ContinuousLinearEquiv.apply_symm_apply]

  rw [hread]

  exact (originalCovectorWedge_norm_le (originalCoordinateScalarDifferential χ q)

    (continuousMultilinearCurryFin1 ℝ (Model 4) (ASDAdjoint.Fiber E q)

      (originalCoordinateOneForm E b q))).trans_eq

      (by rw [LinearIsometryEquiv.norm_map])



set_option backward.isDefEq.respectTransparency false in

/-- The same literal exterior derivative representation is preserved under

cutoff, with the constructed dχ∧b tensor as its exact error. -/

theorem original_exterior_representation_cutoff (J : ASDAdjoint.Geometry E) :

    letI := G.ambientCharts

    letI := G.ambientManifold

    letI := J.fiberBundle

    letI := J.vectorBundle

    letI := J.smoothBundle

    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)

      (Aref : ASDConfiguration.SmoothSU2Connection E)

      (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

      (a b : ASDAdjoint.CovariantTensor E 1)

      (_hb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)

      (χ : ASDGeometry.Complement G → ℝ)

      (_hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ) (F : ASDClosedGraph.TwoForm E),

      ASDLinearization.ExteriorDerivativeRepresents E J g μ Aref Dref a b F →

      ASDLinearization.ExteriorDerivativeRepresents E J g μ Aref Dref a

        (fun q => χ q • b q)

        (fun q => χ q • F q + originalExteriorCutoffSymbol E χ b q) := by

  let _ := G.ambientCharts

  let _ := G.ambientManifold

  let _ := J.fiberBundle

  let _ := J.vectorBundle

  let _ := J.smoothBundle

  intro g μ Aref Dref a b hb χ hχ F hF

  have hdiff : MDifferentiable (𝓡 4) 𝓘(ℝ, ℝ) χ :=

    hχ.mdifferentiable (by simp)

  unfold ASDLinearization.ExteriorDerivativeRepresents at hF ⊢

  filter_upwards [hF] with q hFq

  intro X Y s

  have haction := original_exterior_action_cutoff_commutator E J g Aref Dref a b hb

    χ q (hdiff q) X Y s

  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply]

  rw [originalExteriorCutoffSymbol_apply]

  change (ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)

    (χ q • F q ![X, Y] +

      (originalScalarDifferential χ q X • b q ![Y] -

        originalScalarDifferential χ q Y • b q ![X]))) s = _

  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply]

  change χ q • ASDAdjoint.AdjointFiber.toEnd _ (F q ![X, Y]) s +

      (originalScalarDifferential χ q X • ASDAdjoint.AdjointFiber.toEnd _ (b q ![Y]) s -

        originalScalarDifferential χ q Y • ASDAdjoint.AdjointFiber.toEnd _ (b q ![X]) s) = _

  rw [hFq X Y s, haction]

  simp only [originalScalarDifferential, ContinuousLinearMap.comp_apply,

    ContinuousLinearEquiv.coe_coe]

  abel



run_cmd do

  let e ← IO.getStderr

  e.putStrLn "AGY31_R5_NATIVE_SCALAR_BEGIN_NOT_PASS"

  e.flush



/-- The scalar cutoff error uses the very same inverse metric Gram as the

original negative codifferential. -/

def originalCodifferentialCutoffSymbol :

    letI := G.ambientCharts

    letI := G.ambientManifold

    ASDGeometry.Metric G → (ASDGeometry.Complement G → ℝ) →

      ASDAdjoint.CovariantTensor E 1 → ASDAdjoint.CovariantTensor E 0 := by

  letI := G.ambientCharts

  letI := G.ambientManifold

  intro g χ b q

  exact ContinuousMultilinearMap.constOfIsEmpty ℝ _

    (∑ i : Fin 4, ∑ j : Fin 4,

      (((CovariantSobolev.metricGram g q)⁻¹ i j) *

        originalScalarDifferential χ q (CovariantSobolev.tangentFrame q i)) •

          b q ![CovariantSobolev.tangentFrame q j])



set_option backward.isDefEq.respectTransparency false in

theorem originalCodifferentialCutoffSymbol_toEnd :

    letI := G.ambientCharts

    letI := G.ambientManifold

    ∀ (g : ASDGeometry.Metric G) (χ : ASDGeometry.Complement G → ℝ)

      (b : ASDAdjoint.CovariantTensor E 1) (q : ASDGeometry.Complement G) (s : E.Fiber q),

      ASDAdjoint.AdjointFiber.toEnd _

        (originalCodifferentialCutoffSymbol E g χ b q (fun i => Fin.elim0 i)) s =

      ∑ i : Fin 4, ∑ j : Fin 4,

        (((CovariantSobolev.metricGram g q)⁻¹ i j) *

          originalScalarDifferential χ q (CovariantSobolev.tangentFrame q i)) •

            ASDAdjoint.AdjointFiber.toEnd _ (b q ![CovariantSobolev.tangentFrame q j]) s := by

  let _ := G.ambientCharts

  let _ := G.ambientManifold

  intro g χ b q s

  change (ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)

    (∑ i : Fin 4, ∑ j : Fin 4,

      (((CovariantSobolev.metricGram g q)⁻¹ i j) *

        originalScalarDifferential χ q (CovariantSobolev.tangentFrame q i)) •

          b q ![CovariantSobolev.tangentFrame q j])) s = _

  (simp only [map_sum, map_smul, sum_apply, smul_apply]; rfl)



run_cmd do

  let e ← IO.getStderr

  e.putStrLn "AGY31_R5_NATIVE_SCALAR_TO_END_NOT_PASS"

  e.flush



set_option maxHeartbeats 20000 in

theorem originalCodifferentialCutoffSymbol_norm_le :

    letI := G.ambientCharts

    letI := G.ambientManifold

    ∀ (g : ASDGeometry.Metric G) (χ : ASDGeometry.Complement G → ℝ)

      (b : ASDAdjoint.CovariantTensor E 1) (q : ASDGeometry.Complement G),

      ‖(originalCodifferentialCutoffSymbol E g χ b q (fun i => Fin.elim0 i) :

          ASDAdjoint.Fiber E q)‖ ≤

        ∑ i : Fin 4, ∑ j : Fin 4,

          |((CovariantSobolev.metricGram g q)⁻¹ i j) *

            originalScalarDifferential χ q (CovariantSobolev.tangentFrame q i)| *

              ‖(b q ![CovariantSobolev.tangentFrame q j] : ASDAdjoint.Fiber E q)‖ := by

  let _ := G.ambientCharts

  let _ := G.ambientManifold

  intro g χ b q

  simp only [originalCodifferentialCutoffSymbol,

    ContinuousMultilinearMap.constOfIsEmpty_apply]

  calc

    _ ≤ ∑ i : Fin 4, ‖∑ j : Fin 4,

        (((CovariantSobolev.metricGram g q)⁻¹ i j) *

          originalScalarDifferential χ q (CovariantSobolev.tangentFrame q i)) •

            b q ![CovariantSobolev.tangentFrame q j]‖ := norm_sum_le _ _

    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4,

        ‖(((CovariantSobolev.metricGram g q)⁻¹ i j) *

          originalScalarDifferential χ q (CovariantSobolev.tangentFrame q i)) •

            b q ![CovariantSobolev.tangentFrame q j]‖ :=

      Finset.sum_le_sum fun i _ => norm_sum_le _ _

    _ = _ := by simp only [norm_smul, Real.norm_eq_abs]



run_cmd do

  let e ← IO.getStderr

  e.putStrLn "AGY31_R5_NATIVE_SCALAR_BOUND_NOT_PASS"

  e.flush



set_option maxHeartbeats 400000 in

set_option backward.isDefEq.respectTransparency false in

/-- The literal weak scalar output is transported to chi*r0 plus the

constructed scalar symbol; no target-completion membership is assumed here. -/

theorem original_codifferential_representation_cutoff (J : ASDAdjoint.Geometry E) :

    letI := G.ambientCharts

    letI := G.ambientManifold

    letI := J.fiberBundle

    letI := J.vectorBundle

    letI := J.smoothBundle

    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)

      (Aref : ASDConfiguration.SmoothSU2Connection E)

      (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

      (a b : ASDAdjoint.CovariantTensor E 1)

      (_hb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)

      (χ : ASDGeometry.Complement G → ℝ)

      (_hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ) (r0 : ASDAdjoint.CovariantTensor E 0),

      (∀ᵐ q ∂μ, ∀ s : E.Fiber q,

        ASDAdjoint.AdjointFiber.toEnd _ (r0 q (fun i => Fin.elim0 i)) s =

          ASDLinearization.negativeCodifferentialAction E J g Aref Dref a b q s) →

      ∀ᵐ q ∂μ, ∀ s : E.Fiber q,

        ASDAdjoint.AdjointFiber.toEnd _

          ((χ q • r0 q + originalCodifferentialCutoffSymbol E g χ b q)

            (fun i => Fin.elim0 i)) s =

          ASDLinearization.negativeCodifferentialAction E J g Aref Dref a

            (fun p => χ p • b p) q s := by

  let _ := G.ambientCharts

  let _ := G.ambientManifold

  let _ := J.fiberBundle

  let _ := J.vectorBundle

  let _ := J.smoothBundle

  intro g μ Aref Dref a b hb χ hχ r0 hr0

  have hdiff : MDifferentiable (𝓡 4) 𝓘(ℝ, ℝ) χ := hχ.mdifferentiable (by simp)

  filter_upwards [hr0] with q hq

  intro s

  change (ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)

    (χ q • r0 q (fun i => Fin.elim0 i) +

      originalCodifferentialCutoffSymbol E g χ b q (fun i => Fin.elim0 i))) s = _

  simp only [map_add, map_smul, add_apply, smul_apply]

  change χ q • ASDAdjoint.AdjointFiber.toEnd _ (r0 q (fun i => Fin.elim0 i)) s +

    ASDAdjoint.AdjointFiber.toEnd _

      (originalCodifferentialCutoffSymbol E g χ b q (fun i => Fin.elim0 i)) s = _

  rw [hq s, originalCodifferentialCutoffSymbol_toEnd]

  exact (original_negative_codifferential_cutoff_commutator E J g Aref Dref a b hb

    χ q (hdiff q) s).symm



run_cmd do

  let e ← IO.getStderr

  e.putStrLn "AGY31_R5_NATIVE_SCALAR_WEAK_OUTPUT_NOT_PASS"

  e.flush



set_option maxHeartbeats 200000 in

set_option backward.isDefEq.respectTransparency false in

/-- All three original physical equations use the same cutoff and the two

constructed symbols. Completion membership remains a separate obligation. -/

theorem original_physical_asd_cutoff_outputs (J : ASDAdjoint.Geometry E) :

    letI := G.ambientCharts

    letI := G.ambientManifold

    letI := J.fiberBundle

    letI := J.vectorBundle

    letI := J.smoothBundle

    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)

      (Aref : ASDConfiguration.SmoothSU2Connection E)

      (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

      (a b : ASDAdjoint.CovariantTensor E 1)

      (_hb : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)

      (χ : ASDGeometry.Complement G → ℝ)

      (_hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ)

      (F : ASDClosedGraph.TwoForm E)

      (r0 : ASDAdjoint.CovariantTensor E 0) (r2 : ASDAdjoint.CovariantTensor E 2),

      ASDLinearization.ExteriorDerivativeRepresents E J g μ Aref Dref a b F →

      (∀ᵐ q ∂μ, ∀ s : E.Fiber q,

        ASDAdjoint.AdjointFiber.toEnd _ (r0 q (fun i => Fin.elim0 i)) s =

          ASDLinearization.negativeCodifferentialAction E J g Aref Dref a b q s) →

      (∀ᵐ q ∂μ, r2 q = (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap) →

      ASDLinearization.ExteriorDerivativeRepresents E J g μ Aref Dref a

        (fun q => χ q • b q) (fun q => χ q • F q + originalExteriorCutoffSymbol E χ b q) ∧

      (∀ᵐ q ∂μ, ∀ s : E.Fiber q,

        ASDAdjoint.AdjointFiber.toEnd _

          ((χ q • r0 q + originalCodifferentialCutoffSymbol E g χ b q)

            (fun i => Fin.elim0 i)) s =

          ASDLinearization.negativeCodifferentialAction E J g Aref Dref a

            (fun p => χ p • b p) q s) ∧

      (∀ᵐ q ∂μ,

        χ q • r2 q +

            (ASDClosedGraph.selfDualPart E g (originalExteriorCutoffSymbol E χ b) q).toContinuousMultilinearMap =

          (ASDClosedGraph.selfDualPart E g

            (fun p => χ p • F p + originalExteriorCutoffSymbol E χ b p) q).toContinuousMultilinearMap) := by

  let _ := G.ambientCharts

  let _ := G.ambientManifold

  let _ := J.fiberBundle

  let _ := J.vectorBundle

  let _ := J.smoothBundle

  intro g μ Aref Dref a b hb χ hχ F r0 r2 hF hr0 hr2

  refine ⟨original_exterior_representation_cutoff E J g μ Aref Dref a b hb χ hχ F hF,

    original_codifferential_representation_cutoff E J g μ Aref Dref a b hb χ hχ r0 hr0, ?_⟩

  filter_upwards [hr2] with q hq

  rw [hq]

  have hsd := congrFun (original_selfDualPart_cutoff_sum E g χ F

    (originalExteriorCutoffSymbol E χ b)) q

  apply ContinuousMultilinearMap.ext

  intro v

  exact (congrArg (fun A => A v) hsd).symm



end OriginalNativeExteriorSymbol



run_cmd recordBoundary "ACTUAL_ORIGINAL_EXTERIOR_CUTOFF_SYMBOL_END"



section ActualNormalCoverBound

open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone



theorem unit_complex_power_norm_sub_le (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)

    (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * ‖a - b‖ := by

  induction n with

  | zero => simp

  | succ n ih =>

    calc

      ‖a ^ (n + 1) - b ^ (n + 1)‖ =

          ‖a ^ n * (a - b) + (a ^ n - b ^ n) * b‖ := by congr 1; ring

      _ ≤ ‖a ^ n * (a - b)‖ + ‖(a ^ n - b ^ n) * b‖ := norm_add_le _ _

      _ = ‖a - b‖ + ‖a ^ n - b ^ n‖ := by

        simp only [norm_mul, norm_pow, ha, hb, one_pow, one_mul, mul_one]

      _ ≤ ((n + 1 : ℕ) : ℝ) * ‖a - b‖ := by

        rw [Nat.cast_add, Nat.cast_one]

        linarith



/-- The singular normalization is controlled after multiplying by the

original radius. This estimate does not assert smoothness at the origin. -/

theorem actual_rescaled_radial_unit_norm_sub_le (x y : Model 2) (hy : y ≠ 0) :

    ‖x‖ * ‖radialUnit x - radialUnit y‖ ≤ 2 * ‖x - y‖ := by

  have hcancel (z : Model 2) : ‖z‖ • radialUnit z = z := by

    by_cases hz : z = 0

    · simp [hz, radialUnit]

    · rw [radialUnit, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]

  have hdecomp : ‖x‖ • (radialUnit x - radialUnit y) =

      x - y + (‖y‖ - ‖x‖) • radialUnit y := by

    rw [smul_sub, hcancel x, sub_smul, hcancel y]

    abel

  have hreverse : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by

    simpa only [norm_sub_rev y x] using abs_norm_sub_norm_le y x

  calc

    ‖x‖ * ‖radialUnit x - radialUnit y‖ =

        ‖‖x‖ • (radialUnit x - radialUnit y)‖ := by

      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x)]

    _ = ‖x - y + (‖y‖ - ‖x‖) • radialUnit y‖ := congrArg norm hdecomp

    _ ≤ ‖x - y‖ + ‖(‖y‖ - ‖x‖) • radialUnit y‖ := norm_add_le _ _

    _ = ‖x - y‖ + |‖y‖ - ‖x‖| := by

      rw [norm_smul, Real.norm_eq_abs, radialUnit_norm hy, mul_one]

    _ ≤ 2 * ‖x - y‖ := by linarith



set_option maxHeartbeats 200000 in

/-- A global bound for the literal radius-preserving integer angle cover,

including points on the axis. -/

theorem actual_normal_cover_norm_sub_le (n : ℕ) (x y : Model 2) :

    ‖coverMap n x - coverMap n y‖ ≤ (1 + 2 * (n : ℝ)) * ‖x - y‖ := by

  have hzero : coverMap n (0 : Model 2) = 0 := by simp [coverMap]

  by_cases hx : x = 0

  · subst x

    rw [hzero, zero_sub, norm_neg, coverMap_norm, zero_sub, norm_neg]

    nlinarith [Nat.cast_nonneg (α := ℝ) n, norm_nonneg y]

  by_cases hy : y = 0

  · subst y

    rw [hzero, sub_zero, coverMap_norm, sub_zero]

    nlinarith [Nat.cast_nonneg (α := ℝ) n, norm_nonneg x]

  let C := Complex.orthonormalBasisOneI.repr

  let U : Model 2 → ℂ := fun z => C.symm (radialUnit z)

  have hUx : ‖U x‖ = 1 := by

    dsimp only [U]

    rw [C.symm.norm_map, radialUnit_norm hx]

  have hUy : ‖U y‖ = 1 := by

    dsimp only [U]

    rw [C.symm.norm_map, radialUnit_norm hy]

  have hB : ‖C ((U y) ^ n)‖ = 1 := by rw [C.norm_map, norm_pow, hUy, one_pow]

  have hbase : ‖U x - U y‖ = ‖radialUnit x - radialUnit y‖ := by

    dsimp only [U]

    rw [← C.symm.map_sub, C.symm.norm_map]

  have hpower := unit_complex_power_norm_sub_le (U x) (U y) hUx hUy n

  have hradius := actual_rescaled_radial_unit_norm_sub_le x y hy

  rw [← hbase] at hradius

  have hreverse : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := by

    exact abs_norm_sub_norm_le x y

  change ‖‖x‖ • C ((U x) ^ n) - ‖y‖ • C ((U y) ^ n)‖ ≤ _

  calc

    _ = ‖‖x‖ • (C ((U x) ^ n) - C ((U y) ^ n)) +

        (‖x‖ - ‖y‖) • C ((U y) ^ n)‖ := by congr 1; module

    _ ≤ ‖‖x‖ • (C ((U x) ^ n) - C ((U y) ^ n))‖ +

        ‖(‖x‖ - ‖y‖) • C ((U y) ^ n)‖ := norm_add_le _ _

    _ = ‖x‖ * ‖(U x) ^ n - (U y) ^ n‖ + |‖x‖ - ‖y‖| := by

      rw [norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg x),

        Real.norm_eq_abs, hB, mul_one, ← C.map_sub, C.norm_map]

    _ ≤ ‖x‖ * ((n : ℝ) * ‖U x - U y‖) + |‖x‖ - ‖y‖| :=

      _root_.add_le_add (mul_le_mul_of_nonneg_left hpower (norm_nonneg x)) le_rfl

    _ ≤ (1 + 2 * (n : ℝ)) * ‖x - y‖ := by

      have hn := mul_le_mul_of_nonneg_left hradius (Nat.cast_nonneg (α := ℝ) n)

      nlinarith



theorem actual_normal_cover_lipschitz (n : ℕ) :

    LipschitzWith (1 + 2 * (n : NNReal)) (coverMap n) := by

  apply LipschitzWith.of_dist_le_mul

  intro x y

  change ‖coverMap n x - coverMap n y‖ ≤ (1 + 2 * (n : ℝ)) * ‖x - y‖

  exact actual_normal_cover_norm_sub_le n x y



theorem actual_normal_cover_fderiv_norm_le (n : ℕ) (z : Model 2) :

    ‖fderiv ℝ (coverMap n) z‖ ≤ 1 + 2 * (n : ℝ) := by

  exact norm_fderiv_le_of_lipschitz ℝ (actual_normal_cover_lipschitz n)



/-- The actual four-dimensional uniformizing coordinate map has a fixed

global Lipschitz bound. No smoothness at its singular plane is asserted. -/

theorem actual_normal_uniformizing_coordinates_lipschitz (n : ℕ) :

    LipschitzWith

      (‖ASDGeometry.tangentialProjection‖₊ + ‖ASDGeometry.normalInclusion‖₊ *

        ((1 + 2 * (n : NNReal)) * ‖ASDGeometry.normalProjection‖₊))

      (ASDGeometry.normalUniformizingCoordinates n) := by

  exact ASDGeometry.tangentialProjection.lipschitzWith.add

    (ASDGeometry.normalInclusion.lipschitzWith.comp

      ((actual_normal_cover_lipschitz n).comp ASDGeometry.normalProjection.lipschitzWith))



/-- Compact smooth coordinate cutoffs pull back to globally Lipschitz

functions on the actual full uniformizing source and remain smooth off-axis. -/

theorem actual_coordinate_cutoff_pullback_has_bounded_derivative (n : ℕ)

    (f : Model 4 → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :

    ∃ C : NNReal,

      LipschitzWith C (fun z => f (ASDGeometry.normalUniformizingCoordinates n z)) ∧

      (∀ z : Model 4, ASDGeometry.normalProjection z ≠ 0 →

        ContDiffAt ℝ ∞ (fun y => f (ASDGeometry.normalUniformizingCoordinates n y)) z) ∧

      ∀ z : Model 4,

        ‖fderiv ℝ (fun y => f (ASDGeometry.normalUniformizingCoordinates n y)) z‖ ≤ (C : ℝ) := by

  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by simp)

  have hcomp := hK.comp (actual_normal_uniformizing_coordinates_lipschitz n)

  refine ⟨_, hcomp, ?_, ?_⟩

  · intro z hz

    exact hf.contDiffAt.comp z (ASDGeometry.normalUniformizingCoordinates_contDiffAt n hz)

  · intro z

    exact norm_fderiv_le_of_lipschitz ℝ hcomp



theorem actual_normal_uniformizing_coordinates_norm (n : ℕ) (z : Model 4) :

    ‖ASDGeometry.normalUniformizingCoordinates n z‖ = ‖z‖ := by

  let u := coverMap n (ASDGeometry.normalProjection z)

  have hproj : ASDGeometry.normalProjection z = WithLp.toLp 2 ![z 2, z 3] := by

    ext i

    fin_cases i <;> simp [ASDGeometry.normalProjection, ContinuousLinearMap.smulRight_apply,

      EuclideanSpace.inner_single_left]

  have hcoord : ASDGeometry.normalUniformizingCoordinates n z =

      WithLp.toLp 2 ![z 0, z 1, u 0, u 1] := by

    ext i

    fin_cases i <;>

      simp [ASDGeometry.normalUniformizingCoordinates, ASDGeometry.tangentialProjection,

        ASDGeometry.normalInclusion, ContinuousLinearMap.smulRight_apply,

        EuclideanSpace.inner_single_left, u]

  have hnormal : (u 0) ^ 2 + (u 1) ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by

    have h := congrArg (fun r : ℝ => r ^ 2)

      (coverMap_norm n (ASDGeometry.normalProjection z))

    change ‖u‖ ^ 2 = ‖ASDGeometry.normalProjection z‖ ^ 2 at h

    rw [hproj] at h

    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] using h

  have hsquared : ‖ASDGeometry.normalUniformizingCoordinates n z‖ ^ 2 = ‖z‖ ^ 2 := by

    rw [hcoord]

    simp only [EuclideanSpace.real_norm_sq_eq]

    simpa [Fin.sum_univ_succ, add_assoc] using hnormal

  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsquared



/-- Properness is proved for the original map from norm preservation; no

injective coordinate inverse is assigned to the branched cover. -/

theorem actual_normal_uniformizing_coordinates_preimage_isCompact (n : ℕ)

    (K : Set (Model 4)) (hK : IsCompact K) :

    IsCompact (ASDGeometry.normalUniformizingCoordinates n ⁻¹' K) := by

  have hclosed := hK.isClosed.preimage

    (ASDGeometry.normalUniformizingCoordinates_continuous n)

  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Model 4)

  apply (isCompact_closedBall (0 : Model 4) R).of_isClosed_subset hclosed

  intro z hz

  have h := hR hz

  simpa only [Metric.mem_closedBall, dist_zero_right,

    actual_normal_uniformizing_coordinates_norm] using h



theorem actual_coordinate_cutoff_pullback_has_compact_support (n : ℕ)

    (f : Model 4 → ℝ) (hc : HasCompactSupport f) :

    HasCompactSupport (fun z => f (ASDGeometry.normalUniformizingCoordinates n z)) := by

  apply (actual_normal_uniformizing_coordinates_preimage_isCompact n (tsupport f) hc).of_isClosed_subset

    (isClosed_tsupport _)

  apply closure_minimal ?_ ((isClosed_tsupport f).preimage

    (ASDGeometry.normalUniformizingCoordinates_continuous n))

  intro z hz

  exact subset_closure hz



/-- Actual L2 and Linfinity data for the cutoff and its pointwise Frechet

derivative on the full cover. Weak-derivative identification is separate. -/

theorem actual_coordinate_cutoff_pullback_is_memLp_with_bounded_derivative (n : ℕ)

    (f : Model 4 → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :

    let c := fun z => f (ASDGeometry.normalUniformizingCoordinates n z)

    ∃ C : NNReal, LipschitzWith C c ∧ HasCompactSupport c ∧

      MemLp c 2 (volume : Measure (Model 4)) ∧

      MemLp c ⊤ (volume : Measure (Model 4)) ∧

      MemLp (fderiv ℝ c) 2 (volume : Measure (Model 4)) ∧

      MemLp (fderiv ℝ c) ⊤ (volume : Measure (Model 4)) := by

  dsimp only

  obtain ⟨C, hLip, _, hbound⟩ :=

    actual_coordinate_cutoff_pullback_has_bounded_derivative n f hf hc

  have hcs := actual_coordinate_cutoff_pullback_has_compact_support n f hc

  have hmeas : AEStronglyMeasurable

      (fderiv ℝ (fun z => f (ASDGeometry.normalUniformizingCoordinates n z)))

      (volume : Measure (Model 4)) := (measurable_fderiv ℝ _).aestronglyMeasurable

  refine ⟨C, hLip, hcs, hLip.continuous.memLp_of_hasCompactSupport hcs,

    hLip.continuous.memLp_of_hasCompactSupport hcs, ?_, ?_⟩

  · exact (hcs.fderiv ℝ).memLp_of_bound hmeas (C : ℝ) (Eventually.of_forall hbound)

  · exact memLp_top_of_bound hmeas (C : ℝ) (Eventually.of_forall hbound)



end ActualNormalCoverBound



run_cmd recordBoundary "ACTUAL_NORMAL_COVER_LIPSCHITZ_BOUND_END"



section ActualFullCoverSplit



def actualTangentialCoordinateProjection : Model 4 →L[ℝ] Model 2 :=

  (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ 0)).smulRight

      (EuclideanSpace.basisFun (Fin 2) ℝ 0) +

    (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ 1)).smulRight

      (EuclideanSpace.basisFun (Fin 2) ℝ 1)



theorem actual_tangential_coordinate_projection_coordinates (z : Model 4) :

    actualTangentialCoordinateProjection z = WithLp.toLp 2 ![z 0, z 1] := by

  ext i

  fin_cases i <;> simp [actualTangentialCoordinateProjection,

    ContinuousLinearMap.smulRight_apply, EuclideanSpace.inner_single_left]



theorem actual_normal_projection_coordinates (z : Model 4) :

    ASDGeometry.normalProjection z = WithLp.toLp 2 ![z 2, z 3] := by

  ext i

  fin_cases i <;> simp [ASDGeometry.normalProjection,

    ContinuousLinearMap.smulRight_apply, EuclideanSpace.inner_single_left]



/-- The splitting is formed from the literal tangent and normal coordinates

of the original uniformizing source. -/

def actualFullCoverSplitMap : Model 4 →L[ℝ] WithLp 2 (Model 2 × ℂ) :=

  (WithLp.prodContinuousLinearEquiv 2 ℝ (Model 2) ℂ).symm.toContinuousLinearMap.comp

    (actualTangentialCoordinateProjection.prod

      (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearMap.comp ASDGeometry.normalProjection))



theorem actual_full_cover_split_map_apply (z : Model 4) :

    actualFullCoverSplitMap z = WithLp.toLp 2

      (WithLp.toLp 2 ![z 0, z 1],

        Complex.orthonormalBasisOneI.repr.symm (ASDGeometry.normalProjection z)) := by

  change WithLp.toLp 2 (actualTangentialCoordinateProjection z,

    Complex.orthonormalBasisOneI.repr.symm (ASDGeometry.normalProjection z)) = _

  rw [actual_tangential_coordinate_projection_coordinates]



theorem actual_full_cover_split_map_norm (z : Model 4) : ‖actualFullCoverSplitMap z‖ = ‖z‖ := by

  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp

  rw [actual_full_cover_split_map_apply, WithLp.prod_norm_sq_eq_of_L2]

  change ‖(WithLp.toLp 2 ![z 0, z 1] : Model 2)‖ ^ 2 +

    ‖Complex.orthonormalBasisOneI.repr.symm (ASDGeometry.normalProjection z)‖ ^ 2 = ‖z‖ ^ 2

  rw [Complex.orthonormalBasisOneI.repr.symm.norm_map, actual_normal_projection_coordinates]

  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, add_assoc]



theorem actual_full_cover_split_map_surjective : Function.Surjective actualFullCoverSplitMap := by

  intro w

  let C := Complex.orthonormalBasisOneI.repr

  let t := (WithLp.ofLp w).1

  let a := C (WithLp.ofLp w).2

  refine ⟨WithLp.toLp 2 ![t 0, t 1, a 0, a 1], ?_⟩

  rw [actual_full_cover_split_map_apply, actual_normal_projection_coordinates]

  change WithLp.toLp 2

    (WithLp.toLp 2 ![t 0, t 1], C.symm (WithLp.toLp 2 ![a 0, a 1])) = w

  have ht : (WithLp.toLp 2 ![t 0, t 1] : Model 2) = t := by

    ext i

    fin_cases i <;> rfl

  have ha : (WithLp.toLp 2 ![a 0, a 1] : Model 2) = a := by

    ext i

    fin_cases i <;> rfl

  rw [ht, ha]

  simp only [a, C.symm_apply_apply]

  rfl



def actualFullCoverSplit : Model 4 ≃ₗᵢ[ℝ] WithLp 2 (Model 2 × ℂ) :=

  LinearIsometryEquiv.ofSurjective

    { toLinearMap := actualFullCoverSplitMap.toLinearMap

      norm_map' := actual_full_cover_split_map_norm }

    actual_full_cover_split_map_surjective



theorem actual_full_cover_split_normal (z : Model 4) :

    (WithLp.ofLp (actualFullCoverSplit z)).2 =

      Complex.orthonormalBasisOneI.repr.symm (ASDGeometry.normalProjection z) := by

  change (WithLp.ofLp (actualFullCoverSplitMap z)).2 = _

  rw [actual_full_cover_split_map_apply]



theorem actual_full_cover_split_normal_zero_iff (z : Model 4) :

    (WithLp.ofLp (actualFullCoverSplit z)).2 = 0 ↔ ASDGeometry.normalProjection z = 0 := by

  rw [actual_full_cover_split_normal]

  constructor

  · intro h

    apply Complex.orthonormalBasisOneI.repr.symm.injective

    simpa only [map_zero] using h

  · intro h

    simp only [h, map_zero]



end ActualFullCoverSplit



run_cmd recordBoundary "ACTUAL_FULL_COVER_ORTHOGONAL_SPLIT_END"



section ActualSmoothCoverCoframe



theorem actual_base_coordinates_eq (z : Model 4) :

    ASDGeometry.baseCoordinates z = actualTangentialCoordinateProjection z := by

  rw [actual_tangential_coordinate_projection_coordinates]

  ext i

  fin_cases i <;> simp [ASDGeometry.baseCoordinates]



theorem actual_tangential_normal_inclusion_zero (w : Model 2) :

    actualTangentialCoordinateProjection (ASDGeometry.normalInclusion w) = 0 := by

  ext i

  fin_cases i <;> simp [actualTangentialCoordinateProjection,

    ASDGeometry.normalInclusion, ContinuousLinearMap.smulRight_apply,

    EuclideanSpace.inner_single_left]



/-- The literal positive quarter turn in the original two normal coordinates. -/

def actualNormalQuarterTurn : Model 2 →L[ℝ] Model 2 :=

  (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)).smulRight

      (EuclideanSpace.basisFun (Fin 2) ℝ 1) -

    (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 1)).smulRight

      (EuclideanSpace.basisFun (Fin 2) ℝ 0)



theorem actual_normal_quarter_turn_coordinates (w : Model 2) :

    actualNormalQuarterTurn w = WithLp.toLp 2 ![-w 1, w 0] := by

  ext i

  fin_cases i <;> simp [actualNormalQuarterTurn,

    ContinuousLinearMap.smulRight_apply, EuclideanSpace.inner_single_left]



/-- The shear in the original cone connection coframe. There is no division by

the normal radius, so it remains an honest linear operator at the axis. -/

def actualNormalConnectionShear (n : ℕ)

    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) : Model 4 →L[ℝ] Model 4 :=

  (((1 / (n : ℝ)) • a (actualTangentialCoordinateProjection z)).comp

    actualTangentialCoordinateProjection).smulRight

      (ASDGeometry.normalInclusion (actualNormalQuarterTurn (ASDGeometry.normalProjection z)))



theorem actual_normal_connection_shear_apply (n : ℕ)

    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u : Model 4) :

    actualNormalConnectionShear n a z u =

      ((1 / (n : ℝ)) * a (actualTangentialCoordinateProjection z)

        (actualTangentialCoordinateProjection u)) •

          ASDGeometry.normalInclusion (actualNormalQuarterTurn (ASDGeometry.normalProjection z)) := rfl



theorem actual_normal_connection_shear_tangential_zero (n : ℕ)

    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u : Model 4) :

    actualTangentialCoordinateProjection (actualNormalConnectionShear n a z u) = 0 := by

  rw [actual_normal_connection_shear_apply, map_smul,

    actual_tangential_normal_inclusion_zero, smul_zero]



theorem actual_normal_connection_shear_square_zero (n : ℕ)

    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u : Model 4) :

    actualNormalConnectionShear n a z (actualNormalConnectionShear n a z u) = 0 := by

  rw [actual_normal_connection_shear_apply, actual_normal_connection_shear_tangential_zero,

    map_zero, mul_zero, zero_smul]



/-- The actual smooth-cover cone coframe and its explicit inverse. This is a

shear in the same fixed tangent/normal splitting, without an axis singularity. -/

def actualNormalCoverCoframe (n : ℕ) (a : Model 2 → Model 2 →L[ℝ] ℝ)

    (z : Model 4) : Model 4 ≃L[ℝ] Model 4 where

  toLinearEquiv := {

    toLinearMap := (ContinuousLinearMap.id ℝ (Model 4) + actualNormalConnectionShear n a z).toLinearMap

    invFun := fun u => u - actualNormalConnectionShear n a z u

    left_inv := by

      intro u

      change (u + actualNormalConnectionShear n a z u) -

        actualNormalConnectionShear n a z (u + actualNormalConnectionShear n a z u) = u

      rw [map_add, actual_normal_connection_shear_square_zero, add_zero]

      abel

    right_inv := by

      intro u

      change (u - actualNormalConnectionShear n a z u) +

        actualNormalConnectionShear n a z (u - actualNormalConnectionShear n a z u) = u

      rw [map_sub, actual_normal_connection_shear_square_zero, sub_zero]

      abel }

  continuous_toFun := (ContinuousLinearMap.id ℝ (Model 4) + actualNormalConnectionShear n a z).continuous

  continuous_invFun := (ContinuousLinearMap.id ℝ (Model 4) - actualNormalConnectionShear n a z).continuous



theorem actual_normal_cover_coframe_apply (n : ℕ)

    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u : Model 4) :

    actualNormalCoverCoframe n a z u = u + actualNormalConnectionShear n a z u := rfl



theorem actual_normal_cover_coframe_symm_apply (n : ℕ)

    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u : Model 4) :

    (actualNormalCoverCoframe n a z).symm u = u - actualNormalConnectionShear n a z u := rfl



theorem actual_normal_cover_coframe_smooth (n : ℕ)

    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a) :

    ContDiff ℝ ∞ (fun z => (actualNormalCoverCoframe n a z).toContinuousLinearMap) ∧

    ContDiff ℝ ∞ (fun z => (actualNormalCoverCoframe n a z).symm.toContinuousLinearMap) := by

  have hS : ContDiff ℝ ∞ (actualNormalConnectionShear n a) :=

    (((ha.comp actualTangentialCoordinateProjection.contDiff).const_smul (1 / (n : ℝ))).clm_comp

      contDiff_const).smulRight

        (ASDGeometry.normalInclusion.contDiff.comp

          (actualNormalQuarterTurn.contDiff.comp ASDGeometry.normalProjection.contDiff))

  constructor

  · change ContDiff ℝ ∞ (fun z => ContinuousLinearMap.id ℝ (Model 4) +

      actualNormalConnectionShear n a z)

    exact contDiff_const.add hS

  · change ContDiff ℝ ∞ (fun z => ContinuousLinearMap.id ℝ (Model 4) -

      actualNormalConnectionShear n a z)

    exact contDiff_const.sub hS



theorem actual_normal_cover_coframe_uniform_compact_bounds (n : ℕ)

    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a)

    (L : Set (Model 4)) (hL : IsCompact L) :

    ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ L, ∀ u : Model 4,

      ‖actualNormalCoverCoframe n a z u‖ ≤ B * ‖u‖ ∧

      ‖(actualNormalCoverCoframe n a z).symm u‖ ≤ B * ‖u‖ := by

  obtain ⟨B₁, hB₁⟩ := hL.exists_bound_of_continuousOn

    (actual_normal_cover_coframe_smooth n a ha).1.continuous.continuousOn

  obtain ⟨B₂, hB₂⟩ := hL.exists_bound_of_continuousOn

    (actual_normal_cover_coframe_smooth n a ha).2.continuous.continuousOn

  refine ⟨max 1 (max B₁ B₂), le_max_left _ _, ?_⟩

  intro z hz u

  constructor

  · exact ((actualNormalCoverCoframe n a z).toContinuousLinearMap.le_opNorm u).trans

      (mul_le_mul_of_nonneg_right ((hB₁ z hz).trans

        ((le_max_left B₁ B₂).trans (le_max_right 1 _))) (norm_nonneg u))

  · exact ((actualNormalCoverCoframe n a z).symm.toContinuousLinearMap.le_opNorm u).trans

      (mul_le_mul_of_nonneg_right ((hB₂ z hz).trans

        ((le_max_right B₁ B₂).trans (le_max_right 1 _))) (norm_nonneg u))



end ActualSmoothCoverCoframe



run_cmd recordBoundary "ACTUAL_SMOOTH_COVER_CONNECTION_COFRAME_END"






end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
