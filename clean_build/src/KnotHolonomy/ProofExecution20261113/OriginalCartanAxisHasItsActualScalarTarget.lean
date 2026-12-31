import KnotHolonomy.ProofExecution20261113.OriginalCompatibleSplitHasItsActualReferenceDerivative
import KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferencePreservesItsSameCartanGenerator
import KnotHolonomy.ProofExecution20261113.OriginalAbelianReferencePreservesItsActualEndFirstLine
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedCompactBodyHasFiniteActualPhysicalVolume
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody
import KnotHolonomy.ProofExecution20261113.OriginalASDSourceAndSelfDualTargetHaveTheirExactClosedCarriers
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactRegularWeakAdjointJetsHaveTheirActualOrbifoldCore
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.FullContracts20261013.ASDSectorModels
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation
import KnotHolonomy.ProofExecution20261113.AdjointHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.AdjointFirstCovariantTensor
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.FullContracts20261013.ASDSetup

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 23000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open private originalFiberSmooth smoothOriginalSection_surjective_at
  frameSet frameSet_open frameSet_self actualFrame frameColumn frameColumn_smoothOn
  frameForward_smoothAt recoverAdjoint operatorFromColumns adjointCoordinates
  adjointCoordinates_recover transitionToFrame transitionInverse_apply transitionInverse_smoothAt
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private globalize_section_germ
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private adjoint_fiberIsometry_smooth
  from KnotHolonomy.ProofExecution20261113.OriginalASDCompactRegularWeakAdjointJetsHaveTheirActualOrbifoldCore

namespace KnotHolonomy.ProofExecution20261113.OriginalCartanAxisHasItsActualScalarTarget
universe u


/-- The actual Cartan action of the split is smooth in the original adjoint
bundle: test the two columns in the same rank-two frame, then invert its genuine
transition. This does not choose a preferred measurable gauge. -/
private theorem splitSectionSmooth :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let basis := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    ∀ (p : ∀ q : P, E.Fiber q →L[ℂ] E.Fiber q) (T : ASDAdjoint.Section E),
      (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (fun q => p q (s q))) →
      (∀ q w, ASDAdjoint.AdjointFiber.toEnd _ (T q) w =
        Complex.I • ((2 : ℂ) • p q w - w)) →
      ASDAdjoint.SmoothSection E S.adjoint T := by
  intro K disk ν omega S G M μ E g m φ Dref Aref ad basis Adj p T hP hread
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : M, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : M, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace M := borel M
  letI := originalFiberSmooth E
  let J := S.adjoint
  have hScaled (c : ℂ) (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s) :
      ASDAdjoint.SmoothOriginalSection E (fun x => c • s x) := by
    intro q
    let f := trivializationAt SU2Model E.Fiber q
    have h := (Bundle.contMDiffAt_section q).mp (hs q)
    let k : SU2Model →L[ℝ] SU2Model := (c • ContinuousLinearMap.id ℂ SU2Model).restrictScalars ℝ
    apply (Bundle.contMDiffAt_section q).mpr
    apply (k.contDiff.contMDiff.contMDiffAt.comp q h).congr_of_eventuallyEq
    filter_upwards [f.open_baseSet.mem_nhds (mem_baseSet_trivializationAt SU2Model E.Fiber q)] with x hx
    change (f ⟨x, c • s x⟩).2 = c • (f ⟨x, s x⟩).2
    rw [← f.continuousLinearMapAt_apply_of_mem ℂ hx, ← f.continuousLinearMapAt_apply_of_mem ℂ hx, map_smul]
  have act (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s) :
      ASDAdjoint.SmoothOriginalSection E
        (fun x => ASDAdjoint.AdjointFiber.toEnd _ (T x) (s x)) := by
    have eq : (fun x => ASDAdjoint.AdjointFiber.toEnd _ (T x) (s x)) =
        fun x => Complex.I • ((2 : ℂ) • p x (s x) - s x) := funext fun x => hread x _
    rw [eq]
    have hp := hScaled (2 : ℂ) _ (hP s hs)
    unfold ASDAdjoint.SmoothOriginalSection at hp hs
    exact hScaled _ _ (hp.sub_section hs)
  let SmoothOn (W : Set M) (s : ASDAdjoint.OriginalSection E) : Prop :=
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, s x⟩ : TotalSpace SU2Model E.Fiber)) W
  have hApplyT (W : Set M) (hW : IsOpen W)
      (s : ASDAdjoint.OriginalSection E) (hs : SmoothOn W s) :
      SmoothOn W (fun x => ASDAdjoint.AdjointFiber.toEnd _ (T x) (s x)) := by
    intro x hx
    obtain ⟨σ, hσ, hGerm⟩ := globalize_section_germ W hW s hs x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply (act σ hσ x).congr_of_eventuallyEq
    filter_upwards [hGerm] with y hy
    rw [hy]
  intro q
  let W := frameSet E q
  have hW : IsOpen W := frameSet_open E q
  have hqW : q ∈ W := frameSet_self E q
  have hColumns : ContMDiffAt (𝓡 4) 𝓘(ℝ, Fin 2 → SU2Model) ∞
      (fun x i => actualFrame E q x
        (ASDAdjoint.AdjointFiber.toEnd _ (T x) (frameColumn E q i x))) q := by
    apply contMDiffAt_pi_space.mpr
    intro i
    have hColumn : SmoothOn W (frameColumn E q i) :=
      (frameColumn_smoothOn E q i)
    have hAction := hApplyT W hW (frameColumn E q i) hColumn
    exact frameForward_smoothAt E q q (frameSet_self E q) _ ∞ le_rfl
      ((hAction q hqW).contMDiffAt (hW.mem_nhds hqW))
  have hCoordinates : ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel) ∞
      (fun x => adjointCoordinates E q x (T x)) q := by
    have hModel := recoverAdjoint.contMDiff.contMDiffAt.comp q
      (operatorFromColumns.contMDiff.contMDiffAt.comp q hColumns)
    exact hModel.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => (adjointCoordinates_recover E q x T).symm)
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
  have hqe : q ∈ e.baseSet := mem_baseSet_trivializationAt _ _ q
  apply (e.contMDiffAt_section_iff (IB := 𝓡 4) hqe).mpr
  have hInverse := transitionInverse_smoothAt E J q q q (frameSet_self E q) hqe
  apply (hInverse.clm_apply hCoordinates).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hqe] with x hx
  change (e ⟨x, T x⟩).2 = (transitionToFrame E J q q x).inverse (adjointCoordinates E q x (T x))
  rw [transitionInverse_apply E J q q x hx, (adjointCoordinates E q x).symm_apply_apply]
  exact (e.continuousLinearMapAt_apply_of_mem ℝ hx (T x)).symm


/-- The normal reduction determines the same constant lift in this very
killing frame. Deck compatibility follows by applying deck_fibers also to
a representative of that constant, not from a choice of new line at the axis. -/
private theorem splitLift :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let basis := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    S.GeometryConditions →
    ∀ T : ASDAdjoint.Section E,
      ASDAdjoint.SmoothSection E S.adjoint T →
      (∀ (q : P) (hq : q.val ∈ S.normalReduction.neighborhood) (w : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (T q) w =
          Complex.I • ((2 : ℂ) • (show E.Fiber q from S.normalReduction.projection ⟨q.val,hq⟩ w) - w)) →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0
        (fun q => ContinuousMultilinearMap.constOfIsEmpty ℝ _ (T q)) := by
  classical
  intro K disk ν omega S G P μ E g m φ Dref Aref ad basis Adj
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro hGeom T hT hN s
  let C := S.atlas.charts s
  let X := Model 4
  let W : Set X := ASDGeometry.uniformizingSource G ν C.chart
  let F := ASDGeometry.uniformizingMap G ν C.chart
  let N := S.normalReduction.neighborhood
  let D := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let V := fun z : ↥D => C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z))
  let L := fun u : SU2Model => Complex.I •
    ((2 : ℂ) • (WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then u 0 else 0) : SU2Model) - u)
  have hV (z : ↥D) (hz : F z.val ∈ N) (u : SU2Model) :
      ASDAdjoint.AdjointFiber.toEnd _ (V z) u = L u := by
    let q := ASDAdjoint.coverPoint ν C.chart z
    let Wz := C.unitaryFrame z
    have hW : Wz (S.normalReduction.projection ⟨q.val,hz⟩ (Wz.symm u)) =
        (WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then Wz (Wz.symm u) 0 else 0) : SU2Model) :=
      hGeom.atlasReduction.2 s z hz _
    unfold V
    rw [C.frame_conjugation]
    change Wz (ASDAdjoint.AdjointFiber.toEnd _ (T q) (Wz.symm u)) = _
    rw [hN q hz, map_smul, map_sub, map_smul, hW, Wz.apply_symm_apply] <;> rfl
  have hDeck (k : ℤ) (z : ↥D) :
      ∃ y : ↥D, y.val = ASDAdjoint.deckCoordinates ν k z.val ∧
        F y.val = F z.val ∧ V y = C.isotropy k (V z) := by
    have hbase : F (ASDAdjoint.deckCoordinates ν k z.val) = F z.val :=
      C.deck_base k _ z.property.1
    let y : ↥D := ⟨ASDAdjoint.deckCoordinates ν k z.val,
      C.deck_source k _ z.property.1, show F _ ∉ range (Completion.surfaceMap disk) by
        rw [hbase]; exact z.property.2⟩
    have heq : ASDAdjoint.coverPoint ν C.chart y = ASDAdjoint.coverPoint ν C.chart z :=
      Subtype.ext hbase
    refine ⟨y, rfl, hbase, ?_⟩
    have htransport {x y : P} (he : x = y) : (he ▸ T x) = T y := by cases he; rfl
    have hd := C.deck_fibers k z y rfl heq (T (ASDAdjoint.coverPoint ν C.chart z))
    rw [htransport heq.symm] at hd
    exact hd
  obtain ⟨c,hc,hfix⟩ : ∃ c : ad,
      (∀ z : ↥D, F z.val ∈ N → V z = c) ∧ (∀ k : ℤ, C.isotropy k c = c) := by
    by_cases h : ∃ z : ↥D, F z.val ∈ N
    · obtain ⟨z,hz⟩ := h
      have hc (w : ↥D) (hw : F w.val ∈ N) : V w = V z := by
        apply Subtype.ext
        apply ContinuousLinearMap.ext
        intro u
        exact (hV w hw u).trans (hV z hz u).symm
      refine ⟨V z, hc, ?_⟩
      intro k
      obtain ⟨y,_,hy,he⟩ := hDeck k z
      rw [← he]
      exact hc y (by rw [hy]; exact hz)
    · exact ⟨0, fun z hz => False.elim (h ⟨z,hz⟩), fun k => map_zero _⟩
  let f := fun z : X => if hz : z ∈ D then V ⟨z,hz⟩ else c
  have smooth : ContDiffOn ℝ ∞ f W := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hd : z ∈ D
    · let Uo : TopologicalSpace.Opens X := ⟨D,C.offAxis_open⟩
      let z0 : Uo := ⟨z,hd⟩
      have hs : ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, ad) ∞ (fun w : Uo => f w.val) z0 := by
        have heq : (fun w : Uo => f w.val) = (fun w : Uo => V w) :=
          funext fun w => dif_pos w.property
        rw [heq]
        exact adjoint_fiberIsometry_smooth E S.adjoint C T hT z0
      exact ((contMDiffAt_subtype_iff (x := z0)).mp hs).contDiffAt
    · have hAxis : F z ∈ range (Completion.surfaceMap disk) :=
        Classical.byContradiction fun hn => hd ⟨hz,hn⟩
      have hs : ContinuousAt F z :=
        (C.chart.chart.continuousAt hz).comp
          (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousAt
      apply (contDiffAt_const (c := c)).congr_of_eventuallyEq
      filter_upwards [hs (N.isOpen.mem_nhds (S.normalReduction.contains_surface hAxis))] with x hx
      dsimp only [f]
      split_ifs with h
      · exact hc ⟨x,h⟩ hx
      · rfl
  have equiv (k : ℤ) (z : X) (hz : z ∈ W) :
      f (ASDAdjoint.deckCoordinates ν k z) = C.isotropy k (f z) := by
    by_cases h : z ∈ D
    · obtain ⟨y,hy,_,hval⟩ := hDeck k ⟨z,h⟩
      change y.val = ASDAdjoint.deckCoordinates ν k z at hy
      rw [← hy]
      simp only [f, dif_pos y.property, dif_pos h]
      exact hval
    · have hd : ASDAdjoint.deckCoordinates ν k z ∉ D := by
        intro h'
        exact h ⟨hz, fun hx => h'.2 (by rw [C.deck_base k _ hz]; exact hx)⟩
      simp only [f, dif_neg h, dif_neg hd, hfix]
  let φ₀ : ad → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) ad :=
    fun a => ContinuousMultilinearMap.constOfIsEmpty ℝ _ a
  have hφ₀ : ContDiff ℝ ∞ φ₀ := by
    apply IsBoundedLinearMap.contDiff
    refine ⟨⟨?_,?_⟩,1,zero_lt_one,?_⟩
    · intro a b
      apply ContinuousMultilinearMap.ext
      intro v
      rfl
    · intro r a
      apply ContinuousMultilinearMap.ext
      intro v
      rfl
    · intro x
      rw [one_mul]
      exact le_of_eq (ContinuousMultilinearMap.norm_constOfIsEmpty ℝ (fun _ : Fin 0 => Model 4) x)
  refine ⟨fun z => φ₀ (f z), hφ₀.comp_contDiffOn smooth, ?_, ?_⟩
  · intro z v
    change f z.val = V z
    exact dif_pos z.property
  · intro k z hz v
    exact equiv k z hz


/-- The native generator is parallel for the sector connection. We use the
reference connection itself only where the original end equations warrant it. -/
private theorem sectorAxis :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let basis := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let Read := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q basis
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    let AdjMap := ad →L[ℝ] ad
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad Adj a).symmL ℝ q))) →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (n : ASDSectors.IntegerClass disk)
      (L : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => pr p.val (s p)) q v = pr q.val (U.val.val s q v)) →
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    ∃ J : ASDAdjoint.CovariantTensor E 0,
      (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) ∧
      CovariantSobolev.SmoothTensor ad J ∧ ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 J ∧
      (∀ q, ‖J q 0‖ = 1) ∧
      (∀ (q : P), q.val ∉ originalCompletionCompactBody disk 3 →
        ∀ v : Tan q, Dref.val (fun p => J p 0) q v = 0) ∧
      (∀ (q : P) (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => J p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) := by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref ad basis Adj Read Tan TanMap
    fixedTan hTan AdjMap hAdj hAb hWeight a U n L e pr hN hpar b hrep hA
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI := originalFiberSmooth E
  obtain ⟨p,X,hread,hproj,hrank,hx,hdiff,hSmooth,hN',hend⟩ :=
    OriginalCompatibleSplitHasItsActualReferenceDerivative.the_same_original_compatible_split_has_its_actual_reference_derivative
      S L.toFramedLine e hN
  have hX := OriginalAbelianReferencePreservesItsActualEndFirstLine.the_original_abelian_reference_preserves_its_actual_end_first_line
    S hGeom hAb 1 le_rfl p X hSmooth hdiff (fun side z _ hz w => hend side z hz w)
  let j := fun q : P => Complex.I • ((2 : ℂ) • p q - ContinuousLinearMap.id ℂ (E.Fiber q))
  obtain ⟨a₀,_,hj,hj₀,h₀⟩ :=
    OriginalCorrectedReferencePreservesItsSameCartanGenerator.the_same_corrected_reference_connection_preserves_its_cartan_generator
      S p X hproj hrank hx hSmooth hdiff
  let T : ASDAdjoint.Section E := fun q => ⟨j q, (hj q).1,(hj q).2.1⟩
  let J : ASDAdjoint.CovariantTensor E 0 := fun q => ContinuousMultilinearMap.constOfIsEmpty ℝ _ (T q)
  have hT : ASDAdjoint.SmoothSection E S.adjoint T :=
    splitSectionSmooth S p T hSmooth (fun q w => rfl)
  have hJ : CovariantSobolev.SmoothTensor ad J := by
    apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E S.adjoint J).mpr
    intro V _ Y _
    exact (show ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
      (fun q => (⟨q,T q⟩ : TotalSpace ad Adj)) from hT).contMDiffOn
  have hOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 J :=
    splitLift S hGeom T hT (fun q hq w => by
      change Complex.I • ((2 : ℂ) • p q w - w) = _
      rw [hN' q hq])
  refine ⟨J,?_,hJ,hOrb,?_,?_,?_⟩
  · intro q w
    change Complex.I • ((2 : ℂ) • p q w - w) = _
    rw [hread] <;> rfl
  · intro q
    change ‖T q‖ = 1
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [ASDAdjoint.AdjointFiber.norm_sq_trace]
    have ha : (j q).adjoint.comp (j q) = ContinuousLinearMap.id ℂ (E.Fiber q) := by
      have h1 : (j q).adjoint = -(j q) := (hj q).1
      have h2 : (j q).comp (j q) = -(ContinuousLinearMap.id ℂ (E.Fiber q)) := (hj q).2.2.1
      rw [h1]
      ext x
      change -(j q (j q x)) = x
      have he : j q (j q x) = -x := DFunLike.congr_fun h2 x
      rw [he,neg_neg]
    change (1 / 2 : ℝ) * (LinearMap.trace ℂ (E.Fiber q)
      (((j q).adjoint.comp (j q)).toLinearMap)).re = _
    rw [ha]
    change (1 / 2 : ℝ) * (LinearMap.trace ℂ (E.Fiber q) LinearMap.id).re = _
    rw [LinearMap.trace_id,(hrank q).1]
    norm_num
  · intro q hq v
    obtain ⟨side,z,hz,hval⟩ :=
      original_completion_outside_compact_body_on_original_open_end G 3 (by norm_num) q hq
    have hp : ASDGeometry.openEndMap (d := disk) side z ∉ range (Completion.surfaceMap disk) := by
      rw [hval]
      exact q.property
    have hq' : ASDGeometry.endPoint G side z hp = q := Subtype.ext hval
    have hx0 : ∀ w, X q w = 0 := by
      rw [← hq']
      exact hX side z (by linarith) hp
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨s,hs,hsq⟩ := smoothOriginalSection_surjective_at E q w
    change ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) w = 0
    rw [← hsq, Dref.property.2 T s hT hs]
    change Aref.val.val (fun x => j x (s x)) q v - j q (Aref.val.val s q v) = 0
    have he := hj₀ s hs q v
    rw [(h₀ q hx0).2 _ v, (h₀ q hx0).2 _ v] at he
    exact sub_eq_zero.mpr he
  · intro q v w
    obtain ⟨s,hs,hsq⟩ := smoothOriginalSection_surjective_at E q w
    let A0 := U.val.val
    have hPreserve (f : ASDAdjoint.OriginalSection E) (hf : ASDAdjoint.SmoothOriginalSection E f) :
        A0 (fun y => p y (f y)) q v = p q (A0 f q v) := by
      have hfun : (fun y => p y (f y)) = (fun y : P => (show E.Fiber y from pr y.val (f y))) :=
        funext fun y => hread y _
      rw [hfun,hread]
      exact hpar f hf q v
    have hConst (c : ℂ) (t : ASDAdjoint.OriginalSection E)
        (ht : ASDAdjoint.SmoothOriginalSection E t) :
        A0 (fun p => c • t p) q v = c • A0 t q v := by
      have hLeibniz := U.property.1
      unfold ASDConfiguration.ComplexLeibniz at hLeibniz
      have hRef := hLeibniz (fun _ => c) t contMDiff_const ht q v
      rw [mvfderiv_const] at hRef
      simpa only [zero_apply, zero_smul, add_zero] using hRef
    let ps : ASDAdjoint.OriginalSection E := fun x => p x (s x)
    let t : ASDAdjoint.OriginalSection E := (ps + ps) - s
    have hPs : ASDAdjoint.SmoothOriginalSection E ps := hSmooth s hs
    have ht : ASDAdjoint.SmoothOriginalSection E t := by
      unfold ASDAdjoint.SmoothOriginalSection at hPs hs ⊢
      exact (hPs.add_section hPs).sub_section hs
    have hAdd (f g : ASDAdjoint.OriginalSection E)
        (hf : ASDAdjoint.SmoothOriginalSection E f)
        (hg : ASDAdjoint.SmoothOriginalSection E g) :
        A0 (f + g) q v = A0 f q v + A0 g q v := by
      unfold ASDAdjoint.SmoothOriginalSection at hf hg
      have h := A0.isCovariantDerivativeOnUniv.add
        (hf.mdifferentiableAt (by simp) : MDifferentiableAt (𝓡 4)
          ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model))
          (fun p => (⟨p, f p⟩ : TotalSpace ASDSectors.SU2Model E.Fiber)) q)
        (hg.mdifferentiableAt (by simp))
      exact DFunLike.congr_fun h v
    have hPlus : t + s = ps + ps := sub_add_cancel _ _
    have htValue : A0 t q v = (2 : ℂ) • p q (A0 s q v) - A0 s q v := by
      apply eq_sub_of_add_eq
      rw [← hAdd t s ht hs, hPlus, hAdd ps ps hPs hPs, two_smul]
      have hPres : A0 ps q v = p q (A0 s q v) := hPreserve s hs
      rw [hPres]
    have hJs : (fun p => j p (s p)) = fun p => Complex.I • t p := by
      funext x
      change Complex.I • ((2 : ℂ) • p x (s x) - s x) =
        Complex.I • (p x (s x) + p x (s x) - s x)
      rw [two_smul]

    have hActual : U.val.val (fun x => j x (s x)) q v = j q (U.val.val s q v) := by
      change A0 (fun x => j x (s x)) q v = j q (A0 s q v)
      rw [hJs, hConst Complex.I t ht, htValue]
      rfl
    rw [hA,ASDAdjoint.addToConnection_apply,ASDAdjoint.addToConnection_apply,map_add] at hActual
    have hb : b q ![v] = b q (fun _ => v) := by
      apply congrArg (b q)
      funext i
      fin_cases i
      rfl
    change ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) w =
      j q (ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) w) -
        ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) (j q w)
    rw [hb, ← hsq, Dref.property.2 T s hT hs]
    change Aref.val.val (fun x => j x (s x)) q v - j q (Aref.val.val s q v) = _
    exact sub_eq_sub_iff_add_eq_add.mpr (hActual.trans (add_comm _ _))


section Locality
variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
  (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)

private theorem jetCongrOpen :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      (T U : ASDAdjoint.CovariantTensor E 0)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (hU : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U)
      {O : Set (ASDGeometry.Complement G)}, IsOpen O →
      (∀ x ∈ O, T x = U x) →
      ∀ (k : ℕ) (x : ASDGeometry.Complement G), x ∈ O →
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T k x =
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val U k x := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro g A D T U hT hU O hO hEq
  suffices he : ∀ (k : ℕ) (x : ASDGeometry.Complement G), x ∈ O →
      AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k x =
      AdjointHigherCovariantJets.smoothJetTensor E J g A D U hU k x by
    intro k x hx
    funext v
    have h := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D T hT k x) v
    rw [he k x hx] at h
    exact h.symm.trans (congrFun
      (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D U hU k x) v)
  intro k
  induction k with
  | zero => exact hEq
  | succ k ih =>
      intro x hx
      let S := AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k
      let R := AdjointHigherCovariantJets.smoothJetTensor E J g A D U hU k
      have hS := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT k
      have hR := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D U hU k
      rw [AdjointHigherCovariantJets.smoothJetTensor_succ,
        AdjointHigherCovariantJets.smoothJetTensor_succ]
      ext v
      let X : Fin (CovariantSobolev.tensorRank 0 k + 1) →
          CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
        fun i => FiberBundle.extend (Model 4) (v i)
      have hX (i : Fin (CovariantSobolev.tensorRank 0 k + 1)) :
          MDifferentiableAt (𝓡 4) (𝓡 4).tangent
            (fun y => (⟨y, X i y⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) x :=
        FiberBundle.mdifferentiableAt_extend ..
      have hs := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g D.val S hS x X hX
      have hr := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g D.val R hR x X hX
      have hXv : (fun i => X i x) = v := funext fun i => FiberBundle.extend_apply_self ..
      rw [hXv] at hs hr
      rw [← hs, ← hr]
      have mdS := AdjointTensorEvaluation.tensorEvaluation_mdiffAt E J S hS x
        (fun j => X j.succ) (fun j => hX j.succ)
      have mdR := AdjointTensorEvaluation.tensorEvaluation_mdiffAt E J R hR x
        (fun j => X j.succ) (fun j => hX j.succ)
      have hD := D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq mdS mdR Filter.univ_mem
        (by
          filter_upwards [hO.mem_nhds hx] with y hy
          dsimp only [S, R]
          rw [ih y hy])
      have hv : S x = R x := ih x hx
      simp only [CovariantSobolev.covariantStep, hD, hv]

private theorem parallelJets :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      (T : ASDAdjoint.CovariantTensor E 0)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      {O : Set (ASDGeometry.Complement G)}, IsOpen O →
      (∀ x ∈ O, ∀ v, D.val (fun y => T y 0) x v = 0) →
      ∀ (k : ℕ) (x : ASDGeometry.Complement G), x ∈ O →
        ∀ v, CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T (k+1) x v = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro g A D T hT O hO hZero
  suffices he : ∀ (k : ℕ) (x : ASDGeometry.Complement G), x ∈ O →
      AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT (k+1) x = 0 by
    intro k x hx v
    have h := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D T hT (k+1) x) v
    rw [← h, he k x hx]
    rfl
  intro k
  induction k with
  | zero =>
      intro x hx
      rw [AdjointHigherCovariantJets.smoothJetTensor_succ]
      apply ContinuousMultilinearMap.ext
      intro v
      change AdjointFirstCovariantTensor.firstTensor E J g D.val T hT x v = 0
      let X : Fin (0 + 1) → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
        fun i => FiberBundle.extend (Model 4) (v i)
      have hX (i : Fin (0 + 1)) :
          MDifferentiableAt (𝓡 4) (𝓡 4).tangent
            (fun y => (⟨y, X i y⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) x :=
        FiberBundle.mdifferentiableAt_extend ..
      have hStep := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g D.val T hT x X hX
      have hXv : (fun i => X i x) = v := funext fun i => FiberBundle.extend_apply_self ..
      rw [hXv] at hStep
      rw [← hStep]
      simp only [CovariantSobolev.covariantStep, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      have he : (fun y => T y (fun j : Fin 0 => X j.succ y)) = (fun y => T y 0) := by
        funext y
        exact congrArg (T y) (funext fun j => Fin.elim0 j)
      rw [he]
      exact hZero x hx _
  | succ k ih =>
      intro x hx
      let S := AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT (k+1)
      have hS := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT (k+1)
      rw [AdjointHigherCovariantJets.smoothJetTensor_succ]
      ext v
      let X : Fin (CovariantSobolev.tensorRank 0 (k+1) + 1) →
          CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
        fun i => FiberBundle.extend (Model 4) (v i)
      have hX (i : Fin (CovariantSobolev.tensorRank 0 (k+1) + 1)) :
          MDifferentiableAt (𝓡 4) (𝓡 4).tangent
            (fun y => (⟨y, X i y⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) x :=
        FiberBundle.mdifferentiableAt_extend ..
      have hStep := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g D.val S hS x X hX
      have hXv : (fun i => X i x) = v := funext fun i => FiberBundle.extend_apply_self ..
      rw [hXv] at hStep
      rw [← hStep]
      simp only [CovariantSobolev.covariantStep, zero_apply]
      have hSec0 : D.val (fun y => S y (fun j => X j.succ y)) x (X 0 x) = 0 := by
        have hMD1 := AdjointTensorEvaluation.tensorEvaluation_mdiffAt E J S hS x
          (fun j => X j.succ) (fun j => hX j.succ)
        have hMD0 : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
            (fun y => (⟨y, (0 : ASDAdjoint.Fiber E y)⟩ :
              TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) x :=
          (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := ASDAdjoint.AdjointModel)
            (E := ASDAdjoint.Fiber E) (n := ∞) ℝ).mdifferentiableAt (by simp)
        have hEq := D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hMD1 hMD0 Filter.univ_mem
          (by
            filter_upwards [hO.mem_nhds hx] with y hy
            dsimp only [S]
            rw [ih y hy]
            rfl)
        rw [hEq]
        change D.val (0 : ASDAdjoint.Section E) x (X 0 x) = 0
        rw [D.val.isCovariantDerivativeOnUniv.zero]
        rfl
      have hSum0 : (∑ j : Fin (CovariantSobolev.tensorRank 0 (k+1)),
          S x (fun u => Function.update (fun j => X j.succ) j
            (CovariantSobolev.leviCivitaFormula g (X j.succ) (X 0)) u x)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        dsimp only [S]
        rw [ih x hx]
        rfl
      rw [hSec0, hSum0, sub_self]
end Locality


private def axisParts {X : Type*} : List X → List (List X × List X) :=
  List.rec (motive := fun _ : List X => List (List X × List X)) [([],[])]
    (fun v _ acc => acc.flatMap (fun ab => [(v :: ab.1, ab.2), (ab.1, v :: ab.2)]))

private theorem axisSingle {X Y : Type*} [AddCommMonoid Y] (xs : List X)
    (f : List X → List X → Y) (hz : ∀ a x b, f a (x :: b) = 0) :
    ((axisParts xs).map (fun ab => f ab.1 ab.2)).sum = f xs [] := by
  induction xs generalizing f with
  | nil => simp [axisParts]
  | cons x xs ih =>
      have split (l : List (List X × List X)) :
          ((l.flatMap (fun ab => [(x :: ab.1, ab.2), (ab.1, x :: ab.2)])).map
             (fun ab => f ab.1 ab.2)).sum = (l.map (fun ab => f (x :: ab.1) ab.2)).sum := by
        induction l with
        | nil => rfl
        | cons h t ht =>
            rw [List.flatMap_cons, List.map_append, List.sum_append, ht]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hz, add_zero]
      exact (split (axisParts xs)).trans (ih (fun a b => f (x :: a) b) (fun a => hz (x :: a)))

private theorem axisRank (j : ℕ) : CovariantSobolev.tensorRank 0 j = j := by
  induction j with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

private def pack0 {X : Type*} (n : ℕ) (d : Fin n → X) (v : Fin 0 → X)
    (i : Fin (CovariantSobolev.tensorRank 0 n)) : X :=
  Fin.append d v (Fin.cast (axisRank n) i)

private theorem pack0_apply {X : Type*} (n : ℕ) (d : Fin n → X) (v : Fin 0 → X)
    (i : Fin (CovariantSobolev.tensorRank 0 n)) : pack0 n d v i = d (Fin.cast (axisRank n) i) := by
  exact Fin.append_left d v (Fin.cast (axisRank n) i)

private theorem axisFnEq {X Y : Type*} (F : ∀ n : ℕ, (Fin n → X) → Y)
    {m n : ℕ} (h : m = n) {a : Fin m → X} {b : Fin n → X}
    (ha : ∀ i, a i = b (Fin.cast h i)) : F m a = F n b := by
  subst n
  exact congrArg (F m) (funext ha)

private theorem axisGet {X Y : Type*} (F : ∀ n : ℕ, (Fin n → X) → Y)
    {n : ℕ} (a : Fin n → X) : F (List.ofFn a).length (List.ofFn a).get = F n a := by
  refine axisFnEq F (List.length_ofFn) ?_
  intro i
  simp [List.get_eq_getElem, Fin.cast]


private def noDirections {X : Type*} : Fin 0 → X := fun i => Fin.elim0 i

private theorem pack0_zero {X : Type*} (v : Fin 0 → X) : pack0 0 noDirections v = v :=
  funext fun i => Fin.elim0 i

private theorem productJet :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let basis := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E

    let Tan := TangentSpace (𝓡 4) (M := P)
    S.GeometryConditions →
    ∀ (J : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ad J →
    ∀ (ψ : P → ℝ) (hw : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ)
      (q : P), (∀ k : ℕ, ∀ v, CovariantSobolev.jetAt ad g Dref.val J (k+1) q v = 0) →
    ∀ j : ℕ, ∀ v, CovariantSobolev.jetAt ad g Dref.val (fun x => ψ x • J x) j q v =
      originalRealScalarJet g ψ hw j q v • J q 0 := by
  intro K disk ν omega S G P μ E g m φ Dref Aref ad basis Adj
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P

  intro Tan hGeom J hJ ψ hw q hZero j v
  let dirs : Fin j → Tan q := fun i => v (Fin.cast (axisRank j).symm i)
  have hv : pack0 j dirs noDirections = v := by
    funext i
    rw [pack0_apply]
    rfl
  have hx : CovariantSobolev.jetAt ad g Dref.val (fun x => ψ x • J x) j q
      (pack0 j dirs noDirections) = originalRealScalarJet g ψ hw j q (pack0 j dirs noDirections) • J q 0 := by
    let Jet (v : ASDAdjoint.CovariantTensor E 0) (j : ℕ) (q : P) :=
      CovariantSobolev.jetAt ad g Dref.val v j q
    let Ta := originalRealScalarTensor ψ
    let hTa := original_real_scalar_tensor_smooth ψ hw
    let Dr := KnotHolonomy.Dots.Development.GaugeGeometry.trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let realEval (q : P) (m : ℕ) := CovariantSobolev.jetAt ℝ g Dr Ta m q
    have realJetEq (m : ℕ) (d : Fin (CovariantSobolev.tensorRank 0 m) → Tan q) :
        realEval q m d = originalRealScalarJet g ψ hw m q d :=
      (congrFun (OriginalRealHigherJets.smoothJetTensor_full_value ℝ g Dr Ta hTa
        original_real_trivial_covariant_derivative_smooth_on m q) d).symm
    have hJetZero (T : ASDAdjoint.CovariantTensor E 0) (q : P) (v : Fin 0 → Tan q) :
        Jet T 0 q v = T q v := by
      change T q (fun i => FiberBundle.extend (Model 4) (v i) q) = T q v
      exact congrArg (T q) (funext fun i => FiberBundle.extend_apply_self _ _)
    obtain ⟨C, _, _, hC⟩ :=
      OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz.the_same_original_real_adjoint_product_has_all_its_ordered_covariant_jets
        S hGeom 0 0 Ta J hTa hJ
    have append_empty (q : P) (v : Fin 0 → Tan q) :
        Fin.append (noDirections : Fin 0 → Tan q) v = v := by
      funext i
      fin_cases i <;> rfl
    have hCval : C = fun q => ψ q • J q := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro bs
      have hh := hC q 0 noDirections noDirections bs
      change Jet C 0 q (pack0 0 noDirections (Fin.append noDirections bs)) =
        (realEval q 0 (pack0 0 noDirections noDirections)) • Jet J 0 q (pack0 0 noDirections bs) + 0 at hh
      simp only [add_zero, append_empty, pack0_zero, hJetZero] at hh
      change C q bs = (Ta q noDirections) • J q bs at hh
      exact hh
    have hh := hC q j dirs noDirections noDirections
    change Jet C j q (pack0 j dirs (Fin.append noDirections noDirections)) =
      ((axisParts (List.ofFn dirs)).map (fun ab =>
        (realEval q ab.1.length (pack0 ab.1.length ab.1.get noDirections)) •
          Jet J ab.2.length q (pack0 ab.2.length ab.2.get noDirections))).sum at hh
    rw [hCval] at hh
    simp only [append_empty] at hh
    let F (xs ys : List (Tan q)) :=
      realEval q xs.length (pack0 xs.length xs.get noDirections) •
        Jet J ys.length q (pack0 ys.length ys.get noDirections)
    have kill : ∀ a x b, F a (x :: b) = 0 := by
      intro a x b
      dsimp only [F, Jet, List.length_cons]
      rw [hZero b.length, smul_zero]
    refine hh.trans ((axisSingle (List.ofFn dirs) F kill).trans ?_)
    have hReal := axisGet (fun n d => realEval q n (pack0 n d noDirections)) dirs
    dsimp only [F]
    rw [hReal, realJetEq]
    change _ • Jet J 0 q (pack0 0 noDirections noDirections) = _
    rw [hJetZero, show pack0 0 (noDirections : Fin 0 → Tan q) noDirections = 0 from
      funext fun i => Fin.elim0 i]
  rwa [hv] at hx


private theorem geomStrips {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} (f : X → F) (hm : AEStronglyMeasurable f μ)
    (B : Set X) (hB : MeasurableSet B) (hb : μ B < ⊤)
    (hBound : ∃ A > (0 : ℝ), ∀ x ∈ B, ‖f x‖ ≤ A)
    (s : Bool → ℕ → Set X) (hs : ∀ e n, MeasurableSet (s e n))
    (M : ℝ≥0∞) (hM : M < ⊤) (hsM : ∀ e n, μ (s e n) ≤ M)
    (δ : Bool → ℝ) (hδ : ∀ e, 0 < δ e)
    (D : ℝ) (hD : 0 ≤ D) (hExp : ∀ e n, ∀ x ∈ s e n, ‖f x‖ ≤ D * Real.exp (-(δ e) * n))
    (hCover : ∀ x ∉ B, ∃ e n, x ∈ s e n) : MemLp f 2 μ := by
  let g := fun x => ‖f x‖ ^ 2
  have hI {t : Set X} (ht : MeasurableSet t) (hμ : μ t < ⊤)
      {C : ℝ} (hC : ∀ x ∈ t, ‖f x‖ ≤ C) : IntegrableOn g t μ := by
    have hconst : IntegrableOn (fun _ => C ^ 2) t μ := integrableOn_const hμ.ne
    apply hconst.integrable.mono' (hm.norm.pow 2).restrict
    filter_upwards [ae_restrict_mem ht] with x hx
    change ‖‖f x‖ ^ 2‖ ≤ C ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC x hx) _
  have hEnd (e : Bool) : IntegrableOn g (⋃ n, s e n) μ := by
    have hμ (n : ℕ) := (hsM e n).trans_lt hM
    refine integrableOn_iUnion_of_summable_integral_norm
      (fun n => hI (hs e n) (hμ n) (hExp e n)) ?_
    have hr : Real.exp (-(δ e)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hδ e))
    have hr' : Real.exp (-(δ e)) ^ 2 < 1 := by
      simpa only [one_pow] using pow_lt_pow_left₀ hr (Real.exp_pos _).le (by decide : (2 : ℕ) ≠ 0)
    have ha := (summable_geometric_of_lt_one (sq_nonneg _) hr').mul_left (D ^ 2 * M.toReal)
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) ?_ ha
    intro n
    have hk : ∀ x ∈ s e n, ‖‖g x‖‖ ≤ (D * Real.exp (-(δ e) * n)) ^ 2 := by
      intro x hx
      change ‖‖‖f x‖ ^ 2‖‖ ≤ _
      rw [norm_norm, Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hExp e n x hx) _
    have hi := norm_setIntegral_le_of_norm_le_const (hμ n) hk
    rw [Real.norm_eq_abs] at hi
    refine ((le_abs_self _).trans hi).trans ?_
    have hμ' : μ.real (s e n) ≤ M.toReal := ENNReal.toReal_mono hM.ne (hsM e n)
    refine (mul_le_mul_of_nonneg_left hμ' (sq_nonneg _)).trans ?_
    rw [mul_comm (-(δ e)) (n : ℝ), Real.exp_nat_mul, mul_pow, ← pow_mul,
      Nat.mul_comm n 2, pow_mul]
    exact le_of_eq (by ring)
  obtain ⟨A,_,hA⟩ := hBound
  have both := (hI hB hb hA).union ((hEnd false).union (hEnd true))
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply integrableOn_univ.mp
  refine both.mono_set ?_
  intro x _
  by_cases hx : x ∈ B
  · exact Or.inl hx
  obtain ⟨e,n,hsn⟩ := hCover x hx
  cases e
  · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨n,hsn⟩))
  · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨n,hsn⟩))


private theorem l2_product_norm_le_sum {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] (x : PiLp 2 F) :
    ‖x‖ ≤ ∑ i, ‖x.ofLp i‖ := by
  classical
  let s := ∑ i, ‖x.ofLp i‖
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsum : (∑ i, ‖x.ofLp i‖ ^ 2) ≤ s ^ 2 := by
    calc
      _ = ∑ i, ‖x.ofLp i‖ * ‖x.ofLp i‖ := by simp only [pow_two]
      _ ≤ ∑ i, ‖x.ofLp i‖ * s := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
          (norm_nonneg _)
      _ = s ^ 2 := by rw [← Finset.sum_mul, pow_two]
  have hnorm : ‖x‖ = Real.sqrt (∑ i, ‖x.ofLp i‖ ^ 2) := by
    rw [PiLp.norm_eq_sum (by norm_num : 0 < (2 : ℝ≥0∞).toReal), Real.sqrt_eq_rpow]
    norm_num [Real.rpow_two]
  rw [hnorm]
  exact Real.sqrt_le_iff.mpr ⟨hs, hsum⟩

private theorem weightedSectorJet :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let basis := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let Read := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q basis
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    let AdjMap := ad →L[ℝ] ad
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad Adj a).symmL ℝ q))) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (J : ASDAdjoint.CovariantTensor E 0),
    CovariantSobolev.SmoothTensor ad J → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 J →
    (∀ q, ‖J q 0‖ = 1) →
    (∀ (q : P), q.val ∉ originalCompletionCompactBody disk 3 →
      ∀ v : Tan q, Dref.val (fun p => J p 0) q v = 0) →
    ∃ (c₀ : ASDLinearization.ScalarCore E S.adjoint S.atlas g μ Aref Dref m),
      c₀.val.val = (fun q => φ q • J q) := by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref ad basis Adj Read Tan TanMap
    fixedTan hTan AdjMap hAdj hWeight J hJ hOrb hUnit hFlat
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI := G.ambientT2
  letI : BorelSpace P := ⟨rfl⟩
  let cR := fun q => φ q • J q
  have smoothAny (f : P → ℝ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f) :
      CovariantSobolev.SmoothTensor ad (fun x => f x • J x) := by
    intro q index
    have hscalar : ContDiffOn ℝ ∞ (f ∘ (extChartAt (𝓡 4) q).symm) (extChartAt (𝓡 4) q).target :=
      (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm q)).contDiffOn
    apply ((hscalar.mono inter_subset_left).smul (hJ q index)).congr
    intro z hz
    exact ((trivializationAt ad Adj q).linear ℝ hz.2).2 _ _
  have hSmooth : CovariantSobolev.SmoothTensor ad cR := smoothAny φ hWeight.1.1
  have hCover : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR := by
    intro s
    obtain ⟨f,hf,hValues,hDeck⟩ := hOrb s
    obtain ⟨lift,hLift,hv,hd⟩ := hWeight.2 s
    refine ⟨fun z => lift z • f z,hLift.smul hf,?_,?_⟩
    · intro z v
      have hvalue : lift z.val = φ (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) := hv z
      simp only [smul_apply, hvalue, hValues z v, cR, map_smul]
    · intro k z hz v
      simp only [smul_apply, hd k z hz, hDeck k z hz v, map_smul]
  let coeff := fun j => CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) cR j
  let B : Set P := {q | q.val ∈ originalCompletionCompactBody disk 3}
  have hBClosed : IsClosed B :=
    (original_completion_compact_body_isCompact disk 3).isClosed.preimage continuous_subtype_val
  have hB : MeasurableSet B := hBClosed.measurableSet
  have hFinite : μ B < ⊤ :=
    OriginalASDCompletedCompactBodyHasFiniteActualPhysicalVolume.the_actual_original_measure_is_finite_on_each_completed_compact_body
      S hGeom 3
  have hMeas (j : ℕ) : AEStronglyMeasurable (coeff j) μ := by
    let Value := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j
    letI : MeasurableSpace Value := borel Value
    letI : BorelSpace Value := ⟨rfl⟩
    have h : @Measurable P Value (borel P) (borel Value) (coeff j) :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan 0 cR hSmooth (fun _ => 1) measurable_const j
    exact h.aestronglyMeasurable
  have hBound (j : ℕ) : ∃ C > (0 : ℝ), ∀ q ∈ B, ‖coeff j q‖ ≤ C := by
    obtain ⟨C,hC,h⟩ :=
      OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody.the_actual_orbifold_adjoint_tensor_has_every_metric_unit_jet_bound_on_the_completed_body
        S hGeom 0 cR hSmooth hCover 3 j
    exact ⟨C,hC,fun q hq => (h q hq).1⟩
  let O := Bᶜ
  have hO : IsOpen O := hBClosed.isOpen_compl
  have hδ : ∀ e, 0 < S.delta e := fun e => hWeight.1.2.2.1 e trivial
  obtain ⟨ψ,hReg,hOld,_⟩ :=
    OriginalASDActualRegularEndWeightExists.the_same_original_raw_admits_positive_regular_weights_at_both_ends
      S hGeom.metric.1 hGeom (fun _ => True) S.delta hWeight.1.2.2.1
  let S' := EndpointIndexContracts.withWeight S S.delta ψ
  have hGeom' : S'.GeometryConditions :=
    ⟨hGeom.order_admissible, hGeom.metric, hGeom.volume, hGeom.ambient_smooth,
      hGeom.ambient_su2, hGeom.parallelReduction, hGeom.angular, hGeom.normalReference,
      hGeom.ends, hGeom.atlasReduction, hGeom.coverConnection⟩
  obtain ⟨region,readTime,_,_,_,hOpen,hEnd,_,htMeas,hTime,_,_,_,_,_,_,M0,hM,hStrip⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure
      S hGeom
  obtain ⟨hw,_,hCoeff⟩ :=
    OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers.the_same_all_order_normalized_weight_coefficients_act_boundedly_on_the_actual_measured_slots
      S' hGeom' hTan (fun _ => True) hReg region hOpen hEnd
  have out (q : P) (hq : q ∈ O) :
      (φ q = ψ q) ∧ ∃ side, q ∈ region side ∧ 3 ≤ readTime side q := by
    obtain ⟨side,z,hz,hval⟩ :=
      original_completion_outside_compact_body_on_original_open_end G 3 (by norm_num) q hq
    have hp : ASDGeometry.openEndMap (d := disk) side z ∉ range (Completion.surfaceMap disk) := by
      rw [hval]
      exact q.property
    have hq' : ASDGeometry.endPoint G side z hp = q := Subtype.ext hval
    have ht : 1 < z.2.val := by linarith
    refine ⟨?_,side,(hEnd side q).mpr ⟨z,hp,ht,hq'⟩,?_⟩
    · rw [← hq']
      exact (hWeight.1.2.2.2 side z ht hp).trans (hOld.1.2.2.2 side z ht hp).symm
    · rw [← hq',hTime side z hp ht]
      linarith
  have hEq := jetCongrOpen E S.adjoint g Aref.val.val Dref cR (fun q => ψ q • J q)
    hSmooth (smoothAny ψ hw) hO (fun q hq => by dsimp only [cR]; rw [(out q hq).1])
  have hPara := parallelJets E S.adjoint g Aref.val.val Dref J hJ hO hFlat
  let strips : Bool → ℕ → Set P := fun e n =>
    O ∩ {q | q ∈ region e ∧ readTime e q ∈ Set.Icc (3+(n : ℝ)) (4+(n : ℝ))}
  have hs (e : Bool) (n : ℕ) : MeasurableSet (strips e n) :=
    hO.measurableSet.inter ((hOpen e).measurableSet.inter
      ((htMeas e).2 measurableSet_Icc))
  have hMass (e : Bool) (n : ℕ) : μ (strips e n) ≤ M0 :=
    (measure_mono inter_subset_right).trans (hStrip e n)
  have hCov (q : P) (hq : q ∉ B) : ∃ e n, q ∈ strips e n := by
    obtain ⟨e,hreg,hle⟩ := (out q hq).2
    let n := ⌊readTime e q - 3⌋₊
    have h1 : (n : ℝ) ≤ readTime e q - 3 := Nat.floor_le (sub_nonneg.mpr hle)
    have h2 : readTime e q - 3 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    exact ⟨e,n,hq,hreg,by linarith,by linarith⟩
  have hRate (e : Bool) (n : ℕ) (q : P) (hq : q ∈ strips e n) :
      ψ q ≤ Real.exp (-(S.delta e) * n) := by
    obtain ⟨z,hp,ht,hz⟩ := (hEnd e q).mp hq.2.1
    have htq : readTime e q = z.2.val := by rw [← hz,hTime e z hp ht]
    have hnl : (n : ℝ) ≤ z.2.val := by linarith [hq.2.2.1]
    have hexp : ψ q = Real.exp (-(S.delta e) * z.2.val) := by
      rw [← hz]
      exact (hOld.1.2.2.2 e z ht hp).trans (if_pos trivial)
    rw [hexp]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hnl (neg_nonpos.mpr (hδ e).le))

  have hMem (j : ℕ) : MemLp (coeff j) 2 μ := by
    obtain ⟨C,hC,hCoeffj⟩ := hCoeff j
    let I := (Fin (CovariantSobolev.tensorRank 0 j) → Fin 4) × Fin ASDDomains.coefficientDimension
    refine geomStrips (coeff j) (hMeas j) B hB hFinite (hBound j) strips hs M0 hM hMass
      S.delta hδ (∑ _ : I, C) (Finset.sum_nonneg (fun _ _ => hC.le)) ?_ hCov
    intro e n q hq
    refine (l2_product_norm_le_sum (coeff j q)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro i _
    let v := fun l => CovariantSobolev.metricFrame g q (i.1 l)
    let Z := CovariantSobolev.jetAt ad g Dref.val cR j q v
    let CF := CFCMetricReadout.originalFiberIsometry (V := Adj) ad q basis
    have hz : Z = originalRealScalarJet g ψ hw j q v • J q 0 :=
      (congrFun (hEq j q hq.1) v).trans
        (productJet S hGeom J hJ ψ hw q (fun k => hPara k q hq.1) j v)
    have hpos : 0 < ψ q := (hOld.1.2.1 q).1
    let t := originalRealScalarJet g ψ hw j q v
    have ht : ‖t‖ ≤ C * ψ q := by
      have hb : ‖(ψ q)⁻¹ * t‖ ≤ C := ((hCoeffj i.1).2.2.1 q).1
      rw [norm_mul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_eq_div] at hb
      exact (div_le_iff₀ hpos).mp hb
    change ‖(1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad basis q Z i.2‖ ≤ _
    rw [one_mul]
    change ‖CF Z i.2‖ ≤ _
    refine (PiLp.norm_apply_le (CF Z) i.2).trans ?_
    rw [CF.norm_map, hz, norm_smul, hUnit, mul_one]
    exact ht.trans (mul_le_mul_of_nonneg_left (hRate e n q hq) hC.le)
  exact ⟨⟨⟨cR,hSmooth,fun i => hMem i.val⟩, hCover⟩,rfl⟩


/-- The actual Cartan generator and the first coordinate of its original
Coulomb target. Only the two exterior regions use the common comparison
weight; the core and its measured jets retain the original weight. -/
theorem the_original_parallel_cartan_axis_enters_its_same_scalar_target :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let basis := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let Read := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q basis
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    let AdjMap := ad →L[ℝ] ad
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad Adj a).symmL ℝ q))) →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (n : ASDSectors.IntegerClass disk)
      (L : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => pr p.val (s p)) q v = pr q.val (U.val.val s q v)) →
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace μ m),
    (Y : Set _) = ASDLinearization.TargetSet E S.adjoint S.atlas g μ Aref Dref m →
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    ∃ (J : ASDAdjoint.CovariantTensor E 0)
      (c₀ : ASDLinearization.ScalarCore E S.adjoint S.atlas g μ Aref Dref m) (c : Y),
      (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) ∧
      CovariantSobolev.SmoothTensor ad J ∧ ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 J ∧
      (∀ q, ‖J q 0‖ = 1) ∧ (∀ q, 0 < φ q) ∧ ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ ∧
      c₀.val.val = (fun q => φ q • J q) ∧
      c.val = WithLp.toLp 2 (ASDDomains.jetMap E S.adjoint S.atlas g μ Aref.val.val Dref 0 (m-1) c₀, 0) ∧
      (∀ (q : P) (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => J p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (b q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) := by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref ad basis Adj Read Tan TanMap
    fixedTan hTan AdjMap hAdj hAb hWeight a U n L e pr hN hpar Y hY b hrep hA
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P

  obtain ⟨J,hAct,hJ,hOrb,hUnit,hFlat,hParallel⟩ :=
    sectorAxis S hGeom hTan hAdj hAb hWeight a U n L e hN hpar b hrep hA
  obtain ⟨c₀,hc₀⟩ := weightedSectorJet S hGeom hTan hAdj hWeight J hJ hOrb hUnit hFlat
  obtain ⟨_,CY,_,hCY,_⟩ :=
    (OriginalASDSourceAndSelfDualTargetHaveTheirExactClosedCarriers.the_original_asd_source_and_self_dual_target_have_their_exact_closed_carriers
      S).1 m
  have hz : (0 : ASDLinearization.TargetSpace μ m) ∈
      ASDLinearization.TargetCoreSet E S.adjoint S.atlas g μ Aref Dref m := by
    rw [← hCY]
    exact CY.zero_mem
  obtain ⟨_,b₂,F,hz₂,hF⟩ := hz
  have hz' : (0 : ASDDomains.JetSpace μ 2 (m-1)) =
      ASDDomains.jetMap E S.adjoint S.atlas g μ Aref.val.val Dref 2 (m-1) b₂ :=
    congrArg (fun v : ASDLinearization.TargetSpace μ m => (WithLp.ofLp v).2) hz₂
  let c : ASDLinearization.TargetSpace μ m := WithLp.toLp 2
    (ASDDomains.jetMap E S.adjoint S.atlas g μ Aref.val.val Dref 0 (m-1) c₀,0)
  have hc : c ∈ (Y : Set _) := by
    rw [hY]
    refine subset_closure (show c ∈ ASDLinearization.TargetCoreSet E S.adjoint S.atlas g μ Aref Dref m from ?_)
    refine ⟨c₀,b₂,F,?_,hF⟩
    dsimp only [c]
    rw [hz']
  exact ⟨J,c₀,⟨c,hc⟩,hAct,hJ,hOrb,hUnit,fun q => (hWeight.1.2.1 q).1,hWeight.1.1,
    hc₀,rfl,hParallel⟩

end KnotHolonomy.ProofExecution20261113.OriginalCartanAxisHasItsActualScalarTarget
