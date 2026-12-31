import KnotHolonomy.ProofExecution20261113.OriginalCartanAxisHasItsActualScalarTarget
import KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
import KnotHolonomy.ProofExecution20261113.OriginalMeasuredReferenceRowsAndBothEndsBeforeAnySolution
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceHasItsActualFiniteJetEnergy
import KnotHolonomy.ProofExecution20261113.OriginalTwoSmoothTangentSlotsGiveTheWholeAlternatingChartReading
import KnotHolonomy.ProofExecution20261113.OriginalTheSupportedAxisCoefficientAndItsLiftAreSmoothOnTheComplement
import KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSourcesNeedNoAdditionalSupportForTheWeightedCorrection
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open scoped Bundle MatrixOrder
open private originalFiberSmooth smoothOriginalSection_surjective_at from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private splitSectionSmooth splitLift from
  KnotHolonomy.ProofExecution20261113.OriginalCartanAxisHasItsActualScalarTarget
open LeviCivitaSmooth
open private smooth_components from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalTimeWedgesLiftSmoothlyAcrossTheEntireAxis
open private smooth_pairing from
  KnotHolonomy.ProofExecution20261113.OriginalTheSupportedAxisCoefficientAndItsLiftAreSmoothOnTheComplement

namespace KnotHolonomy.ProofExecution20261113.OriginalOneParallelReferenceProvidesAllSixPhysicalScalarRows

universe u

private theorem the_reference_axis_and_every_diagonal_correction_use_the_given_split :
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
    let E := S.bundle
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let _Adj := ASDAdjoint.Fiber E
    let Tan := TangentSpace (𝓡 4) (M := P)
    ∀ (L : ASDSectors.LineSector.{u} disk G (fun _ => -(0 : ℤ)))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        Aref.val.val (fun p => pr p.val (s p)) q v = pr q.val (Aref.val.val s q v)) →
    ∀ j₀ : ∀ q : P, ASDAdjoint.Fiber E q,
      (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (j₀ q) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    ∃ J : ASDAdjoint.CovariantTensor E 0, (∀ q, J q 0 = j₀ q) ∧
      CovariantSobolev.SmoothTensor ad J ∧ ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 J ∧
      (∀ (q : P) (v : Tan q), Dref.val (fun p => J p 0) q v = 0) ∧
    ∀ (β : ASDAdjoint.CovariantTensor E 1) (α : ∀ q : P, Tan q →L[ℝ] ℝ),
      CovariantSobolev.SmoothTensor ad β →
      (∀ q (v : Tan q), β q ![v] = α q v • j₀ q) →
      ∃ U : ASDConfiguration.SmoothSU2Connection E,
        U.val.val = ASDAdjoint.addToConnection E Aref.val.val β ∧
        (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
          ∀ (q : P) (v : Tan q),
            U.val.val (fun p => pr p.val (s p)) q v = pr q.val (U.val.val s q v)) ∧
        Nonempty (ASDAdjoint.NativeAdjointConnection E S.adjoint
          (ASDAdjoint.addToConnection E Aref.val.val β)) := by
  classical
  intro K disk ν omega S hGeom G P E Dref Aref ad Adj Tan L e pr hN hpar j₀ hact
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  let _ := originalFiberSmooth E
  obtain ⟨p,X,hread,hproj,hrank,hx,hdiff,hSmooth,hN',hend⟩ :=
    OriginalCompatibleSplitHasItsActualReferenceDerivative.the_same_original_compatible_split_has_its_actual_reference_derivative
      S L.toFramedLine e hN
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
  have hp (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s)
      (q : P) (v : Tan q) :
      Aref.val.val (fun y => p y (s y)) q v = p q (Aref.val.val s q v) := by
    have hfun : (fun y => p y (s y)) = (fun y : P => (show E.Fiber y from pr y.val (s y))) :=
      funext fun y => hread y _
    rw [hfun,hread]
    exact hpar s hs q v
  have hX0 (q : P) (v : Tan q) : X q v = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨s,hs,hsq⟩ := smoothOriginalSection_surjective_at E q w
    rewrite [← hsq,← hdiff s hs q v,hp s hs,sub_self]
    rfl
  have hJ₀ : ∀ q, J q 0 = j₀ q := by
    intro q
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro w
    change Complex.I • ((2 : ℂ) • p q w - w) = ASDAdjoint.AdjointFiber.toEnd _ (j₀ q) w
    rewrite [hact,hread]
    rfl
  refine ⟨J,hJ₀,hJ,hOrb,?_,?_⟩
  · intro q v
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨s,hs,hsq⟩ := smoothOriginalSection_surjective_at E q w
    change ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) w = 0
    rw [← hsq,Dref.property.2 T s hT hs]
    change Aref.val.val (fun x => j x (s x)) q v - j q (Aref.val.val s q v) = 0
    have he := hj₀ s hs q v
    rw [(h₀ q (hX0 q)).2 _ v,(h₀ q (hX0 q)).2 _ v] at he
    exact sub_eq_zero.mpr he
  intro β α hβ haxis
  obtain ⟨U,_,_,hU,_,_,_,_⟩ :=
    OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature.the_same_smooth_adjoint_correction_has_its_actual_native_curvature
      S β hβ
  refine ⟨U,hU,?_,?_⟩
  · intro s hs q v
    have hfun : (fun y => p y (s y)) = (fun y : P => (show E.Fiber y from pr y.val (s y))) :=
      funext fun y => hread y _
    refine Eq.trans ?_ (hread q (U.val.val s q v))
    rw [← hfun,hU,ASDAdjoint.addToConnection_apply,ASDAdjoint.addToConnection_apply,
      hp s hs q v,map_add]
    apply congrArg (p q (Aref.val.val s q v) + ·)
    have hv : (fun _ : Fin 1 => v) = ![v] := by funext i; fin_cases i; rfl
    rw [hv,haxis,← hJ₀]
    change (α q v : ℂ) • (j q (p q (s q))) = p q ((α q v : ℂ) • j q (s q))
    rw [map_smul]
    apply congrArg (fun w : E.Fiber q => (α q v : ℂ) • w)
    change Complex.I • ((2 : ℂ) • p q (p q (s q)) - p q (s q)) =
      p q (Complex.I • ((2 : ℂ) • p q (s q) - s q))
    rw [map_smul,map_sub,map_smul]
  · rw [← hU]
    exact ⟨NativeAdjointConnectionConstruction.nativeAdjointConnection E S.adjoint U⟩

theorem the_actual_reference_has_every_scalar_chart_and_all_six_physical_l2_rows :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let _J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let _Dref := S.nativeAdjoint;
  let _b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let _Adj := ASDAdjoint.Fiber E;
  let _Tan := TangentSpace (𝓡 4) (M := P);
  Measured S →
  let μ := S.measure;
  0 < ν → ActualFlatNormalConvention S → S.BoundaryIsFlat →
  let V₂ := EuclideanSpace ℝ (Fin 6)
  let H₂ := Lp V₂ 2 μ
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  ∀ (j : ASDAdjoint.CovariantTensor E 0) (γ : Forms),
    CovariantSobolev.SmoothTensor ad j → (∀ q : P, ‖j q 0‖ = 1) →
    let F : ASDClosedGraph.TwoForm E := fun q => (γ q).smulRight (j q 0)
    ASDClosedGraph.CurvatureRepresents E Aref F →
        let c := fun p : P => extChartAt (𝓡 4) p;
        let D : ∀ (p : P) (z : Model 4), Model 4 →L[ℝ] TangentSpace (𝓡 4) ((c p).symm z) :=
          fun p z => mfderivWithin (𝓡 4) (𝓡 4) (c p).symm (c p).target z;
  (∀ p : P, ContDiffOn ℝ ∞ (fun w =>
    (γ ((c p).symm w)).compContinuousLinearMap (D p w)) (c p).target) ∧
    ∃ f : H₂, ⇑f =ᵐ[μ] readZero γ := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref b ad hGeom Adj Tan hMeas μ hν hNormal hFlat V₂ H₂ Forms e readZero
    j γ hj hu F hCurv c D
  obtain ⟨Fref,_,unique,hSm,_,_,_,hJet⟩ :=
    OriginalASDFlatReferenceHasItsActualFiniteJetEnergy.the_same_original_flat_reference_curvature_has_all_native_finite_jets
      S hν hGeom hNormal hFlat hMeas.1
  have he : F = Fref := unique F hCurv
  rw [← he] at hSm hJet
  let H : ASDAdjoint.CovariantTensor E 2 := fun q => (F q).toContinuousMultilinearMap
  constructor
  · intro p
    apply smooth_components
    intro i
    have hf : ContDiffOn ℝ ∞ (fun w =>
        γ ((c p).symm w) (fun r => chartFrame p w (i r))) (c p).target := by
      let U := (c p).source
      have hU : IsOpen U := isOpen_extChartAt_source (I := 𝓡 4) p
      let Y := fun r : Fin 2 =>
        nativeChartCoordinateField (𝓡 4) p (EuclideanSpace.basisFun (Fin 4) ℝ (i r))
      have hY (r : Fin 2) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
          (fun q => (⟨q,Y r q⟩ : TangentBundle (𝓡 4) P)) U :=
        fun q hq => (coordinateField_smoothAt p _ hq).contMDiffWithinAt
      have hHY := (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J H).mp
        hSm U hU Y hY
      have hjY := (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J j).mp
        hj U hU (fun _ => (0 : ∀ q : P, Tan q)) (fun r => Fin.elim0 r)
      intro z hz
      have hx : (c p).symm z ∈ U := (c p).map_target hz
      let q := (c p).symm z
      have hxj : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
          (fun x => (⟨x,j x 0⟩ : TotalSpace ad Adj)) q :=
        (hjY q hx).contMDiffAt (hU.mem_nhds hx)
      have hxH := (hHY q hx).contMDiffAt (hU.mem_nhds hx)
      have hp := smooth_pairing S q (fun x => j x 0) (fun x => H x (fun r => Y r x)) hxj hxH
      have hs : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞
          (fun x => γ x (fun r => Y r x)) ((c p).symm z) := by
        apply hp.congr_of_eventuallyEq
        filter_upwards with x
        change γ x (fun r => Y r x) = ⟪j x 0,γ x (fun r => Y r x) • j x 0⟫_ℝ
        rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
      have ho : IsOpen (c p).target := isOpen_extChartAt_target (I := 𝓡 4) p
      have hc := (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) p z hz).contMDiffAt
        (ho.mem_nhds hz)
      have hd := (hs.comp z hc).contDiffAt
      apply (hd.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [ho.mem_nhds hz] with w hw
      apply congrArg (γ ((c p).symm w))
      funext r
      exact (nativeChartCoordinateField_inverseChart (𝓡 4) p _ hw).symm
    apply hf.congr
    intro w hw
    dsimp only [D]
    rewrite [mfderivWithin_of_mem_nhds ((isOpen_extChartAt_target (I := 𝓡 4) p).mem_nhds hw)]
    rfl
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
  let z : P → Z := fun q => CFCMetricReadout.originalTensorReadout
    (V := Adj) (p := 0) ad g q b (j q)
  have hzm : AEStronglyMeasurable z μ := by
    letI : MeasurableSpace Z := borel Z
    letI : BorelSpace Z := ⟨rfl⟩
    have h : Measurable (CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) j 0) :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S (fun a => (hMeas.1 a).1) (fun a => (hMeas.1 a).2.2.2) 0 j hj
        (fun _ => 1) measurable_const 0
    exact h.aestronglyMeasurable.congr (Eventually.of_forall fun q =>
      actual_original_native_zero_jet_readout S 0 j q)
  have hzn (q : P) : ‖z q‖ = 1 := by
    let I := CFCMetricReadout.originalFiberIsometry (V := Adj) ad q b
    let v := I (j q 0)
    have h (a : Fin 0 → Fin 4) (k : Fin ASDDomains.coefficientDimension) :
        z q (a,k) = v k := by
      have he : (fun i : Fin 0 => e q (a i)) = 0 := Subsingleton.elim _ _
      change metricFiberCoefficient ad b q (j q (fun i => e q (a i))) k = _
      rewrite [he]
      rfl
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
    simp_rw [h]
    let _ : Unique (Fin (tensorRank 0 0) → Fin 4) :=
      show Unique (Fin 0 → Fin 4) from
        ⟨⟨fun i => Fin.elim0 i⟩, fun f => funext fun i => Fin.elim0 i⟩
    rw [Fintype.sum_unique,← EuclideanSpace.real_norm_sq_eq]
    change ‖I (j q 0)‖ ^ 2 = _
    rw [I.norm_map,hu]
  let W := fun q : P => CFCMetricReadout.originalTensorReadout
    (V := Adj) (p := 2) ad g q b (H q)
  have hW : MemLp W 2 μ := MemLp.ae_eq
    (Eventually.of_forall fun q => actual_original_native_zero_jet_readout S 2 H q) (hJet 0)
  have hf : MemLp (readZero γ) 2 μ := by
    apply memLp_piLp_iff.mpr
    intro i
    let a := ![ASDGeometry.pairFirst i,ASDGeometry.pairSecond i]
    let u := fun q => readZero γ q i
    let y := fun q => u q • z q
    have hy : MemLp y 2 μ := by
      apply memLp_piLp_iff.mpr
      intro k
      refine MemLp.ae_eq (f := fun q => W q (a,k.2)) (Eventually.of_forall ?_)
        (hW.eval_piLp (a,k.2))
      intro q
      let c := CFCMetricReadout.originalFiberIsometry (V := Adj) ad q b
      have he : (fun r => e q (a r)) = ![e q (ASDGeometry.pairFirst i),
          e q (ASDGeometry.pairSecond i)] := by funext r; fin_cases r <;> rfl
      have h0 : (fun r : Fin 0 => e q (k.1 r)) = 0 := Subsingleton.elim _ _
      change c (γ q (fun r => e q (a r)) • j q 0) k.2 =
        (u q • c (j q (fun r => e q (k.1 r)))) k.2
      rewrite [he,h0,map_smul]
      rfl
    apply hy.of_le
    · apply (hzm.inner hy.aestronglyMeasurable).congr
      filter_upwards with q
      change ⟪z q,u q • z q⟫_ℝ = u q
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hzn,one_pow,mul_one]
    · filter_upwards with q
      change ‖u q‖ ≤ ‖u q • z q‖
      rw [norm_smul,hzn,mul_one]
  exact ⟨hf.toLp _,hf.coeFn_toLp⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let _J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let _Dref := S.nativeAdjoint;
  let _b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let _Adj := ASDAdjoint.Fiber E;
  let _Tan := TangentSpace (𝓡 4) (M := P);
  Measured S →
  let μ := S.measure;
  0 < ν → ActualFlatNormalConvention S → S.BoundaryIsFlat →
  let V₂ := EuclideanSpace ℝ (Fin 6)
  let H₂ := Lp V₂ 2 μ
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  ∀ (j : ASDAdjoint.CovariantTensor E 0) (γ : Forms),
    CovariantSobolev.SmoothTensor ad j → (∀ q : P, ‖j q 0‖ = 1) →
    let F : ASDClosedGraph.TwoForm E := fun q => (γ q).smulRight (j q 0)
    ASDClosedGraph.CurvatureRepresents E Aref F →
        let c := fun p : P => extChartAt (𝓡 4) p;
        let D : ∀ (p : P) (z : Model 4), Model 4 →L[ℝ] TangentSpace (𝓡 4) ((c p).symm z) :=
          fun p z => mfderivWithin (𝓡 4) (𝓡 4) (c p).symm (c p).target z;
  (∀ p : P, ContDiffOn ℝ ∞ (fun w =>
    (γ ((c p).symm w)).compContinuousLinearMap (D p w)) (c p).target) ∧
    ∃ f : H₂, ⇑f =ᵐ[μ] readZero γ := the_actual_reference_has_every_scalar_chart_and_all_six_physical_l2_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneParallelReferenceProvidesAllSixPhysicalScalarRows
