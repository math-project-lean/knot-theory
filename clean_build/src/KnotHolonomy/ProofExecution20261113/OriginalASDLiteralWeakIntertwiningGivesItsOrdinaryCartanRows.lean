import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalGaugeCurvatureAndASDGraph

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 340000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLiteralWeakIntertwiningGivesItsOrdinaryCartanRows
universe u

private theorem ae_on_open_from_compacts {O : Set (Model 4)} (hO : IsOpen O)
    {q : Model 4 → Prop}
    (h : ∀ C : Set (Model 4), IsCompact C → C ⊆ O → ∀ᵐ z ∂volume.restrict C, q z) :
    ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ O → q z := by
  let _ : LocallyCompactSpace O := hO.locallyCompactSpace
  obtain ⟨K,hK,hUnion⟩ := SigmaCompactSpace.exists_compact_covering (X := O)
  let C (n : ℕ) := Subtype.val '' K n
  have hC (n : ℕ) : IsCompact (C n) := (hK n).image continuous_subtype_val
  have hCO (n : ℕ) : C n ⊆ O := by
    rintro z ⟨p,_,rfl⟩
    exact p.property
  have hPart (n : ℕ) : ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ C n → q z :=
    (ae_restrict_iff' (hC n).measurableSet).mp (h (C n) (hC n) (hCO n))
  filter_upwards [ae_all_iff.mpr hPart] with z hz hmem
  have hu : (⟨z,hmem⟩ : O) ∈ ⋃ n, K n := by rw [hUnion]; exact mem_univ _
  obtain ⟨n,hn⟩ := mem_iUnion.mp hu
  exact hz n ⟨⟨z,hmem⟩,hn,rfl⟩


section RealOriginalFrameOps

open CovariantSobolev

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W]

private def conjugateReal (F : V ≃ₗᵢ[ℂ] W) (A : V →L[ℂ] V) : W →L[ℝ] W :=
  (F.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
    ((A.restrictScalars ℝ).comp
      (F.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ))

private theorem conjugateReal_apply (F : V ≃ₗᵢ[ℂ] W) (A : V →L[ℂ] V) (x : W) :
    conjugateReal F A x = F (A (F.symm x)) := rfl

private theorem conjugateReal_injective (F : V ≃ₗᵢ[ℂ] W) :
    Function.Injective (conjugateReal F) := by
  intro A B h
  ext x : 1
  apply F.injective
  have hread := DFunLike.congr_fun h (F x)
  simpa only [conjugateReal_apply, F.symm_apply_apply] using hread

private theorem conjugateReal_mul (F : V ≃ₗᵢ[ℂ] W) (A B : V →L[ℂ] V) :
    conjugateReal F (A*B) = conjugateReal F A * conjugateReal F B := by
  ext x : 1
  change F (A (B (F.symm x))) = F (A (F.symm (F (B (F.symm x)))))
  rw [F.symm_apply_apply]

private theorem conjugateReal_add (F : V ≃ₗᵢ[ℂ] W) (A B : V →L[ℂ] V) :
    conjugateReal F (A+B) = conjugateReal F A + conjugateReal F B := by
  ext x : 1
  change F (A (F.symm x) + B (F.symm x)) = F (A (F.symm x)) + F (B (F.symm x))
  rw [map_add]

private theorem conjugateReal_sub (F : V ≃ₗᵢ[ℂ] W) (A B : V →L[ℂ] V) :
    conjugateReal F (A-B) = conjugateReal F A - conjugateReal F B := by
  ext x : 1
  change F (A (F.symm x) - B (F.symm x)) = F (A (F.symm x)) - F (B (F.symm x))
  rw [map_sub]

end RealOriginalFrameOps

section FixedOriginalFrame

open CovariantSobolev
open private actualFrame frameSet frameSet_open smoothOriginalSection_surjective_at from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private smooth_test_through referenceFrameRealCoefficient reference_native_cartan_in_frame
  reference_frame_coefficients_smooth coordinateCurvature frameRead from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

variable {K : Representative} {disk : ImmersedDisk K} {Geom : Completion.Geometry disk}

set_option linter.style.haveILetI false in
private theorem actual_reference_row_in_fixed_frame
    (E : FramedSU2Bundle.{u} disk Geom) (A : ASDConfiguration.SmoothSU2Connection E)
    (F : ASDClosedGraph.TwoForm E) (hF : ASDClosedGraph.CurvatureRepresents E A.val.val F) :
    letI := Geom.ambientCharts
    letI := Geom.ambientManifold
    ∀ (a : ASDGeometry.Complement Geom),
      let e := extChartAt (𝓡 4) a
      let O := e.target ∩ e.symm ⁻¹' frameSet E a
      let Γ := referenceFrameRealCoefficient E A a e.symm
      ∀ (z : Model 4), z ∈ O → ∀ (i j : Fin 4),
      let q := e.symm z
      let W := actualFrame E a q
      let v := EuclideanSpace.basisFun (Fin 4) ℝ i
      let w := EuclideanSpace.basisFun (Fin 4) ℝ j
      coordinateCurvature Γ z v w =
        (W.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
          ((ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
            (F q ![chartFrame a z i, chartFrame a z j])).comp
            (W.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)) := by
  classical
  letI := Geom.ambientCharts
  letI := Geom.ambientManifold
  intro a e O Γ z hz i j q W v w
  have he : z ∈ e.target := hz.1
  have hOpen : IsOpen O := (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓡 4) a) (frameSet_open E a)
  have hChart : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ e.symm O :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a).mono inter_subset_left
  have hInv (x : Model 4) (hx : x ∈ O) :
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) e.symm x).IsInvertible := by
    simpa only [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ] using
      (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) hx.1)
  ext s : 1
  obtain ⟨X, hX, hXq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (chartFrame a z i)
  obtain ⟨Y, hY, hYq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (chartFrame a z j)
  obtain ⟨σ, hσ, hσq⟩ := smoothOriginalSection_surjective_at E q (W.symm s)
  have hRead := reference_native_cartan_in_frame E A a e.symm O hOpen hChart
    (fun _ hx => hx.2) hInv z hz X Y σ hX hY hσ
  have pull (Z : ASDConfiguration.VectorField (G := Geom)) (k : Fin 4)
      (hZ : Z q = chartFrame a z k) :
      _root_.VectorField.mpullback 𝓘(ℝ, Model 4) (𝓡 4) e.symm Z z =
        EuclideanSpace.basisFun (Fin 4) ℝ k := by
    let L := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
    let C := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) e.symm z
    let t := EuclideanSpace.basisFun (Fin 4) ℝ k
    have hT : C (L.symm t) = Z q := hZ.symm
    change L (C.inverse (Z q)) = t
    rw [(hInv z hz).inverse_apply_eq.mpr hT.symm, L.apply_symm_apply]
  rw [pull X i hXq, pull Y j hYq] at hRead
  unfold frameRead at hRead
  rw [hF X Y σ hX hY hσ q, hXq, hYq, hσq] at hRead
  change W (ASDAdjoint.AdjointFiber.toEnd _ (F q ![chartFrame a z i,chartFrame a z j]) (W.symm s)) =
    coordinateCurvature Γ z v w (W (W.symm s)) at hRead
  rw [W.apply_symm_apply] at hRead
  exact hRead.symm

private theorem affine_curvature_row_algebra {R : Type*} [Ring R]
    (ri rj ai aj dri drj qi qj conn : R) :
    (dri + qi + conn - (ri * aj - aj * ri)) -
      (drj + qj + conn - (rj * ai - ai * rj)) +
      (ri + ai) * (rj + aj) - (rj + aj) * (ri + ai) =
    (dri - drj + ri * rj - rj * ri) + (qi - qj) + ai * aj - aj * ai := by
  simp only [add_mul, mul_add]
  abel

end FixedOriginalFrame


open KnotHolonomy.ProofExecution20261113 CovariantSobolev ContinuousLinearMap
open private actualFrame frameSet frameSet_open from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private referenceFrameRealCoefficient referenceFrameCoefficient reference_frame_coefficients_smooth
  derivative_of_evaluated_linear_coefficient restrict_complex_cartan_coefficient complexCartanCoefficient
  coordinateCurvature from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private first_metric_read_injective from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private originalCompactChart_aeFromMetricVolume from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads

set_option maxHeartbeats 1800000 in
set_option linter.style.haveILetI false in
theorem the_same_original_weak_intertwining_supplies_its_actual_ordinary_cartan_rows :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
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
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI := E.bundle.normedFiber;
  letI := E.bundle.hermitianFiber;
  letI := E.bundle.realNormedFiber;
  letI := E.bundle.scalarTower;
  letI := E.bundle.totalTopology;
  letI := E.bundle.fiberBundle;
  letI := E.bundle.complexVectorBundle;
  letI := E.bundle.realVectorBundle;
  letI := E.bundle.smoothVectorBundle;
  let m := S.order;
  let L := ASDSectors.SU2Model →L[ℝ] ASDSectors.SU2Model;
  let Δ (i : Fin 4) (f : Model 4 → L) (z : Model 4) :=
    fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i);
  let TForm := ASDClosedGraph.TwoForm E;
  let Phys (x : S.Configuration) (A : ASDAdjoint.CovariantTensor E 1) :=
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1) x A;
  let First (A : ASDAdjoint.CovariantTensor E 1) (dA : ASDAdjoint.CovariantTensor E 2) :=
    CovariantWeakSobolev.WeakCovariantDerivative ad g Dref.val ASDDomains.coefficientBasis A dA;
  ∀ (x y : S.Configuration) (u : S.Gauge),
    ASDWeightedGauge.Intertwines E H S.atlas g μ m J S.reference Dref S.nativeEnd (fun _ => 1) u x y →
    ∃ (T : ASDWeightedGauge.WeakJets E m) (hm : 0 < m),
      ASDWeightedGauge.WeakJetRealization E H g μ Aref S.nativeEnd m u.val.1 u.val.2 T ∧
      ∀ (A B : ASDAdjoint.CovariantTensor E 1) (dA dB : ASDAdjoint.CovariantTensor E 2)
        (Fref Fa Fb : TForm),
        Phys x A → Phys y B → First A dA → First B dB →
        ASDClosedGraph.CurvatureRepresents E Aref Fref →
        ASDClosedGraph.WeakCurvatureIdentity E μ A dA Fref Fa →
        ASDClosedGraph.WeakCurvatureIdentity E μ B dB Fref Fb →
        ∀ c : P,
        let e := extChartAt (𝓡 4) c;
        let q := e.symm;
        let O := e.target ∩ q ⁻¹' ((Subtype.val ⁻¹'
          KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame.frameDomain E c.val) ∩
          (trivializationAt ad (ASDAdjoint.Fiber E) c).baseSet ∩
          (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) c).baseSet);
        let W := fun x : P =>
          KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame.localUnitaryFrame E c.val x.val;
        let X := chartFrame c;
        let read (z : Model 4) (B : E.Fiber (q z) →L[ℂ] E.Fiber (q z)) : L :=
          ((W (q z)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
            ((B.restrictScalars ℝ).comp
              ((W (q z)).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ));
        let r (i : Fin 4) (z : Model 4) : L :=
          (LinearMap.toContinuousLinearMap
            ((((EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.constr ℂ))
              (fun j => W (q z) (Aref
                (fun y : P => (W y).symm (EuclideanSpace.basisFun (Fin 2) ℂ j))
                (q z) (X z i))))).restrictScalars ℝ;
        let a (Q : ASDAdjoint.CovariantTensor E 1) (j : Fin 4) (z : Model 4) :=
          read z (ASDAdjoint.AdjointFiber.toEnd _ (Q (q z) ![X z j]));
        let d (dQ : ASDAdjoint.CovariantTensor E 2) (i j : Fin 4) (z : Model 4) :=
          read z (ASDAdjoint.AdjointFiber.toEnd _ (dQ (q z) ![X z i,X z j]));
        let b Q (i j : Fin 4) (z : Model 4) :=
          ∑ k : Fin 4, CovariantSobolev.christoffel g c z k i j • a Q k z;
        let connection Q (j : Fin 4) (z : Model 4) := r j z + a Q j z;
        let first Q dQ (i j : Fin 4) (z : Model 4) :=
          Δ i (r j) z + d dQ i j z + b Q i j z - (r i z * a Q j z - a Q j z * r i z);
        let U (z : Model 4) := read z (u.val.1.map (q z)).toContinuousLinearMap;
        let D (i : Fin 4) (z : Model 4) :=
          read z (ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1,by omega⟩ (q z) ![X z i]));
        let du (i : Fin 4) (z : Model 4) := D i z - (r i z * U z - U z * r i z);
        let row (F : TForm) (i j : Fin 4) (z : Model 4) :=
          read z (ASDAdjoint.AdjointFiber.toEnd _ (F (q z) ![X z i,X z j]));
        let curl Q dQ (i j : Fin 4) (z : Model 4) :=
          first Q dQ i j z - first Q dQ j i z
            + connection Q i z * connection Q j z - connection Q j z * connection Q i z;
        (∀ i, ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ O →
          connection B i z * U z + du i z = U z * connection A i z) ∧
        (∀ i j, ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ O →
          curl A dA i j z = row Fa i j z ∧ curl B dB i j z = row Fb i j z) ∧
        (∀ i j, ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ O →
          (row Fb i j z * U z = U z * row Fa i j z) →
          ASDAdjoint.AdjointFiber.toEnd _ (Fb (q z) ![X z i,X z j]) * (u.val.1.map (q z)).toContinuousLinearMap =
            (u.val.1.map (q z)).toContinuousLinearMap * ASDAdjoint.AdjointFiber.toEnd _ (Fa (q z) ![X z i,X z j])) := by

  classical
  intro K disk ν omega S G P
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
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad hGeom H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  intro m L Δ TForm Phys First x y u hInter
  obtain ⟨A₀,B₀,T,hA₀,hB₀,hT,hm,hPoint⟩ := hInter
  refine ⟨T,hm,hT,?_⟩
  intro A B dA dB Fref Fa Fb hA hB _ _ hRef hFa hFb
  have hAesame (p : S.Configuration) (Q R : ASDAdjoint.CovariantTensor E 1)
      (hQ : Phys p Q) (hR : Phys p R) : ∀ᵐ q ∂μ, Q q = R q := by
    let b := ASDDomains.coefficientBasis
    have he : CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) Q =ᵐ[μ]
        CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) R :=
      Filter.EventuallyEq.trans hQ (Filter.EventuallyEq.symm hR)
    filter_upwards [he] with z hz
    apply first_metric_read_injective g b z
    exact (unweighted_tensor_readout b g Q z).symm.trans
      (hz.trans (unweighted_tensor_readout b g R z))
  let Tan := TangentSpace (𝓡 4) (M := P)
  let pointInter (q : P) : Prop :=
    ∀ (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1,by omega⟩ q (fun _ => v)) s +
        ASDAdjoint.AdjointFiber.toEnd _ (B q (fun _ => v)) (u.val.1.map q s) =
        u.val.1.map q (ASDAdjoint.AdjointFiber.toEnd _ (A q (fun _ => v)) s)
  have hNative : ∀ᵐ q ∂μ, pointInter q := by
    filter_upwards [hAesame x A A₀ hA hA₀, hAesame y B B₀ hB hB₀, hPoint hm]
      with q hAA hBB hq
    intro v s
    rw [hAA,hBB]
    exact hq v s
  intro c e q O W X read r a d b connection first U D du row curl
  have hOpen : IsOpen O :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) c).isOpen_inter_preimage
      (isOpen_extChartAt_target c)
      (((frameSet_open E c).inter
        (trivializationAt ad (ASDAdjoint.Fiber E) c).open_baseSet).inter
        (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) c).open_baseSet)
  have move (p : P → Prop) (hp : ∀ᵐ x ∂μ, p x) :
      ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ O → p (q z) := by
    apply ae_on_open_from_compacts hOpen
    intro C hC hs
    exact originalCompactChart_aeFromMetricVolume G g μ hGeom.volume c C hC
      (fun z hz => (hs hz).1) p hp
  refine ⟨?_,?_,?_⟩
  · intro i
    filter_upwards [move pointInter hNative] with z hz hzO
    let d₀ := ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1,by omega⟩ (q z) ![X z i])
    let a₀ := ASDAdjoint.AdjointFiber.toEnd _ (A (q z) ![X z i])
    let b₀ := ASDAdjoint.AdjointFiber.toEnd _ (B (q z) ![X z i])
    let u₀ := (u.val.1.map (q z)).toContinuousLinearMap
    have h₀ : d₀ + b₀ * u₀ = u₀ * a₀ := by
      ext s : 1
      have hargs : (fun _ : Fin 1 => X z i) = ![X z i] := by
        funext k
        fin_cases k
        rfl
      have hp := hz hzO (X z i) s
      change
        ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1,by omega⟩ (q z) (fun _ : Fin 1 => X z i)) s +
        ASDAdjoint.AdjointFiber.toEnd _ (B (q z) (fun _ : Fin 1 => X z i)) (u₀ s) =
          u₀ (ASDAdjoint.AdjointFiber.toEnd _ (A (q z) (fun _ : Fin 1 => X z i)) s) at hp
      rw [hargs] at hp
      change d₀ s + b₀ (u₀ s) = u₀ (a₀ s)
      exact hp
    have h₁ := congrArg (conjugateReal (W (q z))) h₀
    rw [conjugateReal_add,conjugateReal_mul,conjugateReal_mul] at h₁
    have h₂ : D i z + a B i z * U z = U z * a A i z := h₁
    change (r i z + a B i z) * U z + (D i z - (r i z * U z - U z * r i z)) =
      U z * (r i z + a A i z)
    calc
      _ = U z * r i z + (D i z + a B i z * U z) := by
        rw [add_mul]
        abel
      _ = _ := by rw [h₂,mul_add]
  · intro i j
    let O₀ := e.target ∩ q ⁻¹' frameSet E c
    have hO₀ : IsOpen O₀ :=
      (continuousOn_extChartAt_symm (I := 𝓡 4) c).isOpen_inter_preimage
        (isOpen_extChartAt_target c) (frameSet_open E c)
    have hOO : O ⊆ O₀ := fun _ hz => ⟨hz.1,hz.2.1.1⟩
    let v (k : Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ k
    let Γ := referenceFrameRealCoefficient E S.reference c q
    let Γc := referenceFrameCoefficient E S.reference c q
    let Real := ContinuousLinearMap.restrictScalarsL ℂ SU2Model SU2Model ℝ ℝ
    have hΓc : ContDiffOn ℝ ∞ Γc O₀ :=
      reference_frame_coefficients_smooth E S.reference c q O₀ hO₀
        ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) c).mono inter_subset_left)
        (fun _ hz => hz.2)
    have hRefRow (z : Model 4) (hz : z ∈ O) :
        Δ i (r j) z - Δ j (r i) z + r i z * r j z - r j z * r i z = row Fref i j z := by
      have hdz : DifferentiableAt ℝ Γc z :=
        ((hΓc z (hOO hz)).contDiffAt (hO₀.mem_nhds (hOO hz))).differentiableAt (by simp)
      have hd (k l : Fin 4) :
          Δ k (r l) z = Real ((fderiv ℝ Γc z (v k)) (v l)) :=
        derivative_of_evaluated_linear_coefficient Real Γc z (v k) (v l) hdz
      calc
        _ = (complexCartanCoefficient Γc z (v i) (v j)).restrictScalars ℝ := by
          rw [hd i j,hd j i]
          rfl
        _ = coordinateCurvature Γ z (v i) (v j) :=
          restrict_complex_cartan_coefficient Γc z (v i) (v j) hdz
        _ = _ := actual_reference_row_in_fixed_frame E S.reference Fref hRef c z (hOO hz) i j
    have sameCurl (Q : ASDAdjoint.CovariantTensor E 1) (dQ : ASDAdjoint.CovariantTensor E 2)
        (F : TForm) (hF : ASDClosedGraph.WeakCurvatureIdentity E μ Q dQ Fref F) :
        ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ O → curl Q dQ i j z = row F i j z := by
      let pt (p : P) := ∀ (v w : Tan p) (s : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd _ (F p ![v,w]) s =
          ASDAdjoint.AdjointFiber.toEnd _ (Fref p ![v,w]) s +
          ASDAdjoint.AdjointFiber.toEnd _ (dQ p ![v,w] - dQ p ![w,v]) s +
          ASDAdjoint.AdjointFiber.toEnd _ (Q p ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (Q p ![w]) s) -
          ASDAdjoint.AdjointFiber.toEnd _ (Q p ![w]) (ASDAdjoint.AdjointFiber.toEnd _ (Q p ![v]) s)
      filter_upwards [move pt hF] with z hz hzO
      have hLC : b Q j i z = b Q i j z := by
        unfold b
        apply Finset.sum_congr rfl
        intro k _
        rw [ChartLeviCivita.christoffel_lower_symmetric g c z k j i]
      have halg : curl Q dQ i j z =
          (Δ i (r j) z - Δ j (r i) z + r i z * r j z - r j z * r i z) +
            (d dQ i j z - d dQ j i z) + a Q i z * a Q j z - a Q j z * a Q i z := by
        unfold curl first connection
        rw [hLC]
        exact affine_curvature_row_algebra (r i z) (r j z) (a Q i z) (a Q j z)
          (Δ i (r j) z) (Δ j (r i) z) (d dQ i j z) (d dQ j i z) (b Q i j z)
      rw [halg,hRefRow z hzO]
      symm
      change conjugateReal (W (q z)) _ = conjugateReal (W (q z)) _ +
        (conjugateReal (W (q z)) _ - conjugateReal (W (q z)) _) +
        conjugateReal (W (q z)) _ * conjugateReal (W (q z)) _ -
          conjugateReal (W (q z)) _ * conjugateReal (W (q z)) _
      rw [← conjugateReal_mul, ← conjugateReal_mul, ← conjugateReal_sub, ← conjugateReal_add,
        ← conjugateReal_add, ← conjugateReal_sub]
      apply congrArg (conjugateReal (W (q z)))
      ext s : 1
      exact hz hzO (X z i) (X z j) s
    filter_upwards [sameCurl A dA Fa hFa,sameCurl B dB Fb hFb] with z hza hzb hz
    exact ⟨hza hz,hzb hz⟩
  · intro i j
    apply Filter.Eventually.of_forall
    intro z _ hz
    apply conjugateReal_injective (W (q z))
    rw [conjugateReal_mul,conjugateReal_mul]
    exact hz

end KnotHolonomy.ProofExecution20261113.OriginalASDLiteralWeakIntertwiningGivesItsOrdinaryCartanRows
