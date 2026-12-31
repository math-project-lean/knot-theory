import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceHasItsActualFiniteJetEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundedSelfDualProjectionOnItsNativeEquationSpace
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.FullContracts20261013.CobordismPerturbations

noncomputable section
open Set Filter MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113 PhysicalTangentMetric PhysicalTangent

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 17000000
set_option synthInstance.maxHeartbeats 750000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalPerturbedBodyHasItsSignedFiniteEnergy
universe u

open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private positiveMetricBasis double_pair_sum frobenius_sum norm_sq_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
open private metricOrientationSign_norm projectedRead projectedRead_memLp original_weak_selfdual_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDBoundedSelfDualProjectionOnItsNativeEquationSpace
open private metricOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout

private theorem half_pair_square (z w : ℂ) :
    4 * ‖(1/2 : ℝ) • (z + w)‖ ^ 2 =
      ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z * (starRingEnd ℂ w)).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.smul_re, Complex.smul_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    smul_eq_mul]
  ring

private theorem exact_pair_trace_split
    (M H : Fin 6 → Fin 2 → Fin 2 → ℂ)
    (hH : ∀ l i j, H l i j = (1/2 : ℝ) • (M l i j + M (ASDGeometry.complementaryPair l) i j))
    (hSkew : ∀ l i j, M l j i = -starRingEnd ℂ (M l i j)) :
    (∑ l : Fin 6, ∑ i : Fin 2, ∑ j : Fin 2,
      (M l i j * M (ASDGeometry.complementaryPair l) j i).re) =
    (∑ l : Fin 6, ∑ i : Fin 2, ∑ j : Fin 2, ‖M l i j‖ ^ 2) -
      2 * (∑ l : Fin 6, ∑ i : Fin 2, ∑ j : Fin 2, ‖H l i j‖ ^ 2) := by
  let C := ASDGeometry.complementaryPair
  let L : (Fin 6 → Fin 2 → Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun a => ∑ l, ∑ i, ∑ j, a l i j
      map_add' := by intro a b; simp only [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := by intro c a; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply] }
  let A : Fin 6 → Fin 2 → Fin 2 → ℝ := fun l i j => ‖M l i j‖ ^ 2
  let B : Fin 6 → Fin 2 → Fin 2 → ℝ := fun l i j => A (C l) i j
  let P : Fin 6 → Fin 2 → Fin 2 → ℝ := fun l i j => ‖H l i j‖ ^ 2
  let T : Fin 6 → Fin 2 → Fin 2 → ℝ := fun l i j => (M l i j * M (C l) j i).re
  have hInvol : Function.Involutive C := by
    intro l
    fin_cases l <;> rfl
  have hB : L B = L A := (⟨C,C,hInvol,hInvol⟩ : Fin 6 ≃ Fin 6).sum_comp (fun l => ∑ i, ∑ j, A l i j)
  have hEq : (4 : ℝ) • P = A + B - (2 : ℝ) • T := by
    funext l i j
    have h := half_pair_square (M l i j) (M (C l) i j)
    rw [← hH l i j] at h
    change 4 * ‖H l i j‖^2 = A l i j + B l i j - 2 * T l i j
    simp only [A, B, T, hSkew (C l) i j, mul_neg, Complex.neg_re]
    linarith only [h]
  have h := congrArg L hEq
  simp only [map_smul, map_sub, map_add, hB, smul_eq_mul] at h
  change L T = L A - 2 * L P
  linarith only [h]

private theorem adjoint_coefficient_swap
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W]
    (o : OrthonormalBasis (Fin 2) ℂ W) (a : ASDAdjoint.AdjointFiber W) (i j : Fin 2) :
    o.repr (ASDAdjoint.AdjointFiber.toEnd W a (o i)) j =
      -starRingEnd ℂ (o.repr (ASDAdjoint.AdjointFiber.toEnd W a (o j)) i) := by
  let A := ASDAdjoint.AdjointFiber.toEnd W a
  have hA : A.adjoint = -A := skewAdjoint.mem_iff.mp a.property.1
  have hC : o.repr (A.adjoint (o i)) j = starRingEnd ℂ (o.repr (A (o j)) i) := by
    simp only [OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
    exact (inner_conj_symm _ _).symm
  rw [hA] at hC
  simp only [neg_apply, map_neg, WithLp.ofLp_neg, Pi.neg_apply] at hC
  change o.repr (A (o i)) j = _
  rw [← hC, neg_neg]

private theorem pointwise_original_signed_split :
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
  let E := S.bundle
  let g := S.metricData.metric
  let ad := ASDAdjoint.AdjointModel
  let TForm := ASDClosedGraph.TwoForm E
  let VRead := CovariantSobolev.JetValue (n := 4) (r := Module.finrank ℝ ad) 2 0
  let read : TForm → P → VRead := fun F => CovariantWeakSobolev.weightedTensor ad g
    ASDDomains.coefficientBasis (fun _ => 1) (fun q => (F q).toContinuousMultilinearMap)
  let plus := ASDClosedGraph.selfDualPart E g
  let κDensity := ASDClosedGraph.curvatureKappaDensity E g
  0 < ν → S.GeometryConditions →
  ∀ (F : TForm) (q : P),
    κDensity F q = (‖read F q‖ ^ 2 - 2 * ‖read (plus F) q‖ ^ 2) / (8 * Real.pi ^ 2) := by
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
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E g ad TForm VRead read plus κDensity hν hGeom
  let Tan := TangentSpace (𝓡 4) (M := P)
  let b (q : P) := (positiveMetricBasis G g q).val
  let e (q : P) : Model 4 ≃L[ℝ] Tan q :=
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv ((b q).toBasis.map (toNative g q))
      (Equiv.refl (Fin 4))).toContinuousLinearEquiv
  let v (q : P) (i : Fin 4) : Tan q := toNative g q (b q i)
  let axis (i : Fin 4) := EuclideanSpace.single i (1 : ℝ)
  have he (q : P) (i : Fin 4) : e q (axis i) = v q i := by
    rw [show axis i = EuclideanSpace.basisFun (Fin 4) ℝ i by rw [EuclideanSpace.basisFun_apply]]
    change ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv ((b q).toBasis.map (toNative g q))
      (Equiv.refl (Fin 4))) ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i) = _
    rw [Module.Basis.equiv_apply]
    rfl
  have hGram (q : P) (i j : Fin 4) :
      g.tensor q (e q (axis i)) (e q (axis j)) = if i = j then 1 else 0 := by
    rw [he, he]
    exact (orthonormal_iff_ite.mp (b q).orthonormal i j)
  have hOrient (q : P) :
      0 < ASDGeometry.orientationForm G q (fun i => e q (axis i)) := by
    simp only [he]
    exact (positiveMetricBasis G g q).property
  let o (q : P) : OrthonormalBasis (Fin 2) ℂ (E.Fiber q) :=
    (stdOrthonormalBasis ℂ (E.Fiber q)).reindex (finCongr (by
      let f := VectorBundle.continuousLinearEquivAt ℂ SU2Model E.Fiber q
      simpa [SU2Model] using f.toLinearEquiv.finrank_eq))
  let B (F : TForm) (q : P) (l : Fin 6) : ASDAdjoint.Fiber E q :=
    F q ![e q (axis (ASDGeometry.pairFirst l)),e q (axis (ASDGeometry.pairSecond l))]
  let M (F : TForm) (q : P) (l : Fin 6) (i j : Fin 2) : ℂ :=
    (o q).repr (ASDAdjoint.AdjointFiber.toEnd _ (B F q l) (o q j)) i
  let coeff := ASDDomains.coefficientBasis
  let reader (q : P) := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    (p := 2) ad g q coeff
  have hRead (F : TForm) (q : P) :
      read F q = reader q (F q).toContinuousMultilinearMap := by
    exact unweighted_tensor_readout coeff g (fun z => (F z).toContinuousMultilinearMap) q
  have hEnergy (F : TForm) (q : P) :
      ‖read F q‖ ^ 2 = ∑ l : Fin 6, ∑ i : Fin 2, ∑ j : Fin 2, ‖M F q l i j‖ ^ 2 := by
    calc
      _ = ∑ a : Fin 2 → Fin 4, ‖F q (v q ∘ a)‖ ^ 2 := by
        rw [hRead]
        exact CFCMetricReadout.originalTensorReadout_norm_sq ad g q coeff (b q)
          (F q).toContinuousMultilinearMap
      _ = 2 * ∑ l : Fin 6, ‖F q ![v q (ASDGeometry.pairFirst l),v q (ASDGeometry.pairSecond l)]‖ ^ 2 :=
        double_pair_sum (F q) (v q)
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        simp only [M, B, he q (ASDGeometry.pairFirst l), he q (ASDGeometry.pairSecond l)]
        exact (frobenius_sum (o q) (F q ![v q (ASDGeometry.pairFirst l),v q (ASDGeometry.pairSecond l)])).symm
  intro F q
  have hKappa :=
    ((OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy.the_same_original_curvature_supplies_its_kappa_energy_and_integral_limits
      S hν hGeom).2.2.2 e o hGram hOrient).1 F q
  have hHodge :=
    (OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms.the_same_original_metric_hodge_respects_its_physical_frames_and_orbifold_two_forms
      S hν hGeom F).1 q (e q) (hGram q) (hOrient q)
  have hB (l : Fin 6) : B (plus F) q l =
      (1/2 : ℝ) • (B F q l + B F q (ASDGeometry.complementaryPair l)) := by
    change ((1/2 : ℝ) • (F q + ASDGeometry.hodgeAt G g q (F q)))
        ![e q (axis (ASDGeometry.pairFirst l)),e q (axis (ASDGeometry.pairSecond l))] = _
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply]
    exact congrArg (fun z => (1/2 : ℝ) • (B F q l + z)) (hHodge l)
  have hM (l : Fin 6) (i j : Fin 2) :
      M (plus F) q l i j =
        (1/2 : ℝ) • (M F q l i j + M F q (ASDGeometry.complementaryPair l) i j) := by
    let f := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
    let cR := (o q).repr.toLinearEquiv.restrictScalars ℝ
    let coeffMap : ASDAdjoint.Fiber E q →ₗ[ℝ] ℂ :=
      { toFun := fun a => cR (f a (o q j)) i
        map_add' := by
          intro a b
          simp only [map_add, add_apply, WithLp.ofLp_add, Pi.add_apply]
        map_smul' := by
          intro c a
          simp only [map_smul, smul_apply, WithLp.ofLp_smul, Pi.smul_apply,
            RingHom.id_apply] }
    change coeffMap (B (plus F) q l) = (1/2 : ℝ) •
      (coeffMap (B F q l) + coeffMap (B F q (ASDGeometry.complementaryPair l)))
    rw [hB, map_smul, map_add]
  have hSkew (l : Fin 6) (i j : Fin 2) :
      M F q l j i = -starRingEnd ℂ (M F q l i j) :=
    adjoint_coefficient_swap (o q) (B F q l) i j
  rw [hEnergy F q, hEnergy (plus F) q]
  exact hKappa.1.trans (congrArg (fun x : ℝ => x / (8 * Real.pi ^ 2))
    (exact_pair_trace_split (M F q) (M (plus F) q) hM hSkew))

/-- On the same original measured source, the whole original perturbed solution uses
its own weak curvature and signed charge.  The ordered two slots count each
antisymmetric pair twice and the adjoint norm includes the original half
Frobenius normalization. No vanishing of the perturbation is used. -/
def ExpectedWholeB2759 : Prop :=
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
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let μ := S.measure
  let ad := ASDAdjoint.AdjointModel
  let TForm := ASDClosedGraph.TwoForm E
  let VRead := CovariantSobolev.JetValue (n := 4) (r := Module.finrank ℝ ad) 2 0
  let read : TForm → P → VRead := fun F => CovariantWeakSobolev.weightedTensor ad g
    ASDDomains.coefficientBasis (fun _ => 1) (fun q => (F q).toContinuousMultilinearMap)
  let density := fun F q => ‖read F q‖ ^ 2 / (2 : ℝ)
  let plus := ASDClosedGraph.selfDualPart E g
  let κDensity := ASDClosedGraph.curvatureKappaDensity E g
  let normalConvention : Prop :=
    let D := S.metricData;
    letI := G.surfaceCharts;
    letI := G.surfaceManifold;
    let chartNormalFrame := fun (C : ASDGeometry.AdaptedNormalChart G)
        (p : Completion.Surface disk) (i : Fin 2) =>
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart
        (C.chart.symm (Completion.surfaceMap disk p))
        (EuclideanSpace.basisFun (Fin 4) ℝ ⟨i.val + 2, by omega⟩);
    let axisCoordinates := fun x : Model 2 =>
      x 0 • EuclideanSpace.basisFun (Fin 4) ℝ 0 +
        x 1 • EuclideanSpace.basisFun (Fin 4) ℝ 1;
    let quarterTurn := fun v : Model 2 =>
      -(v 1) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 1;
    let normalTransition := fun (C C' : ASDGeometry.AdaptedNormalChart G) (x : Model 2) =>
      ASDGeometry.normalProjection.comp
        ((fderiv ℝ (fun z => C'.chart.symm (C.chart z)) (axisCoordinates x)).comp
          ASDGeometry.normalInclusion);
    let baseTransition := fun (C C' : ASDGeometry.AdaptedNormalChart G) (x : Model 2) =>
      ASDGeometry.baseCoordinates (C'.chart.symm (C.chart (axisCoordinates x)));
    let positiveOrthogonal := fun A : Model 2 →L[ℝ] Model 2 =>
      (∀ v w, inner ℝ (A v) (A w) = inner ℝ v w) ∧
      let e := EuclideanSpace.basisFun (Fin 2) ℝ;
      (A (e 0)) 0 * (A (e 1)) 1 - (A (e 0)) 1 * (A (e 1)) 0 = 1;
    (∀ s : Completion.Surface disk,
      let C := D.normalCharts s;
      ∀ p : Completion.Surface disk, Completion.surfaceMap disk p ∈ C.chart.target →
      ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
        0 < G.surfaceOrientation.topForm p v →
        0 < G.ambientOrientation.topForm (Completion.surfaceMap disk p)
          ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap disk) p (v 0),
            mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap disk) p (v 1),
            chartNormalFrame C p 0, chartNormalFrame C p 1]) ∧
    (∀ s t : Completion.Surface disk, ∀ x : Model 2,
      axisCoordinates x ∈ (D.normalCharts s).chart.source →
      (D.normalCharts s).chart (axisCoordinates x) ∈ (D.normalCharts t).chart.target →
      let A := normalTransition (D.normalCharts s) (D.normalCharts t);
      let b := baseTransition (D.normalCharts s) (D.normalCharts t);
      positiveOrthogonal (A x) ∧ ∀ v w : Model 2,
        (fderiv ℝ A x v) w +
          (D.normalConnections t (b x) (fderiv ℝ b x v)) • quarterTurn (A x w) =
        (D.normalConnections s x v) • A x (quarterTurn w));
  0 < ν → S.GeometryConditions → normalConvention →
  S.BoundaryIsFlat → OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ (Pert : CobordismPerturbations.Data K)
    (V : ∀ side, CobordismPerturbations.SmoothGradientOutput ν (Pert.family side)),
    CobordismPerturbations.FiniteEnergyGoal S Pert V ∧
    ∀ a : CobordismPerturbations.Solution S Pert V,
      ∃ (F : TForm) (κ : ℝ),
        ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference Dref S.order a.val F ∧
        MemLp (read F) 2 μ ∧ MemLp (read (plus F)) 2 μ ∧
        Integrable (density F) μ ∧ Integrable (density (plus F)) μ ∧ Integrable (κDensity F) μ ∧
        κ = (∫ q, κDensity F q ∂μ) ∧
        ASDClosedGraph.OriginalKappaRelation E J S.atlas g μ S.reference Dref S.order a.val κ ∧
        (∀ κ', ASDClosedGraph.OriginalKappaRelation E J S.atlas g μ S.reference Dref S.order a.val κ' →
          κ' = κ) ∧
        (∀ q, density F q = (4 * Real.pi ^ 2) * κDensity F q + 2 * density (plus F) q) ∧
        (∫ q, density F q ∂μ) = (4 * Real.pi ^ 2) * κ + 2 * (∫ q, density (plus F) q ∂μ)

theorem the_same_original_perturbed_body_has_its_signed_finite_energy : ExpectedWholeB2759.{u} := by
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
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad TForm VRead read density plus κDensity normalConvention hν hGeom hNormal hFlat hFrames Pert V
  have hOrient :=
    OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume.the_actual_source_frames_measure_their_signed_hodge_volume
      S hFrames
  have hSign : AEMeasurable (metricOrientationSign G) μ := hOrient.2.2.1.aemeasurable
  have hReference :=
    OriginalASDFlatReferenceHasItsActualFiniteJetEnergy.the_same_original_flat_reference_curvature_has_all_native_finite_jets
      S hν hGeom hNormal hFlat hFrames
  obtain ⟨Fref, hFref, _, _, _, _, hFref2, _⟩ := hReference
  let X := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref
  have hX (p k : ℕ) : (X p k : Set (ASDDomains.JetSpace μ p k)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k :=
    AdjointCoreSubspace.sobolevSubmodule_carrier E J S.atlas g μ Aref Dref p k
  have hRows :=
    OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa.the_same_original_weak_curvature_has_its_native_finite_energy_and_kappa
      S hν hGeom
  obtain ⟨_, _, hValues, _⟩ := hRows.2.2.2 X hX Fref hFref hFref2
  have hPoint := pointwise_original_signed_split S hν hGeom
  have hUniq :=
    (OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy.the_same_original_curvature_supplies_its_kappa_energy_and_integral_limits
      S hν hGeom).1
  have hWitness (a : CobordismPerturbations.Solution S Pert V) :
      ∃ (F : TForm) (κ : ℝ),
        ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference Dref S.order a.val F ∧
        MemLp (read F) 2 μ ∧ MemLp (read (plus F)) 2 μ ∧
        Integrable (density F) μ ∧ Integrable (density (plus F)) μ ∧ Integrable (κDensity F) μ ∧
        κ = (∫ q, κDensity F q ∂μ) ∧
        ASDClosedGraph.OriginalKappaRelation E J S.atlas g μ S.reference Dref S.order a.val κ ∧
        (∀ κ', ASDClosedGraph.OriginalKappaRelation E J S.atlas g μ S.reference Dref S.order a.val κ' →
          κ' = κ) ∧
        (∀ q, density F q = (4 * Real.pi ^ 2) * κDensity F q + 2 * density (plus F) q) ∧
        (∫ q, density F q ∂μ) = (4 * Real.pi ^ 2) * κ + 2 * (∫ q, density (plus F) q ∂μ) := by
    let x : X 1 (S.order - 1) := ⟨a.val.val, by
      change a.val.val ∈ (X 1 (S.order - 1) : Set _)
      rw [hX]
      exact a.val.property⟩
    let enc : S.Configuration := ⟨x.val, by
      change x.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 (S.order - 1)
      rw [← hX]
      exact x.property⟩
    have hEnc : enc = a.val := Subtype.ext rfl
    obtain ⟨F, hRepr, hF, _⟩ := hValues x
    change ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference Dref S.order
      enc F at hRepr
    rw [hEnc] at hRepr
    change MemLp (read F) 2 μ at hF
    have href2 := hF.coeFn_toLp
    have hPlus : MemLp (read (plus F)) 2 μ := by
      refine (projectedRead_memLp hSign (metricOrientationSign_norm G) 0 ASDDomains.coefficientDimension
        (hF.toLp (read F))).ae_eq ?_
      filter_upwards [href2] with q hq
      have h := original_weak_selfdual_readout E J g F q
      exact ((congrArg (projectedRead (metricOrientationSign G q) 0 ASDDomains.coefficientDimension) hq).trans h.symm)
    have hIntF := norm_sq_integrable hF
    have hIntP := norm_sq_integrable hPlus
    have hIntκ : Integrable (κDensity F) μ := by
      have h := (hIntF.sub (hIntP.const_mul (2 : ℝ))).const_mul (8 * Real.pi ^ 2)⁻¹
      apply h.congr
      filter_upwards with q
      change (8 * Real.pi ^ 2)⁻¹ * (‖read F q‖ ^ 2 - 2 * ‖read (plus F) q‖ ^ 2) = κDensity F q
      simpa only [div_eq_inv_mul] using (hPoint F q).symm
    have hDF : Integrable (density F) μ := by
      simpa only [density, div_eq_inv_mul] using hIntF.const_mul (2 : ℝ)⁻¹
    have hDP : Integrable (density (plus F)) μ := by
      simpa only [density, div_eq_inv_mul] using hIntP.const_mul (2 : ℝ)⁻¹
    let κ := ∫ q, κDensity F q ∂μ
    have hRel : ASDClosedGraph.OriginalKappaRelation E J S.atlas g μ S.reference Dref S.order a.val κ :=
      ⟨F, hRepr, hIntκ, rfl⟩
    have hDensity (q : P) : density F q = (4 * Real.pi ^ 2) * κDensity F q + 2 * density (plus F) q := by
      have h := (eq_div_iff (by positivity : (8 * Real.pi ^ 2 : ℝ) ≠ 0)).mp (hPoint F q)
      change ‖read F q‖ ^ 2 / (2 : ℝ) =
        (4 * Real.pi ^ 2) * κDensity F q + 2 * (‖read (plus F) q‖ ^ 2 / (2 : ℝ))
      linear_combination -(1/2 : ℝ) * h
    refine ⟨F, κ, hRepr,hF,hPlus,hDF,hDP,hIntκ,rfl,hRel,fun κ' hκ' => hUniq a.val κ' κ hκ' hRel,
      hDensity,?_⟩
    calc
      (∫ q, density F q ∂μ) = ∫ q, (4 * Real.pi ^ 2) * κDensity F q + 2 * density (plus F) q ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hDensity)
      _ = _ := by
        rw [integral_add (hIntκ.const_mul _) (hDP.const_mul _), integral_const_mul, integral_const_mul]
  refine ⟨?_, hWitness⟩
  intro a
  obtain ⟨_, κ, _, _, _, _, _, _, _, hRel, _⟩ := hWitness a
  exact ⟨κ,hRel⟩

#check the_same_original_perturbed_body_has_its_signed_finite_energy
#print axioms the_same_original_perturbed_body_has_its_signed_finite_energy

end KnotHolonomy.ProofExecution20261113.OriginalPerturbedBodyHasItsSignedFiniteEnergy
