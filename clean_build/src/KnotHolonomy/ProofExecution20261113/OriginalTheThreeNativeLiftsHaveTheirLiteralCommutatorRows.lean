import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeProjectionRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedPhysicalRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombRowsUseTheirSameHighScalarInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet
import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationConnectionSpan
open OriginalASDRegularSourcePRO002RealizationNormalizedFirstTensor
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open OriginalASDRegularSourcePRO002RealizationConnectionRows
open OriginalASDRegularSourcePRO002HigherCompletedLowRows
open scoped _root_.Topology ContDiff Manifold BigOperators InnerProductSpace ENNReal Matrix
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 450000
set_option linter.style.haveILetI false

open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open private cutoffTensor cutoffTensor_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

open OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet
open OriginalASDActualNativeReferenceGradientAndCodifferential
open private pointTensorOfReadout readout_pointTensor from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

namespace KnotHolonomy.ProofExecution20261113.OriginalTheThreeNativeLiftsHaveTheirLiteralCommutatorRows

universe u

private def row0 (w : NativePointRows) := (WithLp.ofLp w).1
private def row2 (w : NativePointRows) := (WithLp.ofLp w).2

private theorem opposite_tensor (s : ℝ) (u v : NativeCoordinate 2)
    (h : ∀ i j : Fin 4, nativeTensorEntry u i j = -nativeTensorEntry v j i) :
    row0 (nativeFirstRows s u) = -row0 (nativeFirstRows s v) ∧
    row2 (nativeFirstRows s u) = row2 (nativeFirstRows s v) := by
  have ht : (∑ i : Fin 4, nativeTensorEntry u i i) = -(∑ i : Fin 4, nativeTensorEntry v i i) := by
    simp only [h,Finset.sum_neg_distrib]
  have he (i j : Fin 4) : nativeTensorExterior u i j = nativeTensorExterior v i j := by
    rw [nativeTensorExterior,nativeTensorExterior,h,h,neg_sub_neg]
  constructor
  · apply PiLp.ext
    intro a
    change (∑ i : Fin 4, nativeTensorEntry u i i) a.2 =
      -(∑ i : Fin 4, nativeTensorEntry v i i) a.2
    exact congrArg (fun z : EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) => z a.2) ht
  · change (WithLp.ofLp (nativeFirstRowsValue s u)).2 =
      (WithLp.ofLp (nativeFirstRowsValue s v)).2
    simp only [nativeFirstRowsValue,WithLp.ofLp_toLp,he]

private theorem same_cutoff :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let E := S.bundle
    let g := S.metricData.metric
    let φ := S.weight
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Tensor := ASDAdjoint.CovariantTensor E
    let val := fun (p : ℕ) (a : Tensor p) (q : P) =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q
        ASDDomains.coefficientBasis (a q)
    let d : ∀ q : P, Tan q →L[ℝ] ℝ := fun q => (φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q
    ∀ (a : Tensor 1) (b : Tensor 2) (q : P),
      (∀ t : Tan q, ∀ z : Fin 1 → Tan q,
        b q (Fin.cons t z) = ((φ q)⁻¹ * mvfderiv (𝓡 4) φ q t) • a q z) →
      nativeFirstRows (preferredOrientationSign G q) (val 2 b q) =
        actualOriginalCutoffRows (preferredOrientationSign G q)
          (fun i => d q (CovariantSobolev.metricFrame g q i)) (val 1 a q) := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro E g φ Tan Tensor val d a b q hb
  have he : b q = cutoffTensor (d q) (a q) := by
    apply ContinuousMultilinearMap.ext
    intro v
    have hv : v = ![v 0,v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hv,cutoffTensor_read]
    have hh : (Fin.cons (v 0) ![v 1] : Fin 2 → Tan q) = ![v 0,v 1] := by
      funext i
      fin_cases i <;> rfl
    exact (congrArg (b q) hh.symm).trans (hb (v 0) ![v 1])
  have hval : val 2 b q = val 2 (fun z => cutoffTensor (d z) (a z)) q :=
    congrArg (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
      ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis) he
  rw [hval]
  exact same_first_rows_of_the_actual_product_tensor S d a q


private theorem opposite_bracket :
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
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let Tensor := ASDAdjoint.CovariantTensor E;
  let val := fun (p : ℕ) (a : Tensor p) (q : P) =>
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
      ASDDomains.coefficientBasis (a q);
  let Sgn := preferredOrientationSign G;
  ∀ (block : Tensor 1 → Tensor 1 → Tensor 2),
    (∀ (a b : Tensor 1) (q : P) (x y : Fin 1 → Tan q), block a b q (Fin.append x y) =
      originalAdjointCommutator (E.Fiber q) (a q x) (b q y)) →
    ∀ (β a : Tensor 1) (q : P),
    let B := actualOriginalBracketRows (Sgn q) (val 1 β q) (val 1 a q);
    let R := nativeFirstRows (Sgn q) (val 2 (block a β) q);
    row0 R = -row0 B ∧ row2 R = row2 B := by
  classical
  intro K disk ν omega S G P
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
  intro E g ad Tan Tensor val Sgn block hb β a q B R

  have hB : B = nativeFirstRows (Sgn q) (val 2 (block β a) q) :=
    (same_original_bracket_block_has_the_same_actual_native_point_rows S block hb β a q).symm
  rw [hB]
  apply opposite_tensor (Sgn q) (val 2 (block a β) q) (val 2 (block β a) q)
  let e := CovariantSobolev.metricFrame g q
  let I := CFCMetricReadout.originalFiberIsometry
    (V := ASDAdjoint.Fiber E) ad q ASDDomains.coefficientBasis
  have hslot (T : Tensor 2) (i j : Fin 4) :
      nativeTensorEntry (val 2 T q) i j = I (T q ![e i,e j]) := by
    apply PiLp.ext
    intro c
    have hw : (fun k : Fin 2 => e (![i,j] k)) = ![e i,e j] := by
      funext k
      fin_cases k <;> rfl
    change I (T q (fun k : Fin 2 => e (![i,j] k))) c = _
    rw [hw]
  have hh (x y : Tan q) : (![x,y] : Fin 2 → Tan q) = Fin.append ![x] ![y] := by
    funext i
    fin_cases i <;> rfl
  have hswap (u v : ASDAdjoint.Fiber E q) :
      originalAdjointCommutator (E.Fiber q) u v = -originalAdjointCommutator (E.Fiber q) v u := by
    apply Subtype.ext
    change (ASDAdjoint.AdjointFiber.toEnd _ u).comp (ASDAdjoint.AdjointFiber.toEnd _ v) -
      (ASDAdjoint.AdjointFiber.toEnd _ v).comp (ASDAdjoint.AdjointFiber.toEnd _ u) = -(_ - _)
    rw [neg_sub]
  intro i j
  rw [hslot,hslot,hh,hh,hb,hb,hswap,map_neg]

private theorem two_orders
    (s : ℝ) (L B : NativeCoordinate 1 →L[ℝ] NativePointRows)
    (v y : NativeCoordinate 1) (v' y' cv cy my : NativeCoordinate 2)
    (h0 : row0 (nativeFirstRows s y' + B y) = row0 (nativeFirstRows s v' + B v))
    (h2 : row2 (nativeFirstRows s y' + B y) = 0)
    (hcv : row0 (nativeFirstRows s cv) = -row0 (B v))
    (hcy0 : row0 (nativeFirstRows s cy) = -row0 (B y))
    (hcy2 : row2 (nativeFirstRows s cy) = row2 (B y))
    (hmy : nativeFirstRows s my = L y) :
    (row0 (nativeFirstRows s y' + L y + B y) = row0 (nativeFirstRows s (v' - cv + my)) ∧
      row2 (nativeFirstRows s y' + L y + B y) = row2 (nativeFirstRows s my)) ∧
    (row0 (nativeFirstRows s y' + L y) = row0 (nativeFirstRows s (v' - cv + my + cy)) ∧
      row2 (nativeFirstRows s y' + L y) = row2 (nativeFirstRows s (my - cy))) := by
  have ha (x z : NativePointRows) : row0 (x + z) = row0 x + row0 z := rfl
  have hb (x z : NativePointRows) : row2 (x + z) = row2 x + row2 z := rfl
  have hc (x z : NativePointRows) : row0 (x - z) = row0 x - row0 z := rfl
  have hd (x z : NativePointRows) : row2 (x - z) = row2 x - row2 z := rfl
  rw [ha,ha] at h0
  rw [hb] at h2
  have h0' := eq_sub_of_add_eq h0
  have h2' := eq_neg_of_add_eq_zero_left h2
  simp only [map_add,map_sub,hmy,ha,hb,hc,hd,hcv,hcy0,hcy2,h0',h2']
  repeat' first | apply And.intro | abel

theorem three_lifts :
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
  let Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  P →
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
  ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
    (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val, by
        change x.val ∈ Native p k
        rw [← hX p k]
        exact x.property⟩;
    let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) a;
    let val := fun (p : ℕ) (a : Tensor p) (q : P) =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis (a q);
    let φ := S.weight;
    let wPhys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k φ (enc p k x) a;
    let drift := fun (q : P) (v : Tan q) => (φ q)⁻¹ * mvfderiv (𝓡 4) φ q v;
    let s := preferredOrientationSign G;
    let d : ∀ q : P, Tan q →L[ℝ] ℝ := fun q => (φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q;
    let cut := fun q : P => actualOriginalCutoffRows (s q)
      (fun i => d q (CovariantSobolev.metricFrame g q i));
    (∀ q, 0 < φ q) →
    ∀ (β : Tensor 1) (b : X 1 4), Phys 1 4 b β →
    let br := fun q : P => actualOriginalBracketRows (s q) (val 1 β q);
    ∀ M : ∀ p k : ℕ, X p k →L[ℝ] X (p+1) k,
      (∀ (p k : ℕ) (x : X p k) (a : Tensor p), wPhys p k x a →
        ∃ v : Tensor (p+1), wPhys (p+1) k (M p k x) v ∧
          ∀ᵐ q ∂μ, ∀ (t : Tan q) (z : Fin p → Tan q),
            v q (Fin.cons t z) = drift q t • a q z) →
    ∀ k : ℕ, k < 4 →
      ∃ (D : X 1 (k+1) →L[ℝ] X 2 k) (C : X 1 k →L[ℝ] X 2 k),
        (∀ v : X 1 (k+1), ∀ᵐ q ∂μ, (D v).val.ofLp 0 q = v.val.ofLp (⟨1,by omega⟩ : Fin (k+1+1)) q) ∧
        (∀ x : X 1 k, ∀ᵐ q ∂μ,
          (WithLp.ofLp (nativeFirstRows (s q) ((C x).val.ofLp 0 q))).1 = -(WithLp.ofLp (br q (x.val.ofLp 0 q))).1 ∧
          (WithLp.ofLp (nativeFirstRows (s q) ((C x).val.ofLp 0 q))).2 = (WithLp.ofLp (br q (x.val.ofLp 0 q))).2) ∧
        ∀ x : X 1 k, ∀ᵐ q ∂μ,
          nativeFirstRows (s q) ((M 1 k x).val.ofLp 0 q) = cut q (x.val.ofLp 0 q) := by
  classical
  intro K disk ν omega S G P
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
  intro E J g Aref Dref μ ad Tan hGeom q₀ Tensor Jet Native X hX enc Phys
    val φ wPhys drift s d cut hφ β b hb br M hM k hk
  let jread {p : ℕ} (t : Tensor p) := CovariantWeakSobolev.weightedTensor ad g
    ASDDomains.coefficientBasis (fun _ => 1) t
  have cfc_read {p : ℕ} (T : Tensor p) (q : P) :
      jread T q = val p T q := by
    apply PiLp.ext
    intro a
    simp [jread,val,CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value]
  have plain {p k : ℕ} (x : X p k) (T : Tensor p) :
      Phys p k x T ↔ (val p T) =ᵐ[μ] fun q => x.val.ofLp 0 q := by
    change ((jread T) =ᵐ[μ] (fun q => (1:ℝ) • x.val.ofLp 0 q)) ↔ _
    simp only [one_smul,show jread T = val p T from funext (cfc_read T)]
  have weighted {p k : ℕ} (x : X p k) (T : Tensor p) :
      wPhys p k x T ↔ (val p T) =ᵐ[μ] fun q => φ q • x.val.ofLp 0 q := by
    change ((jread T) =ᵐ[μ] (fun q => φ q • x.val.ofLp 0 q)) ↔ _
    rw [show jread T = val p T from funext (cfc_read T)]
  obtain ⟨D,_,_,_,_,_,hD,_,_⟩ :=
    the_same_original_reference_first_derivatives_extend_and_compose_on_the_high_native_domain
      S hGeom X hX
  obtain ⟨B,t,ht,_,hB⟩ :=
    the_same_original_unweighted_endpoint_bracket_has_its_core_and_physical_values
      S hGeom q₀ X hX 1 1 k 4 k le_rfl hk le_rfl
  refine ⟨D 1 k,B.flip b,?_,?_,?_⟩
  · intro v
    filter_upwards [hD 1 k v 0] with q hq
    apply PiLp.ext
    intro j
    exact hq j
  · intro x
    let a : Tensor 1 := fun q => pointTensorOfReadout E J g q 1 (x.val.ofLp 0 q)
    have ha (q : P) : val 1 a q = x.val.ofLp 0 q := readout_pointTensor E J g q 1 _
    have H := hB x b a β ((plain _ _).2 (ae_of_all μ ha)) hb
    filter_upwards [(plain _ _).1 H] with q hq
    have he := opposite_bracket S t ht β a q
    change val 2 (t a β) q = (B x b).val.ofLp 0 q at hq
    change row0 (nativeFirstRows (s q) (val 2 (t a β) q)) = -row0 (br q (val 1 a q)) ∧
      row2 (nativeFirstRows (s q) (val 2 (t a β) q)) = row2 (br q (val 1 a q)) at he
    rw [hq,ha] at he
    exact he
  · intro x
    let a : Tensor 1 := fun q => pointTensorOfReadout E J g q 1 (φ q • x.val.ofLp 0 q)
    have ha (q : P) : val 1 a q = φ q • x.val.ofLp 0 q := readout_pointTensor E J g q 1 _
    obtain ⟨v,hv,he⟩ := hM 1 k x a ((weighted _ _).2 (ae_of_all μ ha))
    filter_upwards [(weighted _ _).1 hv,he] with q hq hq'
    have ht := same_cutoff S a v q hq'
    change val 2 v q = φ q • (M 1 k x).val.ofLp 0 q at hq
    change nativeFirstRows (s q) (val 2 v q) = cut q (val 1 a q) at ht
    rw [hq,ha,map_smul,map_smul] at ht
    exact smul_right_injective _ (hφ q).ne' ht

private theorem checkedExpected :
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
  let Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  P →
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
  ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
    (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val, by
        change x.val ∈ Native p k
        rw [← hX p k]
        exact x.property⟩;
    let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) a;
    let val := fun (p : ℕ) (a : Tensor p) (q : P) =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis (a q);
    let φ := S.weight;
    let wPhys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k φ (enc p k x) a;
    let drift := fun (q : P) (v : Tan q) => (φ q)⁻¹ * mvfderiv (𝓡 4) φ q v;
    let s := preferredOrientationSign G;
    let d : ∀ q : P, Tan q →L[ℝ] ℝ := fun q => (φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q;
    let cut := fun q : P => actualOriginalCutoffRows (s q)
      (fun i => d q (CovariantSobolev.metricFrame g q i));
    (∀ q, 0 < φ q) →
    ∀ (β : Tensor 1) (b : X 1 4), Phys 1 4 b β →
    let br := fun q : P => actualOriginalBracketRows (s q) (val 1 β q);
    ∀ M : ∀ p k : ℕ, X p k →L[ℝ] X (p+1) k,
      (∀ (p k : ℕ) (x : X p k) (a : Tensor p), wPhys p k x a →
        ∃ v : Tensor (p+1), wPhys (p+1) k (M p k x) v ∧
          ∀ᵐ q ∂μ, ∀ (t : Tan q) (z : Fin p → Tan q),
            v q (Fin.cons t z) = drift q t • a q z) →
    ∀ k : ℕ, k < 4 →
      ∃ (D : X 1 (k+1) →L[ℝ] X 2 k) (C : X 1 k →L[ℝ] X 2 k),
        (∀ v : X 1 (k+1), ∀ᵐ q ∂μ, (D v).val.ofLp 0 q = v.val.ofLp (⟨1,by omega⟩ : Fin (k+1+1)) q) ∧
        (∀ x : X 1 k, ∀ᵐ q ∂μ,
          (WithLp.ofLp (nativeFirstRows (s q) ((C x).val.ofLp 0 q))).1 = -(WithLp.ofLp (br q (x.val.ofLp 0 q))).1 ∧
          (WithLp.ofLp (nativeFirstRows (s q) ((C x).val.ofLp 0 q))).2 = (WithLp.ofLp (br q (x.val.ofLp 0 q))).2) ∧
        ∀ x : X 1 k, ∀ᵐ q ∂μ,
          nativeFirstRows (s q) ((M 1 k x).val.ofLp 0 q) = cut q (x.val.ofLp 0 q) := three_lifts.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheThreeNativeLiftsHaveTheirLiteralCommutatorRows
