import KnotHolonomy.ProofExecution20261113.OriginalSplitCircleActsOnItsActualWeightedChart
import KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracket
import KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracketIndependent
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002HigherNativeHodgeCompletion
open private Z V bracketSlot bracketSlot_apply from
  KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracket
open scoped _root_.Topology ContDiff Manifold BigOperators InnerProductSpace ENNReal NNReal Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 8100
set_option maxHeartbeats 780000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option linter.style.haveILetI false
open KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracketIndependent
open private originalTensorReadout_bijective from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalQuarterTurnRecoversTheAxisBracketAndPreservesTheObservedKernel

universe u

private theorem two_axis.{v₁} (Y : Type v₁) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (j y z : Y →L[ℂ] Y)
    (h : ∀ t : Y, (2 : ℂ) • z t = (y t - y (j t)) + (j (y t) - j (y (j t)))) :
    2 * z = (y - y * j) + (j * y - j * (y * j)) := by
  rw [two_mul]
  apply ContinuousLinearMap.ext
  intro t
  change z t + z t = _
  exact (two_smul ℂ (z t)).symm.trans (h t)

private theorem backward_forward.{v₁} {R : Type v₁} [Ring R] [Algebra ℝ R]
    (j y z r : R) (hj : j * j = -1)
    (hz : 2 * y = (z - z * j) + (j * z - j * (z * j)))
    (hr : 2 * r = (y - y * j) + (j * y - j * (y * j))) :
    z - r = y * j - j * y := by
  have hm : (1 - j) * (1 + j) = 2 := by
    calc
      _ = 1 - j * j := by noncomm_ring
      _ = _ := by rw [hj, sub_neg_eq_add, one_add_one_eq_two]
  have he : 4 * z = (1 - j) * (2 * y) * (1 + j) := by
    calc
      _ = 2 * z * 2 := by noncomm_ring
      _ = ((1 - j) * (1 + j)) * z * ((1 - j) * (1 + j)) := by rw [hm]
      _ = _ := by rw [hz]; noncomm_ring
  have h4 (x : R) : (4 : ℝ) • x = (4 : R) * x := by
    rw [Algebra.smul_def, map_ofNat]
  apply smul_right_injective R (by norm_num : (4 : ℝ) ≠ 0)
  change (4 : ℝ) • (z - r) = (4 : ℝ) • (y * j - j * y)
  rw [h4,h4,mul_sub,he,show (4:R) * r = 2 * (2 * r) by noncomm_ring,hr]
  noncomm_ring

private theorem backward_minus_forward :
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
  let X := originalNativeSobolevSubmodule S;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let Phys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) t;
  let CF := fun q : P =>
    CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q ASDDomains.coefficientBasis;
  let rot := fun (j : Tensor 0) (q : P) (x z : ASDAdjoint.Fiber E q) =>
    let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
    ∀ t : E.Fiber q, (2 : ℂ) • op z t =
      (op x t - op x (op (j q 0) t)) +
      (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)));
  ∀ (j : Tensor 0) (A : ∀ (p k : ℕ), X p k →L[ℝ] X p k),
    (∀ (p k : ℕ) (x : X p k) (i : Fin (k+1)), ∀ᵐ q ∂μ,
      (A p k x).val i q = bracketSlot p i.val (CF q (j q 0)) (x.val i q)) →
    (∀ (q : P) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s) = -s) →
    ∀ (m : ℕ) (R : X 1 m →L[ℝ] X 1 m),
      (∀ x, R (R (R (R x))) = x) →
      (∀ (x : X 1 m) (D D' : Tensor 1), Phys 1 m x D → Phys 1 m (R x) D' →
        ∀ᵐ q ∂μ, ∀ v : Tan q, rot j q (D q ![v]) (D' q ![v])) →
      ∀ x, A 1 m x = R (R (R x)) - R x := by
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
  intro E J g Aref Dref μ ad Tan hGeom X Tensor enc Phys
    CF rot j A hA hj m R hR hrot
  obtain ⟨a,ha,hex,hPhys,hInj,_⟩ := physical_slot S hGeom j A hA
  intro x
  let W₀ : P → ℝ := fun _ => 1
  obtain ⟨y,hy⟩ := hex W₀ 1 m x
  obtain ⟨z,hz⟩ := hex W₀ 1 m (R (R (R x)))
  obtain ⟨r,hr⟩ := hex W₀ 1 m (R x)
  have hy' : Phys 1 m (R (R (R (R x)))) y := by rw [hR]; exact hy
  have hsub : Phys 1 m (R (R (R x)) - R x) (z-r) := by
    let val := fun (t : Tensor 1) (q : P) =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis (t q)
    have hf (x : X 1 m) (t : Tensor 1) : Phys 1 m x t ↔ val t =ᵐ[μ] (fun q => x.val 0 q) := by
      let raw := CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
        (fun _ => 1) t
      have hval : raw = val t := by
        funext q
        apply PiLp.ext
        intro i
        simp [raw,val,CovariantWeakSobolev.weightedTensor,
          CFCMetricReadout.originalTensorReadout_full_value]
      change (raw =ᵐ[μ] (fun q => (1 : ℝ) • x.val 0 q)) ↔ _
      simp only [one_smul,hval]
    apply (hf _ _).2
    filter_upwards [(hf _ _).1 hz,(hf _ _).1 hr,
      Lp.coeFn_sub ((R (R (R x))).val 0) ((R x).val 0)] with q hu hv hw
    exact (map_sub
      (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis) (z q) (r q)).trans
      ((congrArg₂ (fun a b => a - b) hu hv).trans hw.symm)
  apply (hInj W₀ (fun _ => one_ne_zero) 1 m _ _ _ _ (hPhys W₀ _ _ _ _ hy) hsub).mp
  filter_upwards [hrot x y r hy hr,hrot (R (R (R x))) z y hz hy'] with q hf hb
  apply ContinuousMultilinearMap.ext
  intro v
  have ev : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
  have hs : op (j q 0) * op (j q 0) = -1 := by
    apply ContinuousLinearMap.ext
    exact hj q
  rw [ha]
  apply Subtype.ext
  symm
  have hh := backward_forward (op (j q 0)) (op (y q ![v 0])) (op (z q ![v 0])) (op (r q ![v 0]))
    hs (two_axis _ _ _ _ (hb (v 0))) (two_axis _ _ _ _ (hf (v 0)))
  rw [ev]
  exact hh

private theorem row_invariant :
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
  let X := originalNativeSobolevSubmodule S;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let _enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let rot := fun (j : Tensor 0) (q : P) (x z : ASDAdjoint.Fiber E q) =>
    let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
    ∀ t : E.Fiber q, (2 : ℂ) • op z t =
      (op x t - op x (op (j q 0) t)) +
      (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)));
  ∀ (j : Tensor 0) (m h : ℕ) (R : X 1 m →L[ℝ] X 1 m) (N : X 1 m →L[ℝ] X 0 h),
    (∀ x, ∀ᵐ q ∂μ, ∃ y z : Tensor 0,
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis (y q) = (N x).val 0 q ∧
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis (z q) = (N (R x)).val 0 q ∧
      rot j q (y q 0) (z q 0)) →
    ∀ x, N x = 0 → N (R x) = 0 := by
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
  intro E J g Aref Dref μ ad hGeom X Tensor enc
    rot j m h R N hN x hx
  let val := fun q : P => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    (p := 0) ad g q ASDDomains.coefficientBasis
  have he : (N (R x)).val 0 = (0 : X 0 h).val 0 := by
    apply Lp.ext
    filter_upwards [hN x,Lp.coeFn_zero (Z 0 0) 2 μ] with q hq hz
    obtain ⟨y,z,hy,hz',hrot⟩ := hq
    have hy0 : y q = 0 := by
      apply (originalTensorReadout_bijective E J g q 0).1
      change val q (y q) = val q 0
      rw [map_zero]
      rw [hx] at hy
      exact hy.trans hz
    have hz0 : z q 0 = 0 := by
      let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro s
      change op (z q 0) s = 0
      apply smul_right_injective (E.Fiber q) (two_ne_zero : (2 : ℂ) ≠ 0)
      have hh := hrot s
      rw [hy0] at hh
      change (2 : ℂ) • op (z q 0) s = ((0:E.Fiber q)-0) + (op (j q 0) 0-op (j q 0) 0) at hh
      simpa only [sub_self,add_zero,smul_zero] using hh
    have hz1 : z q = 0 := by
      apply ContinuousMultilinearMap.ext
      intro v
      rw [show v = 0 from Subsingleton.elim _ _]
      exact hz0
    exact hz'.symm.trans ((congrArg (val q) hz1).trans (map_zero (val q) |>.trans hz.symm))
  exact Subtype.ext (congrArg Subtype.val (show enc 0 h (N (R x)) = enc 0 h 0 from
    AdjointZeroJetFaithfulness.zeroJetFaithfulGoal E J S.atlas g μ Aref Dref 0 h hGeom.volume he))

theorem quarter_turn_and_row :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions →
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
  let X := originalNativeSobolevSubmodule S;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let Phys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) t;
  let CF := fun q : P =>
    CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q ASDDomains.coefficientBasis;
  let rot := fun (j : Tensor 0) (q : P) (x z : ASDAdjoint.Fiber E q) =>
    let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
    ∀ t : E.Fiber q, (2 : ℂ) • op z t =
      (op x t - op x (op (j q 0) t)) +
      (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)));
  (∀ (j : Tensor 0) (A : ∀ (p k : ℕ), X p k →L[ℝ] X p k),
    (∀ (p k : ℕ) (x : X p k) (i : Fin (k+1)), ∀ᵐ q ∂μ,
      (A p k x).val i q = bracketSlot p i.val (CF q (j q 0)) (x.val i q)) →
    (∀ (q : P) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s) = -s) →
    ∀ (m : ℕ) (R : X 1 m →L[ℝ] X 1 m),
      (∀ x, R (R (R (R x))) = x) →
      (∀ (x : X 1 m) (D D' : Tensor 1), Phys 1 m x D → Phys 1 m (R x) D' →
        ∀ᵐ q ∂μ, ∀ v : Tan q, rot j q (D q ![v]) (D' q ![v])) →
      ∀ x, A 1 m x = R (R (R x)) - R x) ∧
  (∀ (j : Tensor 0) (m h : ℕ) (R : X 1 m →L[ℝ] X 1 m) (N : X 1 m →L[ℝ] X 0 h),
    (∀ x, ∀ᵐ q ∂μ, ∃ y z : Tensor 0,
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis (y q) = (N x).val 0 q ∧
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis (z q) = (N (R x)).val 0 q ∧
      rot j q (y q 0) (z q 0)) →
    ∀ x, N x = 0 → N (R x) = 0) := by
  intro K disk ν omega S hGeom
  exact ⟨backward_minus_forward S hGeom, row_invariant S hGeom⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions →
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
  let X := originalNativeSobolevSubmodule S;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let Phys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) t;
  let CF := fun q : P =>
    CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q ASDDomains.coefficientBasis;
  let rot := fun (j : Tensor 0) (q : P) (x z : ASDAdjoint.Fiber E q) =>
    let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
    ∀ t : E.Fiber q, (2 : ℂ) • op z t =
      (op x t - op x (op (j q 0) t)) +
      (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)));
  (∀ (j : Tensor 0) (A : ∀ (p k : ℕ), X p k →L[ℝ] X p k),
    (∀ (p k : ℕ) (x : X p k) (i : Fin (k+1)), ∀ᵐ q ∂μ,
      (A p k x).val i q = bracketSlot p i.val (CF q (j q 0)) (x.val i q)) →
    (∀ (q : P) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s) = -s) →
    ∀ (m : ℕ) (R : X 1 m →L[ℝ] X 1 m),
      (∀ x, R (R (R (R x))) = x) →
      (∀ (x : X 1 m) (D D' : Tensor 1), Phys 1 m x D → Phys 1 m (R x) D' →
        ∀ᵐ q ∂μ, ∀ v : Tan q, rot j q (D q ![v]) (D' q ![v])) →
      ∀ x, A 1 m x = R (R (R x)) - R x) ∧
  (∀ (j : Tensor 0) (m h : ℕ) (R : X 1 m →L[ℝ] X 1 m) (N : X 1 m →L[ℝ] X 0 h),
    (∀ x, ∀ᵐ q ∂μ, ∃ y z : Tensor 0,
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis (y q) = (N x).val 0 q ∧
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis (z q) = (N (R x)).val 0 q ∧
      rot j q (y q 0) (z q 0)) →
    ∀ x, N x = 0 → N (R x) = 0) := quarter_turn_and_row.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalQuarterTurnRecoversTheAxisBracketAndPreservesTheObservedKernel
